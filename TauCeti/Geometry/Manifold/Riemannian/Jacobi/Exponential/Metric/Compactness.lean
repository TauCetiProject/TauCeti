/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.FirstJet
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.EBall
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Compactness of exponential pullback metrics

Bounds on the curvature and its first covariant derivative give uniform Lipschitz control of
the exponential pullback metrics of a sequence. Their coefficients converge uniformly along a
subsequence on the full closed normal ball. The limit is uniformly positive definite on a
smaller ball whose radius depends only on the bounds and the original radius.

For a sequence of manifolds with a common model, a lower bound on the injectivity radii
allows the curvature hypotheses to be imposed on intrinsic balls. The coordinate
balls then map bijectively onto the intrinsic balls of the same radius.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology TauCeti.OperatorNorm

attribute [local instance] TauCeti.OperatorNorm.operatorGroup TauCeti.OperatorNorm.operatorSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "Bilin" => W →L[ℝ] W →L[ℝ] ℝ
local notation "∇" => leviCivitaConnection I M

/-- On a common closed normal ball, curvature and covariant curvature derivative bounds
give a common Lipschitz constant for the pullback metric coefficients in isometric frames. -/
theorem lipschitzOnWith_riemannianExpPullbackMetric_bilinearComp_of_curvature_bounds
    {p : M} {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    (e : W →ₗᵢ[ℝ] TangentSpace I p) {R K D : ℝ}
    (hball : Metric.closedBall (0 : TangentSpace I p) R ⊆ U)
    (hK : ∀ x ∈ Metric.closedBall (0 : TangentSpace I p) R,
      ∇.riemannCurvatureNorm (riemannianExp I M p x) ≤ K)
    (hD : ∀ x ∈ Metric.closedBall (0 : TangentSpace I p) R,
      ∀ d u v z : TangentSpace I (riemannianExp I M p x),
        ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p x) d u v z‖ ≤
          D * ‖d‖ * ‖u‖ * ‖v‖ * ‖z‖) :
    let A := Real.exp (max 1 (K * R ^ 2))
    let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
    let L := e.toContinuousLinearMap
    LipschitzOnWith ⟨2 * Real.exp (2 * max 1 C) ^ 2, by positivity⟩
      (fun x ↦ (riemannianExpPullbackMetric I M p (e x)).bilinearComp L L)
      (Metric.closedBall (0 : W) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hm (z : W) (hz : z ∈ Metric.closedBall 0 R) : e z ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hz
  rw [dist_eq_norm, dist_eq_norm x y]
  rw [← e.norm_map (x - y), e.map_sub]
  rw [← ContinuousLinearMap.bilinearCompL_apply, ← ContinuousLinearMap.bilinearCompL_apply,
    ← map_sub, ContinuousLinearMap.bilinearCompL_apply]
  exact (ContinuousLinearMap.norm_bilinearComp_linearIsometry_le _ e e).trans
    (h.norm_riemannianExpPullbackMetric_sub_le_of_curvature_bounds hball hK hD (hm y hy) (hm x hx))

/-- A radius on which the limit of the exponential pullback metrics dominates half the
reference inner product, in terms of the original radius and the two curvature bounds. -/
def expPullbackMetricCoercivityRadius (R K D : ℝ) : ℝ :=
  let A := Real.exp (max 1 (K * R ^ 2))
  let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
  min R (1 / (2 * (2 * Real.exp (2 * max 1 C) ^ 2 + 1)))

/-- The coercivity radius is the smaller of the original radius and the bound from the
Lipschitz constant. -/
theorem expPullbackMetricCoercivityRadius_def (R K D : ℝ) :
    let A := Real.exp (max 1 (K * R ^ 2))
    let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
    expPullbackMetricCoercivityRadius R K D =
      min R (1 / (2 * (2 * Real.exp (2 * max 1 C) ^ 2 + 1))) := by
  unfold expPullbackMetricCoercivityRadius
  rfl

/-- The coercivity radius is positive when the original radius is positive. -/
theorem expPullbackMetricCoercivityRadius_pos {R : ℝ} (hR : 0 < R) (K D : ℝ) :
    0 < expPullbackMetricCoercivityRadius R K D := by
  rw [expPullbackMetricCoercivityRadius_def]
  exact lt_min hR (by positivity)

/-- The coercivity radius is nonnegative when the original radius is nonnegative. -/
theorem expPullbackMetricCoercivityRadius_nonneg {R : ℝ} (hR : 0 ≤ R) (K D : ℝ) :
    0 ≤ expPullbackMetricCoercivityRadius R K D := by
  rw [expPullbackMetricCoercivityRadius_def]
  exact le_min hR (by positivity)

/-- The coercivity radius is at most the original radius. -/
theorem expPullbackMetricCoercivityRadius_le (R K D : ℝ) :
    expPullbackMetricCoercivityRadius R K D ≤ R := by
  rw [expPullbackMetricCoercivityRadius_def]
  exact min_le_left _ _

/-- The product of the coefficient Lipschitz bound and the coercivity radius is at most `1 / 2`.
Thus on the smaller ball the coefficients stay within `1 / 2` in operator norm of their value
at the center. -/
theorem mul_expPullbackMetricCoercivityRadius_le_half (R K D : ℝ) :
    let A := Real.exp (max 1 (K * R ^ 2))
    let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
    (2 * Real.exp (2 * max 1 C) ^ 2) * expPullbackMetricCoercivityRadius R K D ≤ 1 / 2 := by
  intro A C
  let L := 2 * Real.exp (2 * max 1 C) ^ 2
  have hrL : expPullbackMetricCoercivityRadius R K D ≤ 1 / (2 * (L + 1)) := by
    rw [expPullbackMetricCoercivityRadius_def]
    exact min_le_right _ _
  calc
    _ ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hrL (by positivity)
    _ = L / (2 * (L + 1)) := mul_one_div _ _
    _ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)

section Sequence

variable {N : ℕ → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
  [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
  [∀ i, RiemannianBundle (fun x : N i ↦ TangentSpace I x)]
  [∀ i, IsContMDiffRiemannianBundle I ∞ E (fun x : N i ↦ TangentSpace I x)]

/-- On a common closed normal ball, uniform bounds on curvature and its first covariant
derivative give a uniform subsequential limit of the exponential pullback metrics. The limit
is Lipschitz and symmetric on the full ball, and dominates half the reference inner product
within `expPullbackMetricCoercivityRadius R K D`. -/
theorem exists_strictMono_tendstoUniformly_riemannianExpPullbackMetric_of_curvature_bounds
    (p : ∀ i, N i) (e : ∀ i, W →ₗᵢ[ℝ] TangentSpace I (p i)) {R K D : ℝ} (hR : 0 ≤ R)
    (U : ∀ i, Set (TangentSpace I (p i))) (h : ∀ i, IsNormalDomain I (N i) (p i) (U i))
    (hball : ∀ i, Metric.closedBall (0 : TangentSpace I (p i)) R ⊆ U i)
    (hK : ∀ i x, x ∈ Metric.closedBall (0 : TangentSpace I (p i)) R →
      (leviCivitaConnection I (N i)).riemannCurvatureNorm (riemannianExp I (N i) (p i) x) ≤ K)
    (hD : ∀ i x, x ∈ Metric.closedBall (0 : TangentSpace I (p i)) R →
      let conn := leviCivitaConnection I (N i)
      ∀ d u v z : TangentSpace I (riemannianExp I (N i) (p i) x),
        ‖conn.derivCurvatureTensor conn (riemannianExp I (N i) (p i) x) d u v z‖ ≤
          D * ‖d‖ * ‖u‖ * ‖v‖ * ‖z‖) :
    ∃ g : C(Metric.closedBall (0 : W) R, Bilin),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformly (fun i (x : Metric.closedBall (0 : W) R) ↦
        let L := (e (σ i)).toContinuousLinearMap
        (riemannianExpPullbackMetric I (N (σ i)) (p (σ i)) (e (σ i) x)).bilinearComp L L) g atTop ∧
      (∃ L : ℝ≥0, LipschitzWith L g) ∧
      (∀ x u v, g x u v = g x v u) ∧
      ∀ (x : Metric.closedBall (0 : W) R) v, ‖x.val‖ ≤ expPullbackMetricCoercivityRadius R K D →
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g x v v := by
  have : FiniteDimensional ℝ (TangentSpace I (p 0)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let : FiniteDimensional ℝ W := FiniteDimensional.of_injective (e 0).toLinearMap (e 0).injective
  let A := Real.exp (max 1 (K * R ^ 2))
  let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
  let L : ℝ≥0 := ⟨2 * Real.exp (2 * max 1 C) ^ 2, by positivity⟩
  let S := Metric.closedBall (0 : W) R
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (i : ℕ) (x : W) : Bilin :=
    let l := (e i).toContinuousLinearMap
    (riemannianExpPullbackMetric I (N i) (p i) (e i x)).bilinearComp l l
  have hF (i : ℕ) : LipschitzOnWith L (F i) S :=
    lipschitzOnWith_riemannianExpPullbackMetric_bilinearComp_of_curvature_bounds
      (h i) (e i) (hball i) (hK i) (hD i)
  let B : Bilin := innerSL ℝ
  have hzero (i : ℕ) : F i 0 = B := by
    ext u v
    simp only [F, map_zero, riemannianExpPullbackMetric_zero,
      ContinuousLinearMap.bilinearComp_apply, LinearIsometry.coe_toContinuousLinearMap]
    exact (e i).inner_map_map u v
  let f (i : ℕ) : C(S, Bilin) := ⟨fun x ↦ F i x.val, (hF i).to_restrict.continuous⟩
  obtain ⟨g, ⟨hgL, _⟩, σ, hσ, hconv⟩ :=
    IsCompact.tendsto_subseq (x := f)
      (isCompact_setOf_lipschitzWith_apply_eq L (⟨0, Metric.mem_closedBall_self hR⟩ : S) B)
      (fun i ↦ ⟨(hF i).to_restrict, hzero i⟩)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hconv
  refine ⟨g, σ, hσ, hu, ⟨L, hgL⟩, ?_, ?_⟩
  · intro x
    have hf (n : ℕ) : f n x = F n x := rfl
    apply (mem_symmetricBilinearMaps ℝ W ℝ (g x)).mp
    refine (isClosed_symmetricBilinearMaps ℝ W ℝ).mem_of_tendsto (hu.tendsto_at x)
      (Eventually.of_forall fun i ↦ (mem_symmetricBilinearMaps ℝ W ℝ _).mpr fun u v ↦ ?_)
    simp only [Function.comp_apply, hf, F, ContinuousLinearMap.bilinearComp_apply,
      riemannianExpPullbackMetric_apply]
    exact real_inner_comm _ _
  · intro x v hx
    have hg : ‖g x - B‖ ≤ 1 / 2 := by
      refine le_of_tendsto ((hu.tendsto_at x).sub tendsto_const_nhds).norm
        (Eventually.of_forall fun i ↦ ?_)
      rw [← hzero (σ i)]
      rw [← dist_eq_norm]
      exact ((hF (σ i)).dist_le_mul_of_le x.property (Metric.mem_closedBall_self hR)
        (by simpa only [dist_zero_right] using hx)).trans
        (mul_expPullbackMetricCoercivityRadius_le_half R K D)
    simpa only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using
      (g x).one_sub_mul_norm_sq_le_of_norm_sub_innerSL_le hg v

end Sequence

section Intrinsic

variable {N : ℕ → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
  [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
  [∀ i, RiemannianBundle (fun x : N i ↦ TangentSpace I x)]
  [∀ i, IsContMDiffRiemannianBundle I ∞ E (fun x : N i ↦ TangentSpace I x)]

/-- With an injectivity radius lower bound and bounds on curvature and its first covariant
derivative, the exponential charts map the full closed coordinate balls bijectively onto
intrinsic balls. The metric coefficients converge uniformly along a subsequence on the full
ball, with a uniform positive lower bound within `expPullbackMetricCoercivityRadius R K D`. -/
theorem
    exists_strictMono_tendstoUniformly_riemannianExpPullbackMetric_of_lt_injectivityRadiusAt
    (p : ∀ i, N i) (e : ∀ i, W ≃ₗᵢ[ℝ] TangentSpace I (p i)) {R K D : ℝ} (hR : 0 ≤ R)
    (hinj : ∀ i, ENNReal.ofReal R < injectivityRadiusAt I (N i) (p i))
    (hK : ∀ i q, riemannianEDist I (p i) q ≤ ENNReal.ofReal R →
      (leviCivitaConnection I (N i)).riemannCurvatureNorm q ≤ K)
    (hD : ∀ i q, riemannianEDist I (p i) q ≤ ENNReal.ofReal R →
      let conn := leviCivitaConnection I (N i)
      ∀ d u v z : TangentSpace I q, ‖conn.derivCurvatureTensor conn q d u v z‖ ≤
        D * ‖d‖ * ‖u‖ * ‖v‖ * ‖z‖) :
    (∀ i, BijOn (fun x ↦ riemannianExp I (N i) (p i) (e i x)) (Metric.closedBall 0 R)
        {q | riemannianEDist I (p i) q ≤ ENNReal.ofReal R}) ∧
      ∃ g : C(Metric.closedBall (0 : W) R, Bilin), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformly (fun i (x : Metric.closedBall (0 : W) R) ↦
        let L := (e (σ i)).toLinearIsometry.toContinuousLinearMap
        (riemannianExpPullbackMetric I (N (σ i)) (p (σ i)) (e (σ i) x)).bilinearComp L L) g atTop ∧
      (∃ L : ℝ≥0, LipschitzWith L g) ∧
      (∀ x u v, g x u v = g x v u) ∧
      ∀ (x : Metric.closedBall (0 : W) R) v, ‖x.val‖ ≤ expPullbackMetricCoercivityRadius R K D →
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g x v v := by
  let U (i : ℕ) := Metric.eball (0 : TangentSpace I (p i)) (injectivityRadiusAt I (N i) (p i))
  have h (i : ℕ) : IsNormalDomain I (N i) (p i) (U i) :=
    isNormalDomain_eball_injectivityRadiusAt (zero_le.trans_lt (hinj i))
  have hd (i : ℕ) (x : TangentSpace I (p i)) (hx : x ∈ Metric.closedBall 0 R) :
      riemannianEDist I (p i) (riemannianExp I (N i) (p i) x) ≤ ENNReal.ofReal R := by
    let e₀ := LinearIsometryEquiv.refl ℝ (TangentSpace I (p i))
    exact (e₀.bijOn_riemannianExp_closedBall_of_lt_injectivityRadiusAt hR (hinj i)).mapsTo hx
  refine ⟨fun i ↦
    (e i).bijOn_riemannianExp_closedBall_of_lt_injectivityRadiusAt hR (hinj i), ?_⟩
  exact exists_strictMono_tendstoUniformly_riemannianExpPullbackMetric_of_curvature_bounds
      p (fun i ↦ (e i).toLinearIsometry) hR U h
      (fun i ↦ TauCeti.closedBall_subset_eball (hinj i))
      (fun i x hx ↦ hK i _ (hd i x hx)) (fun i x hx ↦ hD i _ (hd i x hx))

end Intrinsic

end TauCeti.Manifold
