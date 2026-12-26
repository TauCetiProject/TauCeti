/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Curvature
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.MulAction

/-!
# First derivatives in exponential coordinates

Bounds on curvature and its first covariant derivative control the first derivative of the
exponential pullback metric along a normal ray. This gives a Lipschitz bound on a closed
normal ball and supplies the equicontinuity needed for compactness of the metric coefficients.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold TauCeti.OperatorNorm Topology

attribute [local instance] TauCeti.OperatorNorm.operatorGroup TauCeti.OperatorNorm.operatorSpace

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

local notation "V" => TangentSpace I p
local notation "∇" => leviCivitaConnection I M

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

include h in
/-- Intrinsic bounds along a normal ray control the first spatial jet of the
exponential pullback metric at its endpoint. The curvature and differential bounds are
needed only along that ray, and the covariant curvature bound uses the manifold metric. -/
theorem norm_iteratedFDeriv_one_riemannianExpPullbackMetric_le {x : V} (hx : x ∈ U)
    {K A D : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : V,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (t • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    letI := OperatorNorm.bilinearGroup (X := V)
    letI := OperatorNorm.bilinearSpace (X := V)
    let C := max (K * ‖x‖ ^ 2) ((D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖)
    @Norm.norm _ ContinuousMultilinearMap.hasOpNorm'
      (iteratedFDeriv ℝ 1 (riemannianExpPullbackMetric I M p) x) ≤
      2 * Real.exp (2 * max 1 C) ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨l, r, hlr, W, hW, hxW, htime, hseg⟩ :=
    h.isOpen.exists_open_radialParameterSet (h.smul_mem_Icc hx)
  have hzero := htime _ (hxW 0 (left_mem_Icc.mpr zero_le_one))
  have hsx := hseg _ (hxW 0 (left_mem_Icc.mpr zero_le_one))
  let C := max (K * ‖x‖ ^ 2) ((D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖)
  have hcoef (j : ℕ) (hj : j ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ j (fun y ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)) x‖ ≤ C := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, h.radialJacobiCurvatureFamily_eq b hlr.le (z := (t, x)) hsx]
      exact ((h.norm_radialJacobiCurvature_le b hlr hzero hsx (htime _ (hxW t ht))).trans
        (mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg _))).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (h.norm_fderiv_radialJacobiCurvatureFamily_le b hlr hzero
        (htime _ (hxW t ht)) ht hsx hK hA (hD t ht)).trans (le_max_right _ _)
  simpa only [pow_one] using
    h.norm_iteratedFDeriv_riemannianExpPullbackMetric_le_of_radialJacobiCurvatureFamily
      b hlr 1 hW hxW htime hseg hcoef

include h in
/-- Bounds on curvature and its first covariant derivative along a normal ray control
the first jet of the exponential pullback metric, with no separately supplied bound
on the exponential differential. -/
theorem norm_iteratedFDeriv_one_riemannianExpPullbackMetric_le_of_curvature_bounds
    {x : V} (hx : x ∈ U) {K D : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    letI := OperatorNorm.bilinearGroup (X := V)
    letI := OperatorNorm.bilinearSpace (X := V)
    let A := Real.exp (max 1 (K * ‖x‖ ^ 2))
    let C := max (K * ‖x‖ ^ 2) ((D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖)
    @Norm.norm _ ContinuousMultilinearMap.hasOpNorm'
      (iteratedFDeriv ℝ 1 (riemannianExpPullbackMetric I M p) x) ≤
      2 * Real.exp (2 * max 1 C) ^ 2 :=
  h.norm_iteratedFDeriv_one_riemannianExpPullbackMetric_le hx hK
    (fun _ ht w ↦ norm_mfderiv_riemannianExp_smul_le_of_riemannCurvatureNorm_le
      (h.subset_expDomain hx) hK ht w) hD

/-- Uniform bounds on curvature and its first covariant derivative over the exponential image
of a closed normal ball give a Lipschitz bound for the pullback metric on that ball. -/
theorem norm_riemannianExpPullbackMetric_sub_le_of_curvature_bounds
    (h : IsNormalDomain I M p U) {R K D : ℝ} (hball : Metric.closedBall (0 : V) R ⊆ U)
    (hK : ∀ x ∈ Metric.closedBall (0 : V) R,
      ∇.riemannCurvatureNorm (riemannianExp I M p x) ≤ K)
    (hD : ∀ x ∈ Metric.closedBall (0 : V) R,
      ∀ d u v z : TangentSpace I (riemannianExp I M p x),
        ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p x) d u v z‖ ≤
          D * ‖d‖ * ‖u‖ * ‖v‖ * ‖z‖)
    {x y : V} (hx : x ∈ Metric.closedBall (0 : V) R) (hy : y ∈ Metric.closedBall (0 : V) R) :
    letI := OperatorNorm.bilinearGroup (X := V)
    letI := OperatorNorm.bilinearSpace (X := V)
    let A := Real.exp (max 1 (K * R ^ 2))
    let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
    ‖riemannianExpPullbackMetric I M p y - riemannianExpPullbackMetric I M p x‖ ≤
      (2 * Real.exp (2 * max 1 C) ^ 2) * ‖y - x‖ := by
  let := OperatorNorm.bilinearGroup (X := V)
  let := OperatorNorm.bilinearSpace (X := V)
  let f := riemannianExpPullbackMetric I M p
  let A := Real.exp (max 1 (K * R ^ 2))
  let C := max (K * R ^ 2) ((D * A + 2 * K ^ 2 * A * R) * R ^ 2 + 2 * K * R)
  let B := 2 * Real.exp (2 * max 1 C) ^ 2
  by_cases hxy : y = x
  · simp [hxy]
  let : Nontrivial V := nontrivial_of_ne _ _ hxy
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ (hD x hx)
  have hK₀ : 0 ≤ K := (∇.riemannCurvatureNorm_nonneg _).trans (hK x hx)
  have hd (q : V) (hq : q ∈ Metric.closedBall (0 : V) R) : DifferentiableAt ℝ f q :=
    ((contDiffOn_riemannianExpPullbackMetric p).contDiffAt
      ((isOpen_expDomain p).mem_nhds (h.subset_expDomain (hball hq)))).differentiableAt (by simp)
  have hb (q : V) (hq : q ∈ Metric.closedBall (0 : V) R) :
      @Norm.norm _ ContinuousLinearMap.hasOpNorm (fderiv ℝ f q) ≤ B := by
    have hqR : ‖q‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hq
    have hR : 0 ≤ R := (norm_nonneg _).trans hqR
    have htq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • q ∈ Metric.closedBall (0 : V) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_smul_le_of_norm_le_one ((Real.norm_of_nonneg ht.1).trans_le ht.2) q).trans hqR
    have hn := h.norm_iteratedFDeriv_one_riemannianExpPullbackMetric_le_of_curvature_bounds
      (hball hq) (fun t ht ↦ hK _ (htq t ht)) (fun t ht ↦ hD _ (htq t ht))
    dsimp only at hn
    rw [norm_iteratedFDeriv_one] at hn
    refine hn.trans ?_
    dsimp only [B, C, A]
    gcongr
  exact (convex_closedBall (0 : V) R).norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

end TauCeti.Manifold.IsNormalDomain
