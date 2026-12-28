/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Covering
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Monotonicity
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UpperDensity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Geometry.Symplectic.Manifold.UnitaryDarboux
import TauCeti.MeasureTheory.Covering.ChartDensity

/-!
# Taubes's monotonicity inequality on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a Riemannian metric and an orthogonal almost complex
structure `J` whose Kähler form `ω` is closed; these are the closed symplectic four-manifolds with
a compatible `J` and metric. Let `F` be a closed two-form on `M` and `δ ≥ 0` a continuous function
such that, up to bounded errors,

* `δ ≤ ⟨ω, F⟩`,
* `F(v, J v) ≤ (1 + κ) δ |v|²`,
* `|F(u, v)| ≤ A δ |u| |v|`

(`TauCeti.SeibergWitten.IsCurvatureDensity`). In Taubes's analysis of the Seiberg–Witten equations
at large parameter `r`, `F` is the real curvature form of the twisting line, `δ` is the density
of the defect energy and `κ = C₁ / √r`. This file proves the consequences for the measure
`μ = δ dvol` on `M`:

* **monotonicity**: about every point there is a Darboux chart in which the energy `E(σ)` of the
  chart ball of radius `σ` satisfies
  `E(σ) ≤ (σ / 2) (1 + C σ) (1 + κ) E'(σ) + K' σ⁴`;
* **upper density**: `μ(B_σ(z)) ≤ b σ²` for the metric balls of radius `σ ≥ c₀ / √r` about every
  point `z`, if `μ(M)` is bounded;
* **lower density**: `μ(B_σ(z)) ≥ a σ²` for `c₀ / √r ≤ σ ≤ σ₀`, if `μ(B_{c₀ / √r}(z)) ≥ c₁ / r`;
* **packing**: a set of points `z` as in the lower bound is covered by at most `N / σ²` balls of
  radius `σ`, for `2 c₀ / √r ≤ σ ≤ σ₀`.

The radii of the charts and the constants depend on `M`, its geometry and the constants in the
hypotheses. They do not depend on `r`, on `F` and `δ`, or on the point.

## The argument

By `TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isUnitaryDarbouxChart` every point `z` is the
centre of a Darboux chart `e` with a unitary coframe `S`, on balls of uniform radius and with
uniform Lipschitz bounds. At a point `y` of the chart the coframe is an isometry
`S (e y) ∘ de_y` of the tangent space onto `ℝ⁴` that carries `J` to the standard complex structure.
So `F` read in the chart is a closed form `G ∘ S`, where `G x` satisfies at `x = e y` the same
bounds as `F` at `y`, and
`TauCeti.SeibergWitten.measure_closedBall_le_mul_one_add_mul_deriv_add_of_frame` applies. A
Darboux chart carries the Riemannian volume to Lebesgue measure, so the energy of a set in the
chart is the measure `μ` of its preimage. The differential inequality is integrated in the chart by
`TauCeti.exists_forall_measure_closedBall_le_of_ae_le` and
`TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le`, and the Lipschitz bounds
pass from chart balls to metric balls.

## Main definitions

* `TauCeti.SeibergWitten.IsCurvatureDensity`: the bounds between a density and a closed two-form.

## Main results

* `TauCeti.SeibergWitten.exists_forall_exists_chart_toReal_withDensity_closedBall_le`: the
  monotonicity inequality in uniform Darboux charts.
* `TauCeti.SeibergWitten.exists_forall_withDensity_closedBall_le`: the quadratic upper bound.
* `TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_withDensity_closedBall`: the quadratic
  lower bound.
* `TauCeti.SeibergWitten.exists_forall_coveringNumber_le`: the packing bound.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Propositions 3.1 and 3.2, Lemma 3.6).
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}

/-- **Densities controlled by a closed two-form.** On an almost Hermitian manifold with Kähler form
`ω`, a continuous function `δ ≥ 0` is a *curvature density* of the closed two-form `F`, with
constants `κ`, `A` and `K`, if up to the error `K`

* the `ω`-component of `F` is at least `δ`,
* the Hermitian part of `F` is at most `(1 + κ) δ`, `F(v, J v) ≤ ((1 + κ) δ + K) |v|²`,
* the norm of `F` is at most `A δ`, `|F(u, v)| ≤ (A δ + K) |u| |v|`.

For a solution of the large-parameter Seiberg–Witten equations `δ` is the density of the defect
energy and `F` the real curvature form of the twisting line. In dimension four the `ω`-component is
the sum of the two eigenvalues of the Hermitian part `v ↦ F(v, J v)`, so the first two conditions
say that these lie between `0` and `δ`, up to the errors `κ δ` and `K`. -/
structure IsCurvatureDensity
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (F : SmoothForm I M ℝ 2) (δ : M → ℝ) (κ A K : ℝ) : Prop where
  /-- The two-form is closed. -/
  isClosed : F.IsClosed
  /-- The density is continuous. -/
  continuous : Continuous δ
  /-- The density is nonnegative. -/
  nonneg : ∀ y, 0 ≤ δ y
  /-- The density is at most the Kähler component of the two-form, up to `K`. -/
  le_inner_add : ∀ y, δ y ≤
    alternatingFormInner (TangentSpace I y) 2 ((J.kahlerTwoForm hJ).val y) (F.val y) + K
  /-- The Hermitian part of the two-form is at most `(1 + κ) δ`, up to `K`. -/
  apply_self_le : ∀ y (v : TangentSpace I y),
    F.val y ![v, J y v] ≤ ((1 + κ) * δ y + K) * ‖v‖ ^ 2
  /-- The norm of the two-form is at most `A δ`, up to `K`. -/
  abs_apply_le : ∀ y (u v : TangentSpace I y), |F.val y ![u, v]| ≤ (A * δ y + K) * ‖u‖ * ‖v‖

/-- On a closed manifold the measure with a curvature density is finite. -/
private theorem IsCurvatureDensity.measure_univ_ne_top [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫}
    {F : SmoothForm I M ℝ 2} {δ : M → ℝ} {κ A K : ℝ} (h : IsCurvatureDensity hJ F δ κ A K) :
    ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)) univ ≠ ⊤ := by
  have := isFiniteMeasure_withDensity_ofReal (h.continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolume I M) (HasCompactSupport.of_compactSpace δ)).2
  exact measure_ne_top _ _

end Density

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J₀ : AlmostComplexStructure W} {b : OrthonormalBasis (Fin 4) ℝ W}
  {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} {S : W → W →L[ℝ] W}

/-- **A two-form in the unitary coframe.** Let `e` be a unitary Darboux chart for the Kähler form
`ω` of an orthogonal almost complex structure `J` on a four-manifold, with coframe `S`, and let
`b` be a unitary frame of the model. At a point `y` of the chart, the two-form `F`, read in the
chart, is `G ∘ S (e y)` for a two-form `G` on the model with the same Kähler component as `F`,
`G(b₀, b₁) + G(b₂, b₃) = ⟨ω, F⟩`, and with the bounds of `F` on complex lines and on pairs of
vectors. -/
private theorem exists_eq_compContinuousLinearMap_coframe
    (h : SmoothTwoForm.IsUnitaryDarbouxChart (J.kahlerTwoForm hJ) J J₀ e S)
    (h₀ : J₀ (b 0) = b 1) (h₂ : J₀ (b 2) = b 3) (F : SmoothForm I M ℝ 2) {y : M}
    (hy : y ∈ e.source) {B N : ℝ} (hB : ∀ v, F.val y ![v, J y v] ≤ B * ‖v‖ ^ 2) (hN₀ : 0 ≤ N)
    (hN : ∀ u v, |F.val y ![u, v]| ≤ N * ‖u‖ * ‖v‖) :
    ∃ G : W [⋀^Fin 2]→L[ℝ] ℝ,
      mpullbackWithin 𝓘(ℝ, W) I e.symm e.target F.val (e y) =
          G.compContinuousLinearMap (S (e y)) ∧
        G ![b 0, b 1] + G ![b 2, b 3] =
          alternatingFormInner (TangentSpace I y) 2 ((J.kahlerTwoForm hJ).val y) (F.val y) ∧
        (∀ u, G ![u, J₀ u] ≤ B * ‖u‖ ^ 2) ∧ ‖G‖ ≤ N := by
  obtain ⟨T, hT, hTJ⟩ := h.exists_linearIsometryEquiv (J.inner_eq_eval₂_kahlerTwoForm hJ) hy
  have hTsJ (u : W) : T.symm (J₀ u) = J y (T.symm u) := by
    rw [T.symm_apply_eq, hTJ, T.apply_symm_apply]
  let G : W [⋀^Fin 2]→L[ℝ] ℝ :=
    (F.val y).compContinuousLinearMap (T.symm : W →L[ℝ] TangentSpace I y)
  have hG (u v : W) : G ![u, v] = F.val y ![T.symm u, T.symm v] :=
    ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two _ _ _ _
  refine ⟨G, ?_, ?_, fun u ↦ ?_, ?_⟩
  · ext v
    obtain ⟨w, rfl⟩ : ∃ w : Fin 2 → TangentSpace I y, v = fun i ↦ mvfderiv I e y (w i) :=
      ⟨fun i ↦ ((e.bijective_mvfderiv (by simp) hy).surjective (v i)).choose,
        funext fun i ↦ ((e.bijective_mvfderiv (by simp) hy).surjective (v i)).choose_spec.symm⟩
    refine (e.mpullbackWithin_symm_apply_mvfderiv (by simp) F.val hy w).trans ?_
    refine congrArg (F.val y) (funext fun i ↦ ?_)
    exact (T.symm_apply_eq.2 (hT (w i)).symm).symm
  · -- `T⁻¹ b` is a unitary frame of the tangent space.
    rw [alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm hJ,
      AlmostComplexStructure.inner_kahlerForm_alternatingFormEquiv_symm (e := b.map T.symm)
        (by simp [← hTsJ, h₀]) (by simp [← hTsJ, h₂]), hG, hG]
    simp
  · rw [hG, hTsJ]
    simpa using hB (T.symm u)
  · refine G.opNorm_le_bound hN₀ fun v ↦ ?_
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, hG, Fin.prod_univ_two, ← mul_assoc]
    simpa using hN (T.symm (v 0)) (T.symm (v 1))

variable [MeasurableSpace W] [BorelSpace W]

/-- **Taubes's monotonicity inequality in a unitary Darboux chart.** Let `e` be a unitary Darboux
chart for the Kähler form of `J`, with coframe `S` and `‖S x - 1‖ ≤ L ‖x‖`, whose target contains
the ball of radius `R` about the origin, and let `δ` be a curvature density of `F`. Then the
measure `δ dx` of the chart satisfies the differential inequality of
`TauCeti.SeibergWitten.measure_closedBall_le_mul_one_add_mul_deriv_add_of_frame` at every radius
`0 < σ < R`. -/
private theorem toReal_withDensity_closedBall_le_of_isUnitaryDarbouxChart
    (h : SmoothTwoForm.IsUnitaryDarbouxChart (J.kahlerTwoForm hJ) J J₀ e S)
    (h₀ : J₀ (b 0) = b 1) (h₂ : J₀ (b 2) = b 3) {R L κ K A : ℝ} (hRe : ball 0 R ⊆ e.target)
    (hL : 0 ≤ L) (hS : ∀ x ∈ e.target, ‖S x - 1‖ ≤ L * ‖x‖) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    {F : SmoothForm I M ℝ 2} {δ : M → ℝ} (hF : IsCurvatureDensity hJ F δ κ A K)
    {σ : ℝ} (hσ : σ ∈ Ioo 0 R) :
    letI : FiniteDimensional ℝ W := b.toBasis.finiteDimensional_of_finite
    ((volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x))) (closedBall 0 σ)).toReal ≤
      σ / 2 * (1 + (1 + A * (1 + L * R) ^ 2) * ((2 + L * R) * L) * σ) * (1 + κ) *
        deriv (fun s ↦ ((volume.withDensity fun x ↦
          ENNReal.ofReal (δ (e.symm x))) (closedBall 0 s)).toReal) σ +
        K * (1 + L * R) ^ 2 * (1 + 2 * ((2 + L * R) * L) * R) *
          ((volume : Measure W).toSphere.real univ / 2 + volume.real (ball (0 : W) 1)) * σ ^ 4 := by
  have : FiniteDimensional ℝ W := b.toBasis.finiteDimensional_of_finite
  have hN₀ (y : M) : 0 ≤ A * δ y + K := add_nonneg (mul_nonneg hA (hF.nonneg y)) hK
  -- The form in the coframe, at every point of the chart.
  have hread (x : W) (hx : x ∈ e.target) := by
    have h := exists_eq_compContinuousLinearMap_coframe hJ h h₀ h₂ F (e.map_target hx)
      (hF.apply_self_le _) (hN₀ _) (hF.abs_apply_le _)
    rwa [e.right_inv hx] at h
  choose! G hFG hGω hGB hGn using hread
  have hσR : sphere (0 : W) σ ⊆ ball 0 R :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hσ.2)
  exact measure_closedBall_le_mul_one_add_mul_deriv_add_of_frame (μ := volume) (c := (0 : W))
    (F := mpullbackWithin 𝓘(ℝ, W) I e.symm e.target F.val) (G := G) (S := S) h₀ h₂ hκ hK hA hL
    (fun x hx ↦ ((e.contDiffOn_mpullbackWithin_symm F).contDiffAt
      (e.open_target.mem_nhds (hRe hx))).of_le (by simp))
    (fun x hx ↦ e.extDeriv_mpullbackWithin_symm_eq_zero hF.isClosed (hRe hx))
    (hF.continuous.comp_continuousOn (e.contMDiffOn_invFun.continuousOn.mono hRe))
    (fun x _ ↦ hF.nonneg _)
    (fun x hx ↦ by
      rw [hFG x (hRe hx), AlmostComplexStructure.compContinuousLinearMap_apply_add_apply_eq
        (by simpa using finrank_eq_card_basis b.toBasis) h₀ h₂ (h.inner_coframe x (hRe hx)),
        hGω x (hRe hx)]
      exact hF.le_inner_add _)
    (fun x hx ↦ hFG x (hRe (hσR hx))) (fun x hx ↦ h.inner_coframe x (hRe (hσR hx)))
    (fun x hx ↦ by simpa using hS x (hRe (hσR hx))) (fun x hx ↦ hGB x (hRe (hσR hx)))
    (fun x hx ↦ hGn x (hRe (hσR hx))) hσ

end Chart

/-- A basis `b` of a real four-space is a unitary frame of some complex structure: there is `J₀`
with `J₀ b₀ = b₁` and `J₀ b₂ = b₃`. -/
private theorem exists_almostComplexStructure_of_basis {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin 4) ℝ W) :
    ∃ J₀ : AlmostComplexStructure W, J₀ (b 0) = b 1 ∧ J₀ (b 2) = b 3 := by
  let T : W →ₗ[ℝ] W := b.constr ℝ ![b 1, -b 0, b 3, -b 2]
  have hT (i : Fin 4) : T (b i) = ![b 1, -b 0, b 3, -b 2] i := b.constr_basis ℝ _ i
  exact ⟨⟨T, b.ext fun i ↦ by fin_cases i <;> simp [hT]⟩, hT 0, hT 2⟩

section LowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [OpensMeasurableSpace W] {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}

/-- In a `Λ`-Lipschitz chart `e` the ball of radius `s` about `z` lies in the chart ball of radius
`Λ s`, so its measure is at most that of the chart ball. -/
private theorem measure_closedBall_le_of_chart {μ : Measure M} {ν : Measure W} {z : M}
    {Λ₀ : ℝ≥0} (he : LipschitzOnWith Λ₀ e e.source) {Λ : ℝ} (hΛ₀ : Λ₀ ≤ Λ) {R : ℝ}
    (hν : ∀ t ⊆ ball (e z) R, MeasurableSet t → μ (e.source ∩ e ⁻¹' t) ≤ ν t) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs : closedBall z s ⊆ e.source) (hsR : Λ * s < R) :
    μ (closedBall z s) ≤ ν (closedBall (e z) (Λ * s)) :=
  measure_closedBall_le_measure_closedBall_mul_of_dist_apply_le_mul_dist (s := e.source) (R := R)
    hs (fun y hy ↦ (he.dist_le_mul y (hs hy) z (hs (mem_closedBall_self hs₀))).trans (by gcongr))
    hν (Λ₀.coe_nonneg.trans hΛ₀) hsR

/-- A quadratic lower bound for the balls about `e z` in a chart `e` whose inverse is
`Λ`-Lipschitz, `Λ ≥ 1`, gives a quadratic lower bound for the balls about `z` in `M`. -/
private theorem ofReal_div_sq_mul_sq_le_measure_closedBall_of_chart {μ : Measure M} {ν : Measure W}
    {z : M} (hz : z ∈ e.source) {Λ₀ : ℝ≥0} (he : LipschitzOnWith Λ₀ e.symm e.target) {Λ : ℝ}
    (hΛ₀ : Λ₀ ≤ Λ) (hΛ : 1 ≤ Λ) {R : ℝ}
    (hν : ∀ t ⊆ ball (e z) R, MeasurableSet t → ν t ≤ μ (e.source ∩ e ⁻¹' t)) {a τ τ₁ : ℝ}
    (hτ₁ : τ₁ < R)
    (hlow : ∀ s, τ ≤ s → s ≤ τ₁ → ENNReal.ofReal (a * s ^ 2) ≤ ν (closedBall (e z) s))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : Λ * τ ≤ σ) (hσ₁ : Λ * σ ≤ τ₁) :
    ENNReal.ofReal (a / Λ ^ 2 * σ ^ 2) ≤ μ (closedBall z σ) := by
  have h₁ : σ ≤ Λ * σ := le_mul_of_one_le_left hσ₀ hΛ
  refine ofReal_div_mul_pow_le_measure_closedBall_of_dist_le_mul_dist_apply (e := e)
    (s := e.source) (fun y hy _ ↦ ?_) hν (one_pos.trans_le hΛ) hτ₁ hlow hσ
    ((h₁.trans hσ₁).trans (le_mul_of_one_le_left ((hσ₀.trans h₁).trans hσ₁) hΛ))
  have h := he.dist_le_mul _ (e.map_source hy) _ (e.map_source hz)
  rw [e.symm_apply_apply hy, e.symm_apply_apply hz] at h
  exact h.trans (by gcongr)

/-- Below the radius `Λ² c₀ / √r` the quadratic function `σ ↦ (c₁ / (Λ² c₀)²) σ²` is at most
`c₁ / r`. -/
private theorem div_sq_mul_sq_le_div {Λ c₀ c₁ r σ : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁)
    (hr : 0 < r) (hσ₀ : 0 ≤ σ) (hσ : σ ≤ Λ * (Λ * c₀ / √r)) :
    c₁ / (Λ * (Λ * c₀)) ^ 2 * σ ^ 2 ≤ c₁ / r := by
  calc c₁ / (Λ * (Λ * c₀)) ^ 2 * σ ^ 2
      ≤ c₁ / (Λ * (Λ * c₀)) ^ 2 * (Λ * (Λ * c₀ / √r)) ^ 2 := by gcongr
    _ = c₁ / r := by
        rw [← mul_div_assoc, div_pow, Real.sq_sqrt hr.le]
        field_simp

end LowerBound

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
  (hω : (J.kahlerTwoForm hJ).IsClosed) (hE : finrank ℝ E = 4)

include hω hE

/-- **Taubes's monotonicity inequality on a closed symplectic four-manifold.** Let the Kähler form
of `J` be closed, and fix `A, K ≥ 0`. There are radii `R, ρ > 0` and constants `Λ, C, K'` such that
every point `z` of `M` is the centre of a chart `e` into `ℝ⁴`, defined on `closedBall z ρ` and
onto a set containing `ball 0 R`, which is `Λ`-Lipschitz with its inverse and has the following
property. For every curvature density `δ` of a closed two-form with constants `κ ≥ 0`, `A` and `K`,
the chart carries `δ dvol` to the measure `δ dx`, and the energy `E(σ) = ∫_{|x| ≤ σ} δ dx`
satisfies

`E(σ) ≤ (σ / 2) (1 + C σ) (1 + κ) E'(σ) + K' σ⁴` for `0 < σ < R`.

The charts and the constants do not depend on the two-form, on `δ` or on `κ`. -/
theorem exists_forall_exists_chart_toReal_withDensity_closedBall_le {A K : ℝ} (hA : 0 ≤ A)
    (hK : 0 ≤ K) :
    ∃ R > 0, ∃ ρ > 0, ∃ Λ : ℝ≥0, ∃ C ≥ 0, ∃ K' ≥ 0, ∀ z : M,
      ∃ e : PartialDiffeomorph I 𝓘(ℝ, ℝ⁴) M ℝ⁴ ∞,
        z ∈ e.source ∧ e z = 0 ∧ ball 0 R ⊆ e.target ∧ closedBall z ρ ⊆ e.source ∧
        LipschitzOnWith Λ e e.source ∧ LipschitzOnWith Λ e.symm e.target ∧
        ∀ (F : SmoothForm I M ℝ 2) (δ : M → ℝ) (κ : ℝ), 0 ≤ κ →
          IsCurvatureDensity hJ F δ κ A K →
          (∀ t ⊆ e.target, MeasurableSet t →
            ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y))
                (e.source ∩ e ⁻¹' t) =
              (volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x))) t) ∧
          ∀ σ ∈ Ioo 0 R,
            ((volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x)))
                (closedBall 0 σ)).toReal ≤
              σ / 2 * (1 + C * σ) * (1 + κ) * deriv (fun s ↦
                ((volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x)))
                  (closedBall 0 s)).toReal) σ + K' * σ ^ 4 := by
  obtain ⟨J₀, h₀, h₂⟩ :=
    exists_almostComplexStructure_of_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [OrthonormalBasis.coe_toBasis] at h₀ h₂
  have hsymp : SmoothTwoForm.IsSymplectic (J.kahlerTwoForm hJ) :=
    ⟨hω, (J.compatible_kahlerTwoForm hJ).isNondegenerate⟩
  obtain ⟨R, hR, ρ, hρ, L, Λ, hchart⟩ := hsymp.exists_forall_isUnitaryDarbouxChart
    (J.compatible_kahlerTwoForm hJ)
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂)
    (by rw [finrank_euclideanSpace_fin, hE]) isCompact_univ
  refine ⟨R, hR, ρ, hρ, Λ, (1 + A * (1 + L * R) ^ 2) * ((2 + L * R) * L), by positivity,
    K * (1 + L * R) ^ 2 * (1 + 2 * ((2 + L * R) * L) * R) *
      ((volume : Measure ℝ⁴).toSphere.real univ / 2 + volume.real (ball (0 : ℝ⁴) 1)),
    by positivity, fun z ↦ ?_⟩
  obtain ⟨e, S, h, hz, hz₀, hRe, hρe, he, he', hS⟩ := hchart z (mem_univ z)
  refine ⟨e, hz, hz₀, hRe, hρe, he, he', fun F δ κ hκ hF ↦ ⟨fun t ht htm ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · exact h.withDensity_inter_preimage (J.inner_eq_eval₂_kahlerTwoForm hJ) htm ht _
  · exact toReal_withDensity_closedBall_le_of_isUnitaryDarbouxChart hJ h h₀ h₂ hRe L.coe_nonneg
      hS hκ hK hA hF hσ

/-- **Quadratic upper density bound on a closed symplectic four-manifold.** Let the Kähler form of
`J` be closed, and fix `A, K, C₁, m ≥ 0` and `c₀ > 0`. There is a constant `b > 0` such that for
every `r ≥ 1` and every curvature density `δ` of a closed two-form with constants `C₁ / √r`, `A`
and `K`, whose measure `μ = δ dvol` has total mass at most `m`,

`μ (closedBall z σ) ≤ b σ²` for every point `z` and every radius `σ ≥ c₀ / √r`. -/
theorem exists_forall_withDensity_closedBall_le {A K C₁ m c₀ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m) (hc₀ : 0 < c₀) :
    ∃ b > 0, ∀ r, 1 ≤ r → ∀ (F : SmoothForm I M ℝ 2) (δ : M → ℝ),
      IsCurvatureDensity hJ F δ (C₁ / √r) A K →
      ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)) univ ≤ ENNReal.ofReal m →
      ∀ (z : M) (σ : ℝ), c₀ / √r ≤ σ →
        ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)) (closedBall z σ) ≤
          ENNReal.ofReal (b * σ ^ 2) := by
  obtain ⟨R, hR, ρ, hρ, Λ₀, C, hC, K', hK', hchart⟩ :=
    exists_forall_exists_chart_toReal_withDensity_closedBall_le hJ hω hE hA hK
  -- Work with a Lipschitz constant `Λ ≥ 1`.
  set Λ : ℝ := max Λ₀ 1
  have hΛ : 0 < Λ := lt_max_of_lt_right one_pos
  obtain ⟨b, hb, hup⟩ := TauCeti.exists_forall_measure_closedBall_le_of_ae_le (X := ℝ⁴) hC hC₁ hK'
    hm (mul_pos hΛ hc₀) (half_pos hR)
  -- Up to the radius `ρ₁` the chart gives the bound; beyond it the total mass does.
  set ρ₁ := min ρ (R / 2 / Λ)
  have hρ₁ : 0 < ρ₁ := by positivity
  refine ⟨b * Λ ^ 2 + m / ρ₁ ^ 2, by positivity, fun r hr F δ hF hmass z σ hσ ↦ ?_⟩
  have hσ₀ : 0 < σ := (by positivity : 0 < c₀ / √r).trans_le hσ
  rcases le_total σ ρ₁ with hσρ | hσρ
  · obtain ⟨e, hz, hz₀, hRe, hρe, he, -, hF'⟩ := hchart z
    obtain ⟨hvol, hmono⟩ := hF' F δ _ (by positivity) hF
    have hν := hup r hr (volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x))) 0
      (by
        rw [← hvol _ ((closedBall_subset_ball (half_lt_self hR)).trans hRe)
          measurableSet_closedBall]
        exact (measure_mono (subset_univ _)).trans hmass)
      (.of_forall fun s hs ↦ hmono s ⟨(by positivity : 0 ≤ Λ * c₀ / √r).trans_lt hs.1,
        hs.2.trans (half_lt_self hR)⟩)
    rw [← hz₀] at hν hRe
    refine (measure_closedBall_le_ofReal_mul_mul_pow_of_dist_apply_le_mul_dist (e := e)
      (s := e.source) (R := R) (R₁ := ρ) hρe (fun y hy ↦ ?_)
      (fun t ht htm ↦ (hvol t (ht.trans hRe) htm).le) hΛ.le (half_lt_self hR) hν
      (hσρ.trans (min_le_left _ _)) ?_ ?_).trans ?_
    · exact (he.dist_le_mul y (hρe hy) z hz).trans (by gcongr; exact le_max_left _ _)
    · rw [mul_div_assoc]
      gcongr
    · rw [mul_comm, ← le_div_iff₀ hΛ]
      exact hσρ.trans (min_le_right _ _)
    · gcongr
      have : 0 ≤ m / ρ₁ ^ 2 := by positivity
      linarith
  · refine ((measure_mono (subset_univ _)).trans hmass).trans (ENNReal.ofReal_le_ofReal ?_)
    calc m = m / ρ₁ ^ 2 * ρ₁ ^ 2 := by field_simp
      _ ≤ (b * Λ ^ 2 + m / ρ₁ ^ 2) * σ ^ 2 := by
          gcongr
          linarith [show 0 ≤ b * Λ ^ 2 by positivity]

/-- **Quadratic lower density bound on a closed symplectic four-manifold.** Let the Kähler form of
`J` be closed, and fix `A, K, C₁ ≥ 0` and `c₀, c₁ > 0`. There are constants `a, σ₀ > 0` such that
for every `r ≥ 1` and every curvature density `δ` of a closed two-form with constants `C₁ / √r`,
`A` and `K`, the measure `μ = δ dvol` satisfies

`μ (closedBall z σ) ≥ a σ²` for `c₀ / √r ≤ σ ≤ σ₀`

at every point `z` where this holds at the smallest scale, `μ (closedBall z (c₀ / √r)) ≥ c₁ / r`. -/
theorem exists_forall_ofReal_mul_sq_le_withDensity_closedBall {A K C₁ c₀ c₁ : ℝ} (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ a > 0, ∃ σ₀ > 0, ∀ r, 1 ≤ r → ∀ (F : SmoothForm I M ℝ 2) (δ : M → ℝ),
      IsCurvatureDensity hJ F δ (C₁ / √r) A K → ∀ z : M,
      ENNReal.ofReal (c₁ / r) ≤
        ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y))
          (closedBall z (c₀ / √r)) →
      ∀ σ, c₀ / √r ≤ σ → σ ≤ σ₀ → ENNReal.ofReal (a * σ ^ 2) ≤
        ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)) (closedBall z σ) := by
  obtain ⟨R, hR, ρ, hρ, Λ₀, C, hC, K', hK', hchart⟩ :=
    exists_forall_exists_chart_toReal_withDensity_closedBall_le hJ hω hE hA hK
  set Λ : ℝ := max Λ₀ 1
  have hΛ₁ : 1 ≤ Λ := le_max_right _ _
  have hΛ : 0 < Λ := one_pos.trans_le hΛ₁
  obtain ⟨a, ha, τ₀, hτ₀, hlow⟩ :=
    TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le (X := ℝ⁴) hC hC₁ hK'
      (mul_pos hΛ hc₀) hc₁ (half_pos hR)
  set τ₁ := min τ₀ (R / 2)
  have : 0 < τ₁ := by positivity
  have hτ₁R : τ₁ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  refine ⟨min (a / Λ ^ 2) (c₁ / (Λ * (Λ * c₀)) ^ 2), by positivity, min ρ (τ₁ / Λ),
    by positivity, fun r hr F δ hF z hbase σ hσ hσσ₀ ↦ ?_⟩
  have hF₀ : 0 ≤ c₀ / √r := by positivity
  have hσρ : c₀ / √r ≤ ρ := hσ.trans (hσσ₀.trans (min_le_left _ _))
  have hΛσ : Λ * σ ≤ τ₁ := (le_div_iff₀' hΛ).1 (hσσ₀.trans (min_le_right _ _))
  have hΛR : Λ * (c₀ / √r) < R := (mul_le_mul_of_nonneg_left hσ hΛ.le).trans_lt (hΛσ.trans_lt hτ₁R)
  obtain ⟨e, hz, hz₀, hRe, hρe, he, he', hF'⟩ := hchart z
  obtain ⟨hvol, hmono⟩ := hF' F δ _ (by positivity) hF
  set μ := (riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (δ (e.symm x))
  rw [← hz₀] at hRe
  have hfin (s : ℝ) (hs : s < R) : ν (closedBall (e z) s) ≠ ⊤ := by
    rw [← hvol _ ((closedBall_subset_ball hs).trans hRe) measurableSet_closedBall]
    exact ne_top_of_le_ne_top hF.measure_univ_ne_top (measure_mono (subset_univ _))
  -- The ball of radius `c₀ / √r` about `z` lies in the chart ball of radius `Λ c₀ / √r`.
  have hbase' : ENNReal.ofReal (c₁ / r) ≤ ν (closedBall (e z) (Λ * (c₀ / √r))) :=
    hbase.trans <| measure_closedBall_le_of_chart he (le_max_left _ _)
      (fun t ht htm ↦ (hvol t (ht.trans hRe) htm).le) hF₀
      ((closedBall_subset_closedBall hσρ).trans hρe) hΛR
  have hν := hlow r hr ν (e z) (hfin _ (half_lt_self hR))
    (.of_forall fun s hs ↦ by
      rw [hz₀]
      exact hmono s ⟨(by positivity : 0 ≤ Λ * c₀ / √r).trans_lt hs.1,
        hs.2.trans (half_lt_self hR)⟩)
    (by
      rw [mul_div_assoc]
      exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ hΛR)).1 hbase')
  rcases le_total (Λ * (Λ * c₀ / √r)) σ with hσ₁ | hσ₁
  · refine le_trans ?_ (ofReal_div_sq_mul_sq_le_measure_closedBall_of_chart hz he'
      (le_max_left _ _) hΛ₁ (fun t ht htm ↦ (hvol t (ht.trans hRe) htm).ge) hτ₁R
      (fun s hs hsτ ↦ hν s hs (hsτ.trans (min_le_left _ _))) (hF₀.trans hσ) hσ₁ hΛσ)
    gcongr
    exact min_le_left _ _
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (hbase.trans (measure_mono (closedBall_subset_closedBall hσ)))
    refine le_trans ?_ (div_sq_mul_sq_le_div hΛ hc₀ hc₁.le (by linarith) (hF₀.trans hσ) hσ₁)
    gcongr
    exact min_le_right _ _

/-- **Taubes's packing bound on a closed symplectic four-manifold.** Let the Kähler form of `J` be
closed, and fix `A, K, C₁, m ≥ 0` and `c₀, c₁ > 0`. There are constants `N ≥ 0` and `σ₀ > 0` such
that for every `r ≥ 1` and every curvature density `δ` of a closed two-form with constants
`C₁ / √r`, `A` and `K`, whose measure `μ = δ dvol` has total mass at most `m`, the following holds.
A set `Z` of points `z` with `μ (closedBall z (c₀ / √r)) ≥ c₁ / r` is covered by at most `N / σ²`
closed balls of radius `σ` centred in `Z`, for every `0 < σ ≤ σ₀` with `r ≥ (2 c₀ / σ)²`. -/
theorem exists_forall_coveringNumber_le {A K C₁ m c₀ c₁ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ N ≥ 0, ∃ σ₀ > (0 : ℝ), ∀ r, 1 ≤ r → ∀ (F : SmoothForm I M ℝ 2) (δ : M → ℝ),
      IsCurvatureDensity hJ F δ (C₁ / √r) A K →
      ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y)) univ ≤ ENNReal.ofReal m →
      ∀ Z : Set M, (∀ z ∈ Z, ENNReal.ofReal (c₁ / r) ≤
        ((riemannianVolume I M).withDensity fun y ↦ ENNReal.ofReal (δ y))
          (closedBall z (c₀ / √r))) →
      ∀ σ : ℝ≥0, σ ≠ 0 → (σ : ℝ) ≤ σ₀ → (2 * c₀ / σ) ^ 2 ≤ r →
        (coveringNumber σ Z : ℝ≥0∞) ≤ ENNReal.ofReal (N / σ ^ 2) := by
  obtain ⟨a, ha, σ₀, hσ₀, hlow⟩ :=
    exists_forall_ofReal_mul_sq_le_withDensity_closedBall hJ hω hE hA hK hC₁ hc₀ hc₁
  refine ⟨4 * m / a, by positivity, 2 * σ₀, by positivity,
    fun r hr F δ hF hmass Z hZ σ hσ hσσ₀ hrσ ↦ ?_⟩
  refine (coveringNumber_le_of_mul_sq_le_measure_closedBall_of_sq_le ha
    (fun z hz ↦ hlow r hr F δ hF z (hZ z hz)) hσ hσσ₀ hrσ).trans ?_
  refine (mul_le_mul_right ((measure_mono (subset_univ _)).trans hmass) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Global

end TauCeti.SeibergWitten
