/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Height
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Carrier
import TauCeti.Analysis.Sobolev.Conformal.APriori
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.FrameChange
import all TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Carrier

/-!
# Regularity of the Floer solutions near a given one after a generic perturbation

Let `σ` be a nondegenerate two-form on a closed manifold `M`, let `U` be a connected open subset of
the plane with a weight `ρ` of bounded geometry which has a height function, such as the pair of
pants with its cylindrical weight, and let `u : U → M` solve the Floer equation of smooth data
`(K, J)`. This file shows that if the linearized operator at `u` is Fredholm of index at most `0` in
a chart along `u` with uniform coefficients (`TauCeti.SmoothTwoForm.IsFloerChart`), then, after a
generic small perturbation of `K`, every solution uniformly close to `u` is regular: its linearized
operator is onto, in every chart with uniform coefficients along that solution.

The perturbations are the forms `h(z, e x) ds`, for a smooth embedding `e : M → V` in a normed space
and `h` in the separable Banach carrier `TauCeti.SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C` of the
smooth functions supported in a compact set `C ⊆ U × V`.

## Main result

* `exists_isNowhereDense_supportedInCarrier_forall_surjective_jetOperator`, in the namespace
  `TauCeti.SmoothTwoForm.IsFloerChart`.

## The proof

The Sard–Smale theorem in the chart `Φ` along `u`
(`exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) concerns the solutions `z ↦ Φ z (ξ z)` whose coordinate `ξ`
is small in `W^{1,p}`. Two steps remain.

* **A priori estimate.** If `v` solves the perturbed equation and is uniformly close to `u`, then
  `v z = Φ z (ξ z)` with `ξ` uniformly small. As the operator at `u` is Fredholm and the
  perturbation has compact support, `ξ` is in `W^{1,p}` with small norm
  (`TauCeti.ConformalSobolev.IsHeight.exists_pos_forall_exists_norm_lt_ae_eq_orthonormalJet`).
* **Change of frame.** The linearization at `ξ` of the equation in the chart is the covariant
  linearized operator along `v` in the frame `∂Φ(z, ξ z)`. So if it is onto, then so is the operator
  in any other chart along `v`, once the latter has closed range
  (`TauCeti.SmoothTwoForm.IsFloerChart.surjective_jetOperator_of_forall_exists`).

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Set TopologicalSpace
  TauCeti.ConformalSobolev TauCeti.Floer
open scoped Distributions ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M} {Φ : ℝ × ℝ → F → M} {r : ℝ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {e : M → V} {C : Compacts ((ℝ × ℝ) × V)}

section Perturbation

variable (hσ : σ.IsNondegenerate) (hρ : IsWeight U ρ)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (⊤ : ℕ∞) (uncurry Φ) (U ×ˢ ball 0 r))
  (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
  (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
  (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) {r' : ℝ} (hr' : r' < r)

include hσ hρ hΦ hi he hCU hr'

/-- The change of the zeroth-order term of the Floer equation in a chart under a perturbation from
the carrier is uniformly `C¹` on smaller balls. -/
private theorem isUniformlyC1On_perturbation (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    IsUniformlyC1On U (ball 0 r') fun z y ↦ (√(ρ z))⁻¹ • -(fiberChartFrame I Φ z y).inverse
      (σ.hamiltonianVectorField
        (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) (Φ z y)) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  refine .smul_of_contDiffOn hρ.isOpen (C.isCompact.image continuous_fst)
    (image_subset_iff.2 fun _ h ↦ (hCU h).1) hr'
    (hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne') ?_
    fun z hz y _ ↦ by rw [hamiltonianVectorField_comp_eq_zero _ hz, map_zero, neg_zero]
  exact ((hσ.contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap (m := 1) (C := C)
    hρ.isOpen (hΦ.of_le (by simp)) hi he).neg.comp (f := fun q : (ℝ × ℝ) × F ↦ ((h, q.1), q.2))
      (by fun_prop) fun q hq ↦ ⟨⟨mem_univ _, hq.1⟩, hq.2⟩)

/-- The change of the zeroth-order term of the Floer equation in a chart under a small perturbation
from the carrier is small, uniformly over `U`, and vanishes off a compact set. -/
private theorem eventually_norm_perturbation_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C in 𝓝 0, ∀ z ∈ U, ∀ y ∈ ball (0 : F) r',
      ‖(√(ρ z))⁻¹ • -(fiberChartFrame I Φ z y).inverse (σ.hamiltonianVectorField
        (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) (Φ z y))‖ ≤
          (Prod.fst '' (C : Set ((ℝ × ℝ) × V))).indicator (fun _ ↦ ε) z := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  set Q := Prod.fst '' (C : Set ((ℝ × ℝ) × V))
  have hQ : IsCompact Q := C.isCompact.image continuous_fst
  have hQU : Q ⊆ U := image_subset_iff.2 fun _ h ↦ (hCU h).1
  let f (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) (q : (ℝ × ℝ) × F) : F :=
    (√(ρ q.1))⁻¹ • -(fiberChartFrame I Φ q.1 q.2).inverse (σ.hamiltonianVectorField
      (fun x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (q.1, e x)) (Φ q.1 q.2))
  have hf (q : (ℝ × ℝ) × F) (hq : q ∈ U ×ˢ ball 0 r) : ContinuousAt (uncurry f) (0, q) := by
    have hw : ContinuousAt (fun z ↦ (√(ρ z))⁻¹) q.1 :=
      (hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds hq.1)).sqrt.inv₀
        (Real.sqrt_pos.2 (hρ.pos _ hq.1)).ne'
    have hX := (hσ.contDiffOn_inverse_hamiltonianVectorField_supportedInCarrierMap (m := 1)
      (C := C) hρ.isOpen (hΦ.of_le (by simp)) hi he).continuousOn.continuousAt
        (((isOpen_univ.prod hρ.isOpen).prod isOpen_ball).mem_nhds
          (x := ((0, q.1), q.2)) ⟨⟨mem_univ _, hq.1⟩, hq.2⟩)
    exact (ContinuousAt.comp (x := ((0 : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), q)) hw
      (continuous_snd.fst.continuousAt)).smul (ContinuousAt.comp
        (f := fun a : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × ((ℝ × ℝ) × F) ↦
          ((a.1, a.2.1), a.2.2)) (x := (0, q)) hX (by fun_prop)).neg
  have hf0 (q : (ℝ × ℝ) × F) : f 0 q = 0 := by simp [f, hamiltonianVectorField_const]
  have h := (hQ.prod (isCompact_closedBall (0 : F) r')).eventually_forall_of_forall_eventually
    (x₀ := (0 : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)) (P := fun h q ↦ ‖f h q‖ < ε)
    fun q hq ↦ (hf q ⟨hQU hq.1, closedBall_subset_ball hr' hq.2⟩).norm.eventually_lt_const
      (by simpa only [uncurry_apply_pair, hf0, norm_zero] using hε)
  filter_upwards [h] with h hh z _ y hy
  by_cases hzQ : z ∈ Q
  · rw [indicator_of_mem hzQ]
    exact (hh (z, y) ⟨hzQ, ball_subset_closedBall hy⟩).le
  · rw [indicator_of_notMem hzQ, hamiltonianVectorField_comp_eq_zero _ hzQ, map_zero, neg_zero,
      smul_zero, norm_zero]

end Perturbation

omit [FiniteDimensional ℂ F] in
/-- The coordinate in a chart of a solution of the Floer equation solves the equation in the chart,
in the orthonormal frame. -/
private theorem orthonormalJet_add_eq_zero (hρ : IsWeight U ρ) (hΦ : IsFloerChart σ U ρ K J u Φ r)
    {Ks Kt : ℝ × ℝ → M → ℝ} {v : ℝ × ℝ → M} {ξ : ℝ × ℝ → F} (hξd : ContDiffOn ℝ 1 ξ U)
    (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) {z : ℝ × ℝ} (hz : z ∈ U)
    (hv : σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt v z = 0) :
    (orthonormalJet ρ ξ z).2.1 + fiberChartStructure
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z (ξ z)
          (orthonormalJet ρ ξ z).2.2 +
      (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt Φ z (ξ z) = 0 := by
  refine (σ.floerOperator_fiberChart_eq_zero_iff_orthonormalJet _ Ks Kt (hρ.pos z hz)
    ((hΦ.contMDiffOn.contMDiffAt ((hρ.isOpen.prod isOpen_ball).mem_nhds
      ⟨hz, (hξ z hz).1⟩)).mdifferentiableAt (by simp)) (hΦ.isInvertible z hz _ (hξ z hz).1)
    ((hξd.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero)).1 ?_
  rw [← σ.floerOperator_congr_of_eventuallyEq _ Ks Kt
    (eventually_of_mem (hρ.isOpen.mem_nhds hz) fun w hw ↦ (hξ w hw).2.symm), hv, map_zero]

/-- **Solutions near the centre of a chart are small in `W^{1,p}`.** Let `Φ` be a chart with uniform
coefficients along a solution `u` of the Floer equation of `(K, J)` with Fredholm linearization, and
let `δ > 0` and `0 < r' < r`. For small `h`, every solution `v` for the data perturbed by `h` which
is uniformly close to `u` is of the form `v z = Φ z (ξ z)` for a section `ξ` with values in the ball
of radius `r'`, of norm less than `δ` in `W^{1,p}`. -/
private theorem exists_isOpen_eventually_exists_coordinate (hσ : σ.IsNondegenerate)
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) (hΦ : IsFloerChart σ U ρ K J u Φ r)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (he : ContMDiff I 𝓘(ℝ, V) (⊤ : ℕ∞) e) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (hD : ((jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
      fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL).IsFredholm)
    {δ : ℝ} (hδ : 0 < δ) {r' : ℝ} (hr₀ : 0 < r') (hr' : r' < r) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∀ᶠ h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C in 𝓝 0, ∀ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U →
        (∀ z ∈ U, σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1 +
            supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x))
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z = 0) →
        (∀ z ∈ U, (u z, v z) ∈ D) →
        ∃ ξ : ℝ × ℝ → F, (∀ z ∈ U, ξ z ∈ ball 0 r' ∧ Φ z (ξ z) = v z) ∧
          ∃ x : ConformalSobolev.W1p F U ρ p, ‖x‖ < δ ∧
            (x : Lp (F × F × F) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hU := hρ.isOpen
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hΦ.pos
  have hK₂ (z) (hz : z ∈ U) (x : M) (v : ℂ) : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x) := (hK z hz x v).of_le (by simp)
  have hJ₁ (α) : ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target) :=
    (hJ α).of_le (by simp)
  have hfl := hΦ.floerOperator_eq_zero hU hu
  rw [jetOperator_congr_ae ((ae_areaMeasure_mem hU.measurableSet).mono
    fun z hz ↦ hΦ.floerFrameConformalJetCoeff_eq hU hu hσ hK₂ hJ₁ htor hz)] at hD
  obtain ⟨ε, hε, h⟩ := hτ.exists_pos_forall_exists_norm_lt_ae_eq_orthonormalJet
    (C := 1) hρ hp hpt hΦ.pos hΦ.isUniformlyC1On_structure (fun z hz ↦ by
      rw [hΦ.fiberChartStructure_zero hz]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [norm_smul])
    hΦ.isUniformlyC1On_zerothOrder (fun z hz ↦ by
      rw [(σ.fiberChartZerothOrder_eq_zero_iff _ _ _ (hΦ.isInvertible z hz 0 h0)).2 (hfl z hz),
        smul_zero]) hD.finite_ker hD.isClosed_range (C.isCompact.image continuous_fst)
    (image_subset_iff.2 fun _ h ↦ (hCU h).1) hδ
  obtain ⟨D, hDo, hDd, hDr⟩ := hΦ.exists_isOpen (min ε r') (lt_min hε hr₀)
  refine ⟨D, hDo, hDd, (eventually_norm_perturbation_le hσ hρ hΦ.contMDiffOn hΦ.isInvertible he hCU
    hr' hε).mono fun h' hh' v hv hvF hvD ↦ ?_⟩
  choose! ξ hξ using fun z hz ↦ hDr z hz (v z) (hvD z hz)
  have hξr (z) (hz : z ∈ U) : ξ z ∈ ball 0 r' ∧ Φ z (ξ z) = v z :=
    ⟨ball_subset_ball (min_le_right _ _) (hξ z hz).1, (hξ z hz).2⟩
  have hξr₀ (z) (hz : z ∈ U) : ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z :=
    ⟨ball_subset_ball hr'.le (hξr z hz).1, (hξr z hz).2⟩
  have hξc := hΦ.contDiffOn_of_apply_eq hU le_rfl (by simp) hv hξr₀
  refine ⟨ξ, hξr, h hξc (fun z hz ↦ mem_ball_zero_iff.1
    (ball_subset_ball (min_le_left _ _) (hξ z hz).1)) fun z hz ↦ ?_⟩
  -- The equation of the unperturbed data holds up to the change of the zeroth-order term.
  have hfl' := orthonormalJet_add_eq_zero hρ hΦ hξc hξr₀ hz (hvF z hz)
  rw [inv_sqrt_smul_fiberChartZerothOrder_add (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    he _ (((hK z hz _ 1).comp _
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)),
    ← add_assoc, add_eq_zero_iff_eq_neg] at hfl'
  rw [hfl', norm_neg]
  exact hh' z hz _ (hξr z hz).1

section Chart

variable [I.Boundaryless] (hΦ : IsFloerChart σ U ρ K J u Φ r)
  (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hUc : IsPreconnected U)
  (hσ : σ.IsNondegenerate)
  (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
  (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
  (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
  (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ)
  (hC : ∃ z ∈ U, (z, e (u z)) ∈ interior (C : Set ((ℝ × ℝ) × V)))
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  (hD : let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
      fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
    D.IsFredholm ∧ D.index ≤ 0)

include hΦ hρ hUc hσ hK hJ hu he hCU hC htor hp hpt hD

/-- The Sard–Smale theorem in the chart `Φ` along `u`, for the solutions whose coordinate `ξ` in the
chart has a small jet in `W^{1,p}`. -/
private theorem exists_pos_isNowhereDense_forall_exists_firstOrderJetCoeff_eq :
    ∃ δ > 0, ∃ N : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), IsNowhereDense N ∧
      ∀ᶠ h in 𝓝 0, h ∉ N →
        let A := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ
        let G := fun z y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1 +
            supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x))
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
        ∀ (ξ : ℝ × ℝ → F) (x : ConformalSobolev.W1p F U ρ p), ContinuousOn ξ U → ‖x‖ < δ →
          (x : Lp (F × F × F) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ →
          (∀ z ∈ U, (orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 +
            G z (ξ z) = 0) →
          ∀ φ : Lp F p (areaMeasure U ρ), ∃ k : ConformalSobolev.W1p F U ρ p,
            ∀ᵐ z ∂areaMeasure U ρ, firstOrderJetCoeff (A z (ξ z))
              ((fderiv ℝ (A z) (ξ z)).flip (orthonormalJet ρ ξ z).2.2 + fderiv ℝ (G z) (ξ z))
                ((k : Lp (F × F × F) p (areaMeasure U ρ)) z) = φ z := by
  have hρw := hρ.isWeight
  have hU := hρw.isOpen
  have hslice (z : ℝ × ℝ) (y : M) : ContMDiffAt I (𝓘(ℝ, ℝ × ℝ).prod I) (⊤ : ℕ∞)
      (fun y : M ↦ (z, y)) y := contMDiffAt_const.prodMk contMDiffAt_id
  have hKs (z) (hz : z ∈ U) (y : M) :
      MDifferentiableAt I 𝓘(ℝ) (K (equivRealProdCLM.symm z) · 1) y :=
    ((hK z hz _ 1).comp _ (hslice z _)).mdifferentiableAt (by simp)
  obtain ⟨U', hU', N, hN, hreg⟩ :=
    hσ.exists_isNowhereDense_supportedInCarrier_forall_exists_linearization_eq htor hρ he hCU (by
        obtain ⟨z, hz, hzC⟩ := hC
        exact ⟨z, hz, by rwa [hΦ.apply_zero z hz]⟩) hΦ.pos hΦ.isInvertible
      (fun z hz ↦ (contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
        ((hJ _).of_le (by simp)) hz).mdifferentiableAt one_ne_zero)
      (fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK z hz _ 1).of_le (by simp)))
      (fun z hz ↦ hσ.mdifferentiableAt_hamiltonianVectorField_perturbation
        ((hK z hz _ Complex.I).of_le (by simp)))
      (hΦ.floerOperator_eq_zero hU hu) hp hpt hUc (m := 1) (hΦ.contMDiffOn.of_le (by simp))
      (isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_structure)
      (isUniformlyContDiffOn_one_iff.2 hΦ.isUniformlyC1On_zerothOrder) hΦ.apply_I_smul
      (fun z hz y _ ↦ hKs z hz _) hD.1 ((Int.toNat_eq_zero.2 hD.2).trans_lt one_pos)
  -- `U'` contains a product of a ball of radius `δ` and a neighbourhood of `0` in the carrier.
  rw [← Prod.mk_zero_zero, mem_nhds_prod_iff] at hU'
  obtain ⟨S, hS, S', hS', hSU⟩ := hU'
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨δ, hδ, N, hN, ?_⟩
  filter_upwards [hS'] with h hhS hhN A G ξ x hξc hxδ hx hξ φ
  have hxξ : EqOn (continuousValue p hρ x) ξ U := eqOn_continuousValue_of_ae_eq hρ hp hpt
    hξc (hx.mono fun z hz ↦ by rw [hz, orthonormalJet_apply])
  have hUae : ∀ᵐ z ∂areaMeasure U ρ, z ∈ U := ae_areaMeasure_mem hU.measurableSet
  obtain ⟨k, hk⟩ := (hreg x h (hSU ⟨hδS (mem_ball_zero_iff.2 hxδ), hhS⟩)).2 (by
    filter_upwards [hx, hUae] with z h₁ hz
    rw [h₁, hxξ hz]
    exact hξ z hz) hhN φ
  refine ⟨k, ?_⟩
  filter_upwards [hk, hx, fst_ae_eq_continuousValue hρ hp hpt k, hUae] with z h₁ h₂ h₃ hz
  rw [firstOrderJetCoeff_apply, add_apply, ContinuousLinearMap.flip_apply, h₃, ← h₁,
    hxξ hz, h₂, ← add_assoc]

include hτ in
/-- **Generic regularity of the Floer solutions near a given one.** Let `σ` be a nondegenerate
two-form on a closed manifold `M`, `U` a connected open subset of the plane with a weight `ρ` of
bounded geometry and a height function `τ`, and `K`, `J` smooth Floer data on `U`. Let `Φ` be a
chart with uniform coefficients along a solution `u` of the Floer equation of `(K, J)`, in which the
linearized operator `W^{1,p}_0(U, F) → Lᵖ(U, F)` is Fredholm of index at most `0`, for a
torsion-free connection and some `2 < p < ∞`. Let `e : M → V` be a smooth embedding in a normed
space and `C ⊆ U × V` a compact set whose interior contains `(z, e (u z))` for some `z ∈ U`. For `h`
in the separable Banach carrier of the smooth functions supported in `C`, let
`K_h = K + h(z, e x) ds`.

Then there are a neighbourhood `D` of the diagonal of `M` and a nowhere dense subset `N` of the
carrier such that for all small `h ∉ N` the following holds. Let `v` be a solution of class `C²` of
the Floer equation of `(K_h, J)` with `(u z, v z) ∈ D` for all `z ∈ U`. In every chart with uniform
coefficients along `v`, and for every torsion-free connection, the linearized operator at `v` is
onto if its range is closed. -/
theorem IsFloerChart.exists_isNowhereDense_supportedInCarrier_forall_surjective_jetOperator
    [T2Space M] [CompactSpace M] :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
    ∃ N : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), IsNowhereDense N ∧
      ∀ᶠ h in 𝓝 0, h ∉ N →
        let K' := fun w x ↦ K w x + perturbationOfComponents
          (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) 0 w x
        ∀ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 v U →
          (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
            (σ.perturbedMFDeriv (fun z x ↦ K' (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K' (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) →
          (∀ z ∈ U, (u z, v z) ∈ D) →
          ∀ (Ψ : ℝ × ℝ → F → M) (r' : ℝ), IsFloerChart σ U ρ K' J v Ψ r' →
          ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _), cov'.IsTorsionFree →
            let D' := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov' ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ K' (equivRealProdCLM.symm z) y 1)
                (fun z y ↦ K' (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Ψ z 0)
                fun z ↦ fiberChartFrame I Ψ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
            IsClosed (range D') → Surjective D' := by
  have hρw := hρ.isWeight
  have hU := hρw.isOpen
  have hr : 0 < r / 2 := half_pos hΦ.pos
  have hr' : r / 2 < r := half_lt_self hΦ.pos
  obtain ⟨δ, hδ, N, hN, hreg⟩ := exists_pos_isNowhereDense_forall_exists_firstOrderJetCoeff_eq hΦ hρ
    hUc hσ hK hJ hu he hCU hC htor hp hpt hD
  obtain ⟨D, hDo, hDd, hDh⟩ := exists_isOpen_eventually_exists_coordinate (C := C) hσ hρw hτ hΦ hK
    hJ hu he.contMDiff hCU htor (ENNReal.one_lt_two.trans hp) hpt hD.1 hδ hr hr'
  refine ⟨D, hDo, hDd, N, hN, ?_⟩
  filter_upwards [hDh, hreg] with h hh hhS hhN K' v hv hvF hvD Ψ r' hΨ cov' htor' D' hcl
  have hK's : (fun z x ↦ K' (equivRealProdCLM.symm z) x 1) = fun z x ↦
      K (equivRealProdCLM.symm z) x 1 +
        supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x) := by
    ext z x
    simp [K']
  have hK't : (fun z x ↦ K' (equivRealProdCLM.symm z) x Complex.I) =
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I := by
    ext z x
    simp [K']
  have hvF' (z) (hz : z ∈ U) := (σ.floerOperator_eq_zero_iff J _ _ ((hv.contMDiffAt
    (hU.mem_nhds hz)).mdifferentiableAt two_ne_zero)).2 (hvF z hz)
  rw [hK's, hK't] at hvF'
  obtain ⟨ξ, hξ, x, hxδ, hx⟩ := hh v (hv.of_le one_le_two) hvF' hvD
  have hξ₀ (z) (hz : z ∈ U) : ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z :=
    ⟨ball_subset_ball hr'.le (hξ z hz).1, (hξ z hz).2⟩
  have hξd := hΦ.contDiffOn_of_apply_eq hU one_le_two (by simp) hv hξ₀
  -- The derivative of the zeroth-order term is bounded along `ξ`.
  have hpert := isUniformlyC1On_perturbation hσ hρw hΦ.contMDiffOn hΦ.isInvertible he.contMDiff
    hCU hr' h
  obtain ⟨L, hL⟩ := (((hΦ.isUniformlyC1On_zerothOrder.mono (ball_subset_ball hr'.le)).add
    hpert).congr isOpen_ball fun z hz y _ ↦ inv_sqrt_smul_fiberChartZerothOrder_add he.contMDiff _
        (((hK z hz _ 1).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
          (by simp))).exists_norm_fderiv_le
  refine hΦ.surjective_jetOperator_of_forall_exists hΨ hρ hσ
    (fun z hz y w ↦ (contMDiffAt_add_perturbationOfComponents_comp he.contMDiff _
      (hK z hz y w)).of_le (by simp)) (fun α ↦ (hJ α).of_le (by simp)) hv hvF hξ₀ htor' hp hpt
    ((Lp.memLp _).ae_eq hx) (C := L) (fun z hz ↦ ?_) (fun φ ↦ ?_) hcl
  · rw [hK's, hK't]
    exact hL z hz _ (hξ z hz).1
  · rw [hK's, hK't]
    exact hhS hhN ξ x hξd.continuousOn hxδ hx (fun z hz ↦ orthonormalJet_add_eq_zero hρw hΦ
      (hξd.of_le one_le_two) hξ₀ hz (hvF' z hz)) φ

end Chart

end TauCeti.SmoothTwoForm
