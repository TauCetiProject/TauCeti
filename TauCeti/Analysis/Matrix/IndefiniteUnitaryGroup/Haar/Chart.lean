/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Change of variables for the Cayley measure along a parametrised piece

Let `A` be an invertible Hermitian complex matrix, `U(A) = Matrix.unitaryGroupOf A`, `μ` an additive
Haar measure on the skew-Hermitian matrices and `μ^c` the Cayley measure on `U(A)`
(`Matrix.unitaryGroupOf.cayleyMeasure`). Let `Φ` be a map from the skew-Hermitian matrices to
`U(A)` that is injective and differentiable on a measurable set `P`, and `L p : v ↦ Φ(p)ᴴ A dΦ_p(v)`
its logarithmic derivative. Then `∫_P |det L p| f(Φ p) dμ(p) ≤ ∫ f dμ^c` for every `f ≥ 0`.

## Main results

* `Matrix.ae_isUnit_one_add_circleMap_smul`, `Matrix.ae_ae_isUnit_one_add_circleMap_smul`:
  `1 + e^{it} x` is invertible for almost every `t`, also for almost every value `x` of a map.
* `Matrix.unitaryGroupOf.lintegral_abs_det_mul_le_lintegral_cayleyMeasure`: the change of
  variables inequality along a parametrised piece of `U(A)`.

## Provenance

Adapted from `New.Haar.lintegral_chart_rotate_le` and `New.ae_isUnit_circleScalar_mul_add_one`
(file `src/Lib/DiscreteSeries/Haar/CayleyChart.lean`) in grh-lean
(https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated there for a Hermitian involution and almost every rotation `e^{it}`. Here `A` is any
invertible Hermitian matrix, `μ` any additive Haar measure, and left invariance absorbs rotations.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every complex matrix `x`, the matrix `1 + e^{it} x` is invertible for almost every real
`t`. -/
theorem ae_isUnit_one_add_circleMap_smul (x : Matrix n n ℂ) :
    ∀ᵐ t : ℝ, IsUnit (1 + circleMap 0 1 t • x) := by
  filter_upwards [((finite_setOf_not_isUnit_one_add_smul (RingHom.id ℂ) x).countable
    |>.preimage_circleMap 0 one_ne_zero).ae_notMem volume] with t ht
  simpa using ht

/-- For an almost everywhere measurable map `ψ` to the complex matrices, for almost every real `t`
the matrix `1 + e^{it} ψ(a)` is invertible for almost every `a`. -/
theorem ae_ae_isUnit_one_add_circleMap_smul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] {ψ : α → Matrix n n ℂ} (hψ : AEMeasurable ψ ν) :
    ∀ᵐ t : ℝ, ∀ᵐ a ∂ν, IsUnit (1 + circleMap 0 1 t • ψ a) := by
  have hm : MeasurableSet {z : Matrix n n ℂ × ℝ | IsUnit (1 + circleMap 0 1 z.2 • z.1)} :=
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage
      (by unfold circleMap; fun_prop)).measurableSet
  filter_upwards [(Measure.ae_ae_comm (μ := ν.map ψ) (ν := volume) hm).1
      (.of_forall ae_isUnit_one_add_circleMap_smul)] with t ht
  exact ae_of_ae_map hψ ht

namespace unitaryGroupOf

variable {A : Matrix n n ℂ} [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]
  (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]

open scoped Matrix.Norms.Frobenius in
/-- **Change of variables along a parametrised piece of `U(A)`.** Let `Φ` be a map from the
skew-Hermitian matrices to `U(A)`, injective on a measurable set `P`, with derivative `dΦ p` at each
`p ∈ P` for the Frobenius norm, and `L p : v ↦ Φ(p)ᴴ A dΦ_p(v)` its logarithmic derivative. Then
`∫_P |det L p| f(Φ p) dμ ≤ ∫ f dμ^c` for every `f ≥ 0`, measurable or not. -/
theorem lintegral_abs_det_mul_le_lintegral_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A)
    {P : Set (skewAdjoint.submodule ℝ (Matrix n n ℂ))} (hP : MeasurableSet P)
    {Φ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → unitaryGroupOf A} (hinj : P.InjOn Φ)
    {dΦ : skewAdjoint.submodule ℝ (Matrix n n ℂ) →
      skewAdjoint.submodule ℝ (Matrix n n ℂ) →L[ℝ] Matrix n n ℂ}
    (hd : ∀ p ∈ P, HasFDerivAt (fun q ↦ ((Φ q : GL n ℂ) : Matrix n n ℂ)) (dΦ p) p)
    {L : skewAdjoint.submodule ℝ (Matrix n n ℂ) →
      skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hL : ∀ p ∈ P, ∀ v, (L p v : Matrix n n ℂ) =
      star ((Φ p : GL n ℂ) : Matrix n n ℂ) * A * dΦ p v)
    (f : unitaryGroupOf A → ℝ≥0∞) :
    ∫⁻ p in P, ENNReal.ofReal |LinearMap.det (L p)| * f (Φ p) ∂μ ≤
      ∫⁻ g, f g ∂cayleyMeasure A μ := by
  -- Rotate by a generic scalar `c = e^{it}` so that `1 + c Φ(p)` is invertible for a.e. `p ∈ P`.
  have := Matrix.borelSpace_skewAdjoint_frobenius (n := n)
  have hcont : ContinuousOn (fun q ↦ ((Φ q : GL n ℂ) : Matrix n n ℂ)) P :=
    fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt
  obtain ⟨t, ht⟩ := (ae_ae_isUnit_one_add_circleMap_smul (ν := μ.restrict P)
    (hcont.aemeasurable hP)).exists
  have hz : circleMap 0 1 t ∈ unitary ℂ := by
    simp [Unitary.mem_iff_star_mul_self, Complex.conj_mul', norm_circleMap_zero]
  set c : unitaryGroupOf A := scalarHom A ⟨_, hz⟩
  have hc (q) : (((c * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ) =
      circleMap 0 1 t • ((Φ q : GL n ℂ) : Matrix n n ℂ) := by
    simp [c, smul_eq_diagonal_mul]
  obtain ⟨O, hOae, hOm, hO⟩ : ∃ O ∈ ae (μ.restrict P), MeasurableSet O ∧ ∀ p ∈ O,
      p ∈ P ∧ IsUnit (1 + (((c * Φ p : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) :=
    ((ae_restrict_mem hP).and (ht.mono fun p hp ↦ by rwa [hc])).exists_measurable_mem
  -- On `O`, the chart coordinates `Ψ(p) = φ⁻¹(c Φ(p))` are defined, differentiable, injective.
  set Ψ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
    fun q ↦ cayleyChartInv A (((c * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)
  have hΨ (p) (hp : p ∈ O) : cayleyChartUnitary A (Ψ p) = c * Φ p :=
    cayleyChartUnitary_cayleyChartInv hA hA' _ (hO p hp).2
  have hΨd (p) (hp : p ∈ O) : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
    ((differentiableAt_cayleyChartInv (hO p hp).2).comp p
      ((hd p (hO p hp).1).const_mul _).differentiableAt).hasFDerivAt
  have hinjΨ : InjOn Ψ O := fun p hp q hq h ↦ hinj (hO p hp).1 (hO q hq).1 <|
    mul_left_cancel (a := c) <| by rw [← hΨ p hp, ← hΨ q hq, h]
  have := isMulLeftInvariant_cayleyMeasure μ hA hA'
  calc ∫⁻ p in P, ENNReal.ofReal |LinearMap.det (L p)| * f (Φ p) ∂μ
      ≤ ∫⁻ p in O, ENNReal.ofReal |LinearMap.det (L p)| * f (Φ p) ∂μ :=
        lintegral_mono_set' (ae_imp_of_ae_restrict hOae)
    _ = ∫⁻ p in O, ENNReal.ofReal |(fderiv ℝ Ψ p).det| *
          (cayleyDensity A (Ψ p) * f (c⁻¹ * cayleyChartUnitary A (Ψ p))) ∂μ :=
        setLIntegral_congr_fun hOm fun p hp ↦ by
          rw [ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity hA hA' (hd p (hO p hp).1) c
            (hO p hp).2 (hL p (hO p hp).1), hΨ p hp, inv_mul_cancel_left, mul_assoc]
    _ = ∫⁻ S in Ψ '' O, cayleyDensity A S * f (c⁻¹ * cayleyChartUnitary A S) ∂μ :=
        (μ.lintegral_image_eq_lintegral_abs_det_fderiv_mul_skewAdjoint hOm
          (fun p hp ↦ (hΨd p hp).hasFDerivWithinAt) hinjΨ
          fun S ↦ cayleyDensity A S * f (c⁻¹ * cayleyChartUnitary A S)).symm
    _ ≤ ∫⁻ S, cayleyDensity A S * f (c⁻¹ * cayleyChartUnitary A S) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ g, f (c⁻¹ * g) ∂cayleyMeasure A μ :=
        (lintegral_cayleyMeasure μ hA fun g ↦ f (c⁻¹ * g)).symm
    _ = ∫⁻ g, f g ∂cayleyMeasure A μ := lintegral_mul_left_eq_self f c⁻¹

end unitaryGroupOf

end Matrix
