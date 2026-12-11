/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Change of variables for the Cayley measure along a parametrised piece

Let `A` be an invertible Hermitian complex matrix, `U(A) = Matrix.unitaryGroupOf A`, `μ` an additive
Haar measure on the skew-Hermitian matrices and `μ^c` the Cayley measure on `U(A)`
(`Matrix.unitaryGroupOf.cayleyMeasure`). Let `Φ` be a map from the skew-Hermitian matrices to
`U(A)` that is injective and differentiable on a measurable set `P`, and let
`L p : v ↦ Φ(p)ᴴ A dΦ_p(v)` be its logarithmic derivative, an endomorphism of the skew-Hermitian
matrices. Then `∫_P |det L p| f(Φ p) dμ(p) ≤ ∫ f dμ^c` for every measurable `f ≥ 0`.

## Proof

For every matrix `x`, the matrix `1 + e^{it} x` is invertible except when `-e^{-it}` is an
eigenvalue of `x`, so for almost every real `t`. By Fubini for null sets there is a `t` with
`1 + e^{it} Φ(p)` invertible for almost every `p ∈ P`; on a measurable set `O` of such `p`, the
chart coordinates `Ψ(p) = φ⁻¹(e^{it} Φ(p))` of the rotated map are defined, differentiable and
injective. Since the scalar `e^{it}` lies in `U(A)`, the logarithmic derivative of `Φ` is that of
the Cayley chart `φ` at `Ψ(p)` composed with `dΨ_p`, so its determinant is the Cayley density at
`Ψ(p)` times `det dΨ_p`. The change of variables formula along `Ψ` and the left invariance of `μ^c`
under `e^{-it}` conclude.

Derivatives are taken for the Frobenius norm on matrices.

## Main results

* `Matrix.unitaryGroupOf.ae_isUnit_one_add_circleMap_smul`,
  `Matrix.unitaryGroupOf.ae_ae_isUnit_one_add_circleMap_smul`: `1 + e^{it} x` is invertible for
  almost every `t`, also uniformly for almost every value `x` of a map.
* `Matrix.unitaryGroupOf.ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity`: the Jacobian of a
  map to `U(A)` in rotated Cayley chart coordinates.
* `Matrix.unitaryGroupOf.lintegral_abs_det_mul_le_lintegral_cayleyMeasure`: the change of
  variables inequality along a parametrised piece of `U(A)`.

## Provenance

Adapted from `New.Haar.lintegral_chart_rotate_le`, `New.ae_isUnit_circleScalar_mul_add_one`,
`New.differentiableAt_cayleyChartInv_mul` and the Jacobian part of `New.cayleyChart_jacobian`
(file `src/Lib/DiscreteSeries/Haar/CayleyChart.lean`) in grh-lean
(https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated there for a Hermitian involution, a parameter space with a measure preserving linear
isomorphism to the real matrices, and a conclusion holding for almost every rotation `e^{it}`.
Here `A` is any invertible Hermitian matrix, the parameters are skew-Hermitian matrices with any
additive Haar measure, and the rotation is absorbed by the left invariance of `μ^c`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace unitaryGroupOf

/-- For every complex matrix `x`, the matrix `1 + e^{it} x` is invertible for almost every real
`t`: otherwise `e^{-it}` lies in the finite spectrum of `-x`. -/
theorem ae_isUnit_one_add_circleMap_smul (x : Matrix n n ℂ) :
    ∀ᵐ t : ℝ, IsUnit (1 + circleMap 0 1 t • x) := by
  have hc : (circleMap 0 1 ⁻¹' (spectrum ℂ (-x))⁻¹).Countable :=
    (-x).finite_spectrum.inv.countable.preimage_circleMap 0 one_ne_zero
  filter_upwards [hc.ae_notMem volume] with t ht
  have hz : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero
  have h : IsUnit (algebraMap ℂ (Matrix n n ℂ) (circleMap 0 1 t)⁻¹ - -x) := of_not_not ht
  convert ((isUnit_iff_ne_zero.2 hz).map (algebraMap ℂ (Matrix n n ℂ))).mul h using 1
  rw [mul_sub, ← map_mul, mul_inv_cancel₀ hz, map_one, mul_neg, sub_neg_eq_add,
    Algebra.smul_def]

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

variable {A : Matrix n n ℂ}

open scoped Matrix.Norms.Frobenius in
/-- **The Jacobian in rotated chart coordinates.** Let `A` be an invertible Hermitian matrix, `Φ`
a map from the skew-Hermitian matrices to `U(A)` with derivative `dΦ` at `p` for the Frobenius
norm, and `a ∈ U(A)` with `1 + a Φ(p)` invertible. Let `Ψ(q) = φ⁻¹(a Φ(q))` be the Cayley chart
coordinates of `a Φ`. Then the logarithmic derivative `L : v ↦ Φ(p)ᴴ A dΦ(v)` of `Φ` at `p`
satisfies `|det L| = |det dΨ_p| · |det (1 - A⁻¹ Ψ(p) / 2)|^(-2 n)`. -/
theorem ofReal_abs_det_eq_abs_det_fderiv_mul_cayleyDensity (hA : A.IsHermitian) (hA' : IsUnit A)
    {Φ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → unitaryGroupOf A}
    {p : skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    {dΦ : skewAdjoint.submodule ℝ (Matrix n n ℂ) →L[ℝ] Matrix n n ℂ}
    (hd : HasFDerivAt (fun q ↦ ((Φ q : GL n ℂ) : Matrix n n ℂ)) dΦ p) (a : unitaryGroupOf A)
    (ha : IsUnit (1 + (((a * Φ p : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)))
    {L : skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hL : ∀ v, (L v : Matrix n n ℂ) = star ((Φ p : GL n ℂ) : Matrix n n ℂ) * A * dΦ v) :
    ENNReal.ofReal |LinearMap.det L| = ENNReal.ofReal |(fderiv ℝ (fun q ↦ cayleyChartInv A
      (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) p).det| *
      cayleyDensity A
        (cayleyChartInv A (((a * Φ p : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)) := by
  set Ψ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
    fun q ↦ cayleyChartInv A (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ)
  have hsrc : IsUnit (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (Ψ p : Matrix n n ℂ))) :=
    mem_cayleyChartSource.1 (cayleyChartInv_mem_cayleyChartSource hA _ ha)
  have haΦ : HasFDerivAt (fun q ↦ (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ))
      ((((a : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ) • dΦ) p :=
    hd.const_mul _
  -- Near `p`, `φ ∘ Ψ = a Φ`; differentiating gives `dφ_{Ψ(p)} ∘ dΨ_p = a dΦ`.
  have hnhds : ∀ᶠ q in 𝓝 p, (((a * Φ q : unitaryGroupOf A) : GL n ℂ) : Matrix n n ℂ) =
      cayleyChart A (Ψ q) :=
    mem_of_superset ((continuousAt_const.add haΦ.continuousAt).preimage_mem_nhds
      (Units.isOpen.mem_nhds ha)) fun q hq ↦ (cayleyChart_cayleyChartInv hA hA' _ hq).symm
  have hD := DFunLike.congr_fun (((differentiableAt_cayleyChart hsrc).hasFDerivAt.comp p
    ((differentiableAt_cayleyChartInv ha).comp p haΦ.differentiableAt).hasFDerivAt).unique
    (haΦ.congr_of_eventuallyEq (hnhds.mono fun _ h ↦ h.symm)))
  -- Since `a ∈ U(A)`, `L` is the logarithmic derivative of the chart at `Ψ(p)` composed with
  -- `dΨ_p`.
  have hjac : L = LinearMap.codRestrict _
      (LinearMap.mulLeft ℝ (star (cayleyChart A (Ψ p)) * A) ∘ₗ
        (fderiv ℝ (cayleyChart A) (Ψ p) :
          skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] Matrix n n ℂ))
      (star_cayleyChart_mul_mul_fderiv_cayleyChart_mem hA hA' hsrc) ∘ₗ
      (fderiv ℝ Ψ p : skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] _) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (L v : Matrix n n ℂ) = star (cayleyChart A (Ψ p)) * A *
      fderiv ℝ (cayleyChart A) (Ψ p) (fderiv ℝ Ψ p v)
    have hD' : fderiv ℝ (cayleyChart A) (Ψ p) (fderiv ℝ Ψ p v) =
        ((a : GL n ℂ) : Matrix n n ℂ) * dΦ v := hD v
    rw [hL v, hD', (cayleyChart_cayleyChartInv hA hA' _ ha : cayleyChart A (Ψ p) = _),
      Subgroup.coe_mul, Units.val_mul, star_mul]
    calc _ = star ((Φ p : GL n ℂ) : Matrix n n ℂ) * (star ((a : GL n ℂ) : Matrix n n ℂ) * A *
          ((a : GL n ℂ) : Matrix n n ℂ)) * dΦ v := by rw [mem_unitaryGroupOf_iff.1 a.property]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h := inv_pos.2 (normSq_det_pow_pos_of_mem_cayleyChartSource
    (mem_cayleyChartSource.2 hsrc))
  rw [hjac, LinearMap.det_comp, det_codRestrict_mulLeft_comp_fderiv_cayleyChart hA hA' hsrc,
    abs_mul, abs_of_pos h, ENNReal.ofReal_mul h.le, mul_comm, cayleyDensity_def,
    ContinuousLinearMap.det]

variable [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]
  (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]

open scoped Matrix.Norms.Frobenius in
/-- **Change of variables along a parametrised piece of `U(A)`.** Let `A` be an invertible
Hermitian matrix, `μ` an additive Haar measure on the skew-Hermitian matrices and `μ^c` the Cayley
measure on `U(A)`. Let `Φ` be a map from the skew-Hermitian matrices to `U(A)`, injective on a
measurable set `P`, with derivative `dΦ p` at each `p ∈ P` for the Frobenius norm, and let `L p` be
its logarithmic derivative `v ↦ Φ(p)ᴴ A dΦ_p(v)`. Then `∫_P |det L p| f(Φ p) dμ ≤ ∫ f dμ^c` for
every measurable `f ≥ 0`. -/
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
    {f : unitaryGroupOf A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in P, ENNReal.ofReal |LinearMap.det (L p)| * f (Φ p) ∂μ ≤
      ∫⁻ g, f g ∂cayleyMeasure A μ := by
  -- Rotate by a generic scalar `c = e^{it}` so that `1 + c Φ(p)` is invertible for a.e. `p ∈ P`.
  have := Matrix.borelSpace_skewAdjoint_frobenius (n := n)
  have hcont : ContinuousOn (fun q ↦ ((Φ q : GL n ℂ) : Matrix n n ℂ)) P :=
    fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt
  obtain ⟨t, ht⟩ := (ae_ae_isUnit_one_add_circleMap_smul (ν := μ.restrict P)
    (hcont.aemeasurable hP)).exists
  have hz : circleMap 0 1 t ∈ unitary ℂ := by
    rw [Unitary.mem_iff_star_mul_self, Complex.star_def, Complex.conj_mul', norm_circleMap_zero]
    simp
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
        (lintegral_cayleyMeasure μ hA (hf.comp (measurable_const_mul _))).symm
    _ = ∫⁻ g, f g ∂cayleyMeasure A μ := lintegral_mul_left_eq_self f c⁻¹

end unitaryGroupOf

end Matrix
