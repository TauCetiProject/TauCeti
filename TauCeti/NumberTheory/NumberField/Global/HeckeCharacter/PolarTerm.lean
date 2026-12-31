/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Haar
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial

/-!
# The integral of a Hecke character over the classes of norm less than one

Let `K` be a number field, `ν` a Haar measure on the idele class group and `χ` a Hecke character
with `|χ (c)| = ‖c‖ ^ σ`. For `σ > 0` the integral `∫_{‖c‖ < 1} χ (c) dν(c)` converges
absolutely (`integrableOn_setOf_ideleClassNorm_lt_one`). It vanishes if `χ` is nontrivial on the
norm-one classes. Otherwise `χ = ‖·‖ ^ w` for a unique complex number `w`, and the integral is
`κ / w`, where `κ` is the volume `ν.ideleClassNormOneVolume` of the norm-one classes. Both cases are
contained in `setIntegral_setOf_ideleClassNorm_lt_one`.

The value `κ / w` or `0` makes sense for every `χ`, and is called the polar term of `χ`
(`HeckeCharacter.polarTerm`). It continues the integral meromorphically along each family
`s ↦ χ ‖·‖ ^ s`, and is odd under `χ ↦ χ⁻¹` (`polarTerm_inv`). The polar terms account for the poles
of the global zeta integrals of Tate's thesis and of Eisenstein series.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.polarTerm`: the polar term of a Hecke character.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.polarTerm_normPow`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.polarTerm_eq_zero`: the two cases.
* `TauCeti.GlobalNumberFields.HeckeCharacter.setIntegral_setOf_ideleClassNorm_lt_one`: for positive
  shift the polar term is the integral over `‖c‖ < 1`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.4.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

open IdeleClassGroup

variable {K : Type*} [Field K] [NumberField K] [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

open scoped Classical in
/-- **The polar term of a Hecke character** `χ` for a measure `ν` on the idele class group: it is
`κ / w` if `χ = ‖·‖ ^ w`, where `κ = ν.ideleClassNormOneVolume`, and `0` if `χ` is not a power of
the norm. For `χ = 1`, where the continued integral has its pole, the value is `0`. -/
def polarTerm (ν : Measure (IdeleClassGroup (𝓞 K) K)) (χ : HeckeCharacter K) : ℂ :=
  if h : ∃ w : ℂ, χ = normPow K w then ν.ideleClassNormOneVolume / h.choose else 0

variable (ν : Measure (IdeleClassGroup (𝓞 K) K))

/-- The polar term of `‖·‖ ^ w` is `κ / w`. -/
@[simp]
theorem polarTerm_normPow (w : ℂ) :
    polarTerm ν (normPow K w) = ν.ideleClassNormOneVolume / w := by
  have h : ∃ w' : ℂ, normPow K w = normPow K w' := ⟨w, rfl⟩
  rw [polarTerm, dite_eq_left h, ← normPow_injective h.choose_spec]

/-- The polar term of the trivial character is `0`, by convention: the continued integral has its
pole there. -/
@[simp]
theorem polarTerm_one : polarTerm ν (1 : HeckeCharacter K) = 0 := by
  rw [← normPow_zero, polarTerm_normPow, div_zero]

/-- The polar term of a Hecke character which is nontrivial on the norm-one classes is `0`. -/
theorem polarTerm_eq_zero {χ : HeckeCharacter K} (hχ : ∃ x : normOne K, χ x ≠ 1) :
    polarTerm ν χ = 0 := by
  refine dite_eq_right fun h ↦ ?_
  obtain ⟨x, hx⟩ := hχ
  exact hx ((forall_apply_normOne_eq_one_iff χ).2 h x)

/-- For `χ` nontrivial on the norm-one classes, the polar terms of all twists `χ ‖·‖ ^ s` vanish. -/
theorem polarTerm_mul_normPow_eq_zero {χ : HeckeCharacter K} (hχ : ∃ x : normOne K, χ x ≠ 1)
    (s : ℂ) : polarTerm ν (χ * normPow K s) = 0 :=
  polarTerm_eq_zero ν <| hχ.imp fun x hx ↦ by simpa using hx

/-- The polar term of `χ ‖·‖ ^ s` is a meromorphic function of `s`. -/
theorem meromorphic_polarTerm_mul_normPow (χ : HeckeCharacter K) :
    Meromorphic fun s ↦ polarTerm ν (χ * normPow K s) := by
  by_cases h : ∃ x : normOne K, χ x ≠ 1
  · simp only [polarTerm_mul_normPow_eq_zero ν h]
    fun_prop
  · push Not at h
    obtain ⟨w, rfl⟩ := (forall_apply_normOne_eq_one_iff χ).1 h
    simp only [← normPow_add, polarTerm_normPow]
    fun_prop

/-- The polar term of `χ ‖·‖ ^ s` is holomorphic in `s` where this character is nontrivial. -/
theorem differentiableAt_polarTerm_mul_normPow {χ : HeckeCharacter K} {s : ℂ}
    (hs : χ * normPow K s ≠ 1) :
    DifferentiableAt ℂ (fun s ↦ polarTerm ν (χ * normPow K s)) s := by
  by_cases h : ∃ x : normOne K, χ x ≠ 1
  · simp only [polarTerm_mul_normPow_eq_zero ν h]
    fun_prop
  · push Not at h
    obtain ⟨w, rfl⟩ := (forall_apply_normOne_eq_one_iff χ).1 h
    simp only [← normPow_add, polarTerm_normPow] at hs ⊢
    have hws : w + s ≠ 0 := fun h0 ↦ hs (by rw [h0, normPow_zero])
    fun_prop (disch := exact hws)

/-- The polar term is odd: that of `χ⁻¹` is the negative of that of `χ`. -/
@[simp]
theorem polarTerm_inv (χ : HeckeCharacter K) : polarTerm ν χ⁻¹ = -polarTerm ν χ := by
  by_cases h : ∃ x : normOne K, χ x ≠ 1
  · rw [polarTerm_eq_zero ν h, polarTerm_eq_zero ν, neg_zero]
    simpa using h
  · push Not at h
    obtain ⟨w, rfl⟩ := (forall_apply_normOne_eq_one_iff χ).1 h
    rw [← normPow_neg, polarTerm_normPow, polarTerm_normPow, div_neg]

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)] [ν.IsHaarMeasure]

/-- A Hecke character of positive shift is integrable over the classes of norm less than one. -/
theorem integrableOn_setOf_ideleClassNorm_lt_one {χ : HeckeCharacter K} (hχ : 0 < χ.shift) :
    IntegrableOn (fun c ↦ (χ c : ℂ)) {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1} ν := by
  refine Integrable.mono' (ν.integrable_min_ideleClassNorm_rpow neg_one_lt_zero hχ).integrableOn
    (Units.continuous_val.comp χ.continuous).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_setOf_ideleClassNorm_lt_one).2 (.of_forall fun c hc ↦ ?_))
  have h0 := coe_ideleClassNorm_pos c
  rw [norm_apply_eq_rpow_shift]
  exact le_min (Real.rpow_le_rpow_of_exponent_ge h0 (le_of_lt hc) (by linarith)) le_rfl

/-- The integral of `‖·‖ ^ w` over the classes of norm less than one is `κ / w` for `0 < Re w`. -/
private theorem setIntegral_normPow_setOf_ideleClassNorm_lt_one {w : ℂ} (hw : 0 < w.re) :
    ∫ c in {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1}, (normPow K w c : ℂ) ∂ν =
      ν.ideleClassNormOneVolume / w := by
  -- in the variable `x = log ‖c‖` it is the integral of `e ^ (w x)` over `x < 0`
  have hpre : {c : IdeleClassGroup (𝓞 K) K | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1} =
      (fun c ↦ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)) ⁻¹' Set.Iio 0 := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio,
      Real.log_neg_iff (coe_ideleClassNorm_pos c)]
  have hexp (c : IdeleClassGroup (𝓞 K) K) : (normPow K w c : ℂ) =
      Complex.exp (w * (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)) := by
    rw [normPow_apply, mul_comm, ← ofReal_exp_cpow, Real.exp_log (coe_ideleClassNorm_pos c)]
  calc ∫ c in {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1}, (normPow K w c : ℂ) ∂ν
    _ = ∫ x in Set.Iio 0, Complex.exp (w * x)
          ∂ν.map fun c ↦ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) := by
      simp only [hexp, hpre]
      refine (setIntegral_map (f := fun x : ℝ ↦ Complex.exp (w * x)) measurableSet_Iio ?_
        continuous_log_ideleClassNorm.measurable.aemeasurable).symm
      fun_prop
    _ = ν.ideleClassNormOneVolume • ∫ x : ℝ in Set.Iio 0, Complex.exp (w * x) := by
      rw [ν.map_log_ideleClassNorm, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal ν.ideleClassNormOneVolume_pos.le]
    _ = ν.ideleClassNormOneVolume / w := by
      rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hw, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, Complex.real_smul, mul_one_div]

/-- **The integral of a Hecke character of positive shift over the classes of norm less than one**
is its polar term: `κ / w` for `χ = ‖·‖ ^ w`, and `0` if `χ` is nontrivial on the norm-one
classes. -/
theorem setIntegral_setOf_ideleClassNorm_lt_one {χ : HeckeCharacter K} (hχ : 0 < χ.shift) :
    ∫ c in {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1}, (χ c : ℂ) ∂ν = polarTerm ν χ := by
  by_cases h : ∃ x : normOne K, χ x ≠ 1
  · obtain ⟨x, hx⟩ := h
    rw [polarTerm_eq_zero ν ⟨x, hx⟩, ← integral_indicator measurableSet_setOf_ideleClassNorm_lt_one]
    refine integral_eq_zero_of_mul_left_eq_smul (g := (x : IdeleClassGroup (𝓞 K) K))
      (c := (χ x : ℂ)) (fun h ↦ hx (Units.ext h)) fun c ↦ ?_
    simp [Set.indicator_apply, mem_normOne_iff.1 x.property]
  · push Not at h
    obtain ⟨w, rfl⟩ := (forall_apply_normOne_eq_one_iff χ).1 h
    rw [shift_normPow] at hχ
    rw [setIntegral_normPow_setOf_ideleClassNorm_lt_one ν hχ, polarTerm_normPow]

end TauCeti.GlobalNumberFields.HeckeCharacter
