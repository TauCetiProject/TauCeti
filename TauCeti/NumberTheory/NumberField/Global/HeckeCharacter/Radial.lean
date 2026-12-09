/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Hecke characters on the norm fibres

The restriction of a Hecke character to the positive radial section at an infinite place
only sees the modulus exponent at that place. Its restriction to the norm-one idele class
subgroup is trivial exactly for a complex power of the idele class norm. In particular a
nonzero angular frequency gives a nontrivial character on the norm-one group, even after
raising the character to any positive power. This distinguishes the characters that cancel
in norm-fibre averages from the radial characters that do not.

The norm decomposition is the one used in Tate, *Fourier analysis in number fields and
Hecke's zeta-functions*, §4, and in `New.IsHeckeOfType.exists_analyticAt_one_eulerProd` in
`grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NNReal

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- On the positive radial section at an infinite place `w`, a Hecke character is its component
at `w` evaluated on the radial section of the completion. -/
theorem apply_ideleClassNormSection (χ : HeckeCharacter K) (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    χ (ideleClassNormSection K w t) = χ.infiniteComponent w (completionNormSection w t) := by
  rw [ideleClassNormSection_apply, ideleNormSection_apply, ← IdeleClassGroup.ofCompletion_apply,
    ← infiniteComponent_apply]

/-- A Hecke character factors through the splitting at `w` of an idele class into its norm-one
part and the radial section at its norm. -/
theorem apply_eq_apply_normOneProdEquiv_fst_mul (χ : HeckeCharacter K) (w : InfinitePlace K)
    (c : IdeleClassGroup (𝓞 K) K) :
    χ c = χ (normOneProdEquiv w c).1 * χ (ideleClassNormSection K w (ideleClassNorm c)) := by
  rw [coe_normOneProdEquiv_fst, ← map_mul, inv_mul_cancel_right]

/-- On the positive radial section at a real place, a Hecke character evaluates to the norm
raised to the real-place exponent; the sign character contributes one. -/
theorem coe_apply_ideleClassNormSection_of_isReal (χ : HeckeCharacter K)
    (w : {w : InfinitePlace K // w.IsReal}) (t : ℝ≥0ˣ) :
    (χ (ideleClassNormSection K w t) : ℂ) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ χ.infinityType.realExponent w := by
  let u := completionNormSection w.val t
  let x := Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.property) u
  have hx : (x : ℝ) = (t : ℝ≥0) := by
    simp [x, u, mult_isReal w, continuousMulEquivRealOfIsReal_apply]
  have ht : 0 < ((t : ℝ≥0) : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr t.ne_zero
  have hcomponent : χ.realComponent w x = χ.infiniteComponent w.val u := by
    rw [realComponent_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [apply_ideleClassNormSection, ← hcomponent, realComponent_eq,
    coe_realUnitsCharacter_apply_of_pos _ _ (hx ▸ ht), hx]

/-- On the positive radial section at a complex place, a Hecke character evaluates to the
norm raised to half the complex-place exponent; the angular character contributes one. -/
theorem coe_apply_ideleClassNormSection_of_isComplex (χ : HeckeCharacter K)
    (w : {w : InfinitePlace K // w.IsComplex}) (t : ℝ≥0ˣ) :
    (χ (ideleClassNormSection K w t) : ℂ) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ (χ.infinityType.complexExponent w / 2) := by
  let u := completionNormSection w.val t
  let z := Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.property) u
  -- At a complex place the normalized absolute value is the square, so `z` is `t ^ (1 / 2)`.
  have hr : 0 < ((t : ℝ≥0) : ℝ) ^ (2 : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos (by exact_mod_cast pos_iff_ne_zero.mpr t.ne_zero) _
  have hz : (z : ℂ) = (((t : ℝ≥0) : ℝ) ^ (2 : ℝ)⁻¹ : ℝ) := by
    simp [z, u, mult_isComplex w, continuousMulEquivComplexOfIsComplex_apply, NNReal.coe_rpow]
  have hcomponent : χ.complexComponent w z = χ.infiniteComponent w.val u := by
    rw [complexComponent_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [apply_ideleClassNormSection, ← hcomponent, complexComponent_eq,
    coe_complexUnitsCharacter_apply_of_coe_eq_ofReal _ _ hr hz,
    ← Complex.cpow_mul_ofReal_nonneg (by positivity), div_eq_inv_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- A Hecke character is trivial on the norm-one idele class subgroup exactly when it is a
complex power of the idele class norm. -/
theorem forall_apply_normOne_eq_one_iff (χ : HeckeCharacter K) :
    (∀ x : IdeleClassGroup.normOne K, χ x = 1) ↔ ∃ s : ℂ, χ = normPow K s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have heval (c : IdeleClassGroup (𝓞 K) K) :
        χ c = χ (ideleClassNormSection K w (ideleClassNorm c)) := by
      rw [χ.apply_eq_apply_normOneProdEquiv_fst_mul w c, h, one_mul]
    rcases w.isReal_or_isComplex with hw | hw
    · refine ⟨χ.infinityType.realExponent ⟨w, hw⟩, ContinuousMonoidHom.ext fun c ↦ Units.ext ?_⟩
      rw [heval, χ.coe_apply_ideleClassNormSection_of_isReal ⟨w, hw⟩, normPow_apply]
    · refine ⟨χ.infinityType.complexExponent ⟨w, hw⟩ / 2,
        ContinuousMonoidHom.ext fun c ↦ Units.ext ?_⟩
      rw [heval, χ.coe_apply_ideleClassNormSection_of_isComplex ⟨w, hw⟩, normPow_apply]
  · rintro ⟨s, rfl⟩ x
    apply Units.val_eq_one.mp
    rw [normPow_apply, IdeleClassGroup.mem_normOne_iff.mp x.property]
    simp

/-- A Hecke character that is trivial on a positive radial section is nontrivial precisely
when it is nontrivial on the norm-one idele class subgroup. -/
theorem exists_apply_normOne_ne_one_iff (χ : HeckeCharacter K) {w : InfinitePlace K}
    (hχ : ∀ t, χ (ideleClassNormSection K w t) = 1) :
    (∃ x : IdeleClassGroup.normOne K, χ x ≠ 1) ↔ χ ≠ 1 := by
  refine ⟨fun ⟨x, hx⟩ h ↦ hx (by simp [h]), ?_⟩
  intro h
  by_contra! h₁
  apply h
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  rw [χ.apply_eq_apply_normOneProdEquiv_fst_mul w c, h₁, hχ, one_mul,
    ContinuousMonoidHom.coe_one, Pi.one_apply]

/-- A nonzero complex angular frequency survives restriction to the norm-one idele class
subgroup for every positive power of a Hecke character. -/
theorem exists_apply_pow_normOne_ne_one_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {w : InfinitePlace K // w.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ x : IdeleClassGroup.normOne K, χ x ^ n ≠ 1 := by
  by_contra! h
  have h' : ∀ x : IdeleClassGroup.normOne K, (χ ^ n) x = 1 := by simpa using h
  obtain ⟨s, hs⟩ := (χ ^ n).forall_apply_normOne_eq_one_iff.mp h'
  have hz := congrArg (fun ψ : HeckeCharacter K ↦ ψ.infinityType.complexAngularFrequency w) hs
  simp [infinityType_normPow, hn, hw] at hz

end TauCeti.GlobalNumberFields.HeckeCharacter
