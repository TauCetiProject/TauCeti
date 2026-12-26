/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.CategoryTheory.Abelian.Injective.Ext

/-!
# Comparing cocycle classes of injective resolutions

For an injective resolution `R` of `Y`, `CochainComplex.extMk` constructs the class of a
cocycle from the extension classes of the truncated resolution, while Mathlib's
`CategoryTheory.InjectiveResolution.extMk` constructs it in the derived category.
`CategoryTheory.InjectiveResolution.cocomplex_extMk_eq_negOnePow_smul` compares these
constructions: in degree `n` they differ by the sign `(-1)^(n(n + 1)/2)`. This allows results
about classes of arbitrary resolutions to be applied to Mathlib's injective-resolution classes.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press (1994), §2.2 and §10.7.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex HomComplex

universe w v u

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {Y : C}
  (R : InjectiveResolution Y)

/-- The extension class of the `n`-th truncation `Y ⟶ R⁰ ⟶ ⋯ ⟶ Rⁿ ⟶ Zⁿ⁺¹` of an injective resolution
is Mathlib's class of the inclusion of the cocycles `Zⁿ⁺¹ ⟶ Rⁿ⁺¹`, up to the sign
`(-1)^((n + 1)(n + 2)/2)`. -/
private lemma resolutionExtClass_eq (n : ℕ) :
    R.cocomplex.resolutionExtClass (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀
      R.cocomplex_exactAt_succ n =
      R.extMk ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 1))
        (n + 2) rfl (by simp) := by
  induction n with
  | zero =>
    have h := R.extClass_comp_extMk
      (R.cocomplex.shortExact_resolution_zero (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀
        R.cocomplex_exactAt_succ) (R.ι.f 0) (𝟙 _) (Category.comp_id _) 1 rfl
      ((1 : ℤ).negOnePow • R.cocomplex.iCycles 1) (by simp) 2 rfl
    rw [extMk_ι_f_zero] at h
    rw [resolutionExtClass_zero]
    exact (Ext.comp_mk₀_id _).symm.trans h
  | succ n ih =>
    have h := R.extClass_comp_extMk (R.cocomplex.shortExact_resolution_succ
        R.cocomplex_exactAt_succ n)
      ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 1))
      ((((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow • 𝟙 _) (by simp) (n + 2) rfl
      ((((n + 2) * (n + 3) / 2 : ℕ) : ℤ).negOnePow • R.cocomplex.iCycles (n + 2)) (by
        have h₂ : ((n : ℤ) + 2 + n).negOnePow = 1 :=
          Int.negOnePow_even _ ⟨n + 1, by ring⟩
        have hs : (((n + 2) * (n + 3) / 2 : ℕ) : ℤ).negOnePow =
            (n : ℤ).negOnePow * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ).negOnePow := by
          have hn : (n + 2) * (n + 3) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) := by
            have h : (n + 2) * (n + 3) = (n + 1) * (n + 2) + (n + 2) * 2 := by ring
            rw [h, Nat.add_mul_div_right _ _ (by decide)]
          rw [hn, Nat.cast_add, Int.negOnePow_add]
          have htwo : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even _ ⟨1, rfl⟩
          simp [Int.negOnePow_add, htwo, mul_comm]
        rw [hs]
        simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          Category.id_comp, HomologicalComplex.toCycles_i, Nat.cast_add, Nat.cast_ofNat]
        rw [← mul_assoc, ← Int.negOnePow_add, h₂, one_mul]) (n + 3) rfl
    rw [resolutionExtClass_succ, ih]
    exact h

/-- Equal cocycles have equal classes; this transports the cocycle condition along the
equality, so that it can be used where rewriting the cocycle would not type-check. -/
private lemma extMk_congr {X : C} {n : ℕ} {f g : X ⟶ R.cocomplex.X n} (h : f = g) (m : ℕ)
    (hm : n + 1 = m) (hf : f ≫ R.cocomplex.d n m = 0) :
    R.extMk f m hm hf = R.extMk g m hm (h ▸ hf) := by
  subst h
  rfl

/-- The class `CochainComplex.extMk` of a cocycle of an injective resolution is Mathlib's class of
the same cocycle multiplied by the sign `(-1)^(n(n + 1)/2)`. -/
lemma cocomplex_extMk_eq_negOnePow_smul {X : C} {n : ℕ} (f : X ⟶ R.cocomplex.X n)
    (hf : f ≫ R.cocomplex.d n (n + 1) = 0) :
    R.cocomplex.extMk (R.ι.f 0) R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ f hf =
      R.extMk (((n * (n + 1) / 2 : ℕ) : ℤ).negOnePow • f) (n + 1) rfl (by simp [hf]) := by
  cases n with
  | zero =>
    rw [CochainComplex.extMk_of_deg_zero,
      R.extMk_congr (show ((0 * (0 + 1) / 2 : ℕ) : ℤ).negOnePow • f =
          R.exact₀.lift f hf ≫ R.ι.f 0 by
        rw [R.exact₀.lift_f]; simp),
      ← R.mk₀_comp_extMk (R.ι.f 0) 1 rfl R.ι_f_zero_comp_complex_d, extMk_ι_f_zero,
      Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (Category.comp_id _).symm
  | succ n =>
    rw [CochainComplex.extMk_of_deg_succ, resolutionExtClass_eq, R.mk₀_comp_extMk]
    exact R.extMk_congr (by rw [Linear.comp_units_smul, HomologicalComplex.liftCycles_i]) _ _ _

end CategoryTheory.InjectiveResolution
