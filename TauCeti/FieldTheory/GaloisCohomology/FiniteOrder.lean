/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients

import TauCeti.FieldTheory.RealClosure.ArtinSchreier

/-!
# Galois automorphisms of finite order invert the roots of unity

Let `g ≠ 1` be an element of finite order of the absolute Galois group of a field `F`. By the
Artin–Schreier theorem `g` is a complex conjugation: it has order two and a real closed fixed field
in the algebraic closure. So `g` inverts the roots of unity, that is, it acts by `-1` on the
coefficient modules `μₙ`. This applies to every `g ≠ 1` if the absolute Galois group is finite, for
instance for `F = ℝ`.

## Main results

* `TauCeti.smul_kummerCoeff_eq_neg_of_isOfFinOrder`: a nontrivial element of finite order of the
  absolute Galois group acts by `-1` on `μₙ`.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] {n : ℕ}

/-- An element `g` of the absolute Galois group negates `y` in `μₙ`, written additively, if and only
if it inverts the root of unity `y`. -/
theorem smul_kummerCoeff_eq_neg_iff (g : AbsoluteGaloisGroup F) (y : KummerCoeff F n) :
    g • y = -y ↔
      g (((y.toMul : rootsOfUnity n (SeparableClosure F)) : (SeparableClosure F)ˣ) :
        SeparableClosure F) =
      (((y.toMul : rootsOfUnity n (SeparableClosure F)) : (SeparableClosure F)ˣ) :
        SeparableClosure F)⁻¹ := by
  rw [← Additive.toMul.injective.eq_iff, Subtype.ext_iff, Units.ext_iff]
  simp [AlgEquiv.smul_units_def]

/-- **A nontrivial element of finite order of the absolute Galois group inverts the roots of
unity**: it acts by `-1` on `μₙ`. -/
theorem smul_kummerCoeff_eq_neg_of_isOfFinOrder [NeZero n] {g : AbsoluteGaloisGroup F}
    (hg : IsOfFinOrder g) (h1 : g ≠ 1) (y : KummerCoeff F n) : g • y = -y := by
  -- `Field.absoluteGaloisGroup F` is by definition the group of `F`-automorphisms of
  -- `AlgebraicClosure F`, with the same multiplication.
  let σ : Gal(AlgebraicClosure F/F) := (absoluteGaloisGroupRestrictEquiv F).symm g
  have hσ : IsOfFinOrder σ :=
    (absoluteGaloisGroupRestrictEquiv F).symm.toMulEquiv.toMonoidHom.isOfFinOrder hg
  have hσ1 : σ ≠ 1 := fun h => h1 <|
    (absoluteGaloisGroupRestrictEquiv F).symm.injective (h.trans (map_one _).symm)
  let u : (SeparableClosure F)ˣ := (y.toMul : rootsOfUnity n (SeparableClosure F))
  have hz : ((u : SeparableClosure F) : AlgebraicClosure F) ^ n = 1 := by
    have hu : (u : SeparableClosure F) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n u).mp y.toMul.property, Units.val_one]
    exact_mod_cast hu
  have hinv := RealClosure.apply_eq_inv_of_pow_eq_one hσ hσ1 (NeZero.ne n) hz
  rw [absoluteGaloisGroupRestrictEquiv_symm_apply_coe] at hinv
  exact (smul_kummerCoeff_eq_neg_iff _ _).mpr (Subtype.ext hinv)

end TauCeti
