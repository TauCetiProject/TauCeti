/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.FDRep.TensorMultiplicity

/-!
# Tensor product multiplicities from class data

Let `G` be a finite group with class data `d : TauCeti.ClassData G`, and let `X`, `Y`, `Z` be
finite-dimensional complex representations whose characters are images of rows `a`, `b`, `c`
indexed by the numbered classes, with entries in a commutative ring `R`. The class-size weighted sum
of `a * b * conj c` in `R` maps to `|G|` times the dimension of `X ⊗ Y ⟶ Z`. So this dimension is
`n` as soon as the weighted sum is `|G| n`, an equation in `R` that can be checked by computation if
equality in `R` is decidable.

## Main results

* `TauCeti.ClassData.card_mul_finrank_tensor_hom`: the weighted sum maps to `|G|` times the
  dimension.
* `TauCeti.ClassData.finrank_tensor_hom_of_sum_eq`: the dimension is `n` as soon as the weighted sum
  is `|G| n`.

## Implementation notes

`TauCeti.ClassData.finrank_intertwiningMap_of_character_rep` computes dimensions of spaces of
intertwiners for integer-valued characters. Here the entries lie in any commutative ring with an
operation `conj` that a ring homomorphism to `ℂ` carries to complex conjugation, as in
`TauCeti.ClassData.IsExactCharacterTableSpec`, so characters with cyclotomic values are included.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.ClassData

universe u v

variable {G : Type u} [Group G] [Fintype G] [DecidableRel (IsConj : G → G → Prop)]
variable (d : ClassData G) {R : Type v} [CommRing R] {conj : R → R}

/-- **Tensor product multiplicities from exact rows.** If the characters of `X`, `Y`, `Z` are the
images of rows `a`, `b`, `c` indexed by the numbered classes, then `|G|` times the dimension of
`X ⊗ Y ⟶ Z` is the image of the class-size weighted sum of `a * b * conj c`. -/
theorem card_mul_finrank_tensor_hom (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    {X Y Z : FDRep ℂ G} {a b c : Fin d.numClasses → R}
    (hX : ∀ g, X.character g = f (a (d.index g))) (hY : ∀ g, Y.character g = f (b (d.index g)))
    (hZ : ∀ g, Z.character g = f (c (d.index g))) :
    (Fintype.card G : ℂ) * Module.finrank ℂ (X ⊗ Y ⟶ Z) =
      f (∑ t, (d.classFinset t).card * (a t * b t * conj (c t))) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  have hinv (g : G) : Z.character g⁻¹ = f (conj (c (d.index g))) := by
    rw [hf, ← hZ, ← starRingEnd_apply, FDRep.conj_char]
  rw [← FDRep.card_inv_mul_sum_char_mul_char_mul_char_inv, ← Nat.card_eq_fintype_card,
    mul_inv_cancel_left₀ hG]
  simp only [hX, hY, hinv, ← map_mul, ← map_sum]
  congr 1
  rw [← Finset.sum_fiberwise' Finset.univ d.index fun t ↦ a t * b t * conj (c t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, classFinset]

/-- **Tensor product multiplicities by an exact computation**: if the characters of `X`, `Y`, `Z`
are the images of rows `a`, `b`, `c` indexed by the numbered classes, the dimension of
`X ⊗ Y ⟶ Z` is `n` as soon as the class-size weighted sum of `a * b * conj c` is `|G| n`. -/
theorem finrank_tensor_hom_of_sum_eq (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    {X Y Z : FDRep ℂ G} {a b c : Fin d.numClasses → R}
    (hX : ∀ g, X.character g = f (a (d.index g))) (hY : ∀ g, Y.character g = f (b (d.index g)))
    (hZ : ∀ g, Z.character g = f (c (d.index g))) {n : ℕ}
    (hn : ∑ t, (d.classFinset t).card * (a t * b t * conj (c t)) = (Fintype.card G : R) * n) :
    Module.finrank ℂ (X ⊗ Y ⟶ Z) = n := by
  have h := d.card_mul_finrank_tensor_hom f hf hX hY hZ
  rw [hn, map_mul, map_natCast, map_natCast] at h
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

end TauCeti.ClassData
