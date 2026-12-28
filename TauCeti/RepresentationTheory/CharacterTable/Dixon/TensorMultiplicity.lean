/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ExactChecker
import TauCeti.RepresentationTheory.CharacterTable.Independence
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Tensor product multiplicities from an exact character table

Let `G` be a finite group. The dimension of `X ⊗ Y ⟶ Z` for finite-dimensional representations
`X`, `Y`, `Z` of `G` is the average of `χ_X(g) χ_Y(g) χ_Z(g⁻¹)`. If the characters are rows `i`,
`j`, `l` of a table with exact entries, numbered by class data `d : TauCeti.ClassData G`, this
average is a finite sum over the numbered classes in the ring of entries, which can be decided
there. For a table certified by `TauCeti.ClassData.IsExactCharacterTableSpec` the rows are the
characters of the simple objects of `FDRep ℂ G`, each of them occurring once, so these sums are all
the fusion coefficients of `FDRep ℂ G`.

## Main results

* `FDRep.card_inv_mul_sum_char_mul_char_mul_char_inv`: the dimension of `X ⊗ Y ⟶ Z` from the
  three characters.
* `TauCeti.ClassData.card_mul_finrank_tensor_hom`: the same dimension as a sum over the numbered
  classes, for characters that are images of exact rows.
* `TauCeti.ClassData.finrank_tensor_hom_of_sum_eq`: the dimension is `n` as soon as the exact sum
  is `|G| n`.
* `TauCeti.ClassData.IsExactCharacterTableSpec.exists_simple_fdRep`,
  `TauCeti.ClassData.IsExactCharacterTableSpec.existsUnique_character_eq`: every row of a certified
  table is the character of a simple object, and every simple object has exactly one row.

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

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]

/-- **Tensor product multiplicities from characters**: the average of `χ_X(g) χ_Y(g) χ_Z(g⁻¹)`
over the group is the dimension of `X ⊗ Y ⟶ Z`. -/
theorem card_inv_mul_sum_char_mul_char_mul_char_inv (X Y Z : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, X.character g * Y.character g * Z.character g⁻¹ =
      Module.finrank k (X ⊗ Y ⟶ Z) := by
  rw [← scalar_product_char_eq_finrank_equivariant, ← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

end FDRep

namespace TauCeti.ClassData

universe u v

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] (d : ClassData G)
variable {R : Type v} [CommRing R] {conj : R → R}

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
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := d.index)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 3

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

namespace IsExactCharacterTableSpec

variable {d} {omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) R}
variable {degree : Fin d.numClasses → ℕ}
variable (h : d.IsExactCharacterTableSpec conj omega table degree)
include h

/-- **Every row of a certified exact table is the character of a simple object** of `FDRep ℂ G`. -/
theorem exists_simple_fdRep (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    (i : Fin d.numClasses) :
    ∃ X : FDRep ℂ G, Simple X ∧ ∀ g, X.character g = f (table i (d.index g)) := by
  have hi : (fun g ↦ f (table i (d.index g))) ∈ irreducibleCharacters ℂ G := by
    rw [h.irreducibleCharacters_eq_range f hf]
    exact ⟨i, rfl⟩
  obtain ⟨n, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp hi
  have : Representation.IsIrreducible (FDRep.of ρ).ρ := by rwa [FDRep.of_ρ']
  refine ⟨FDRep.of ρ, FDRep.simple_of_isIrreducible _, fun g ↦ ?_⟩
  rw [FDRep.character_of, hχ]

/-- **Every simple object of `FDRep ℂ G` has exactly one row** in a certified exact table. -/
theorem existsUnique_character_eq (f : R →+* ℂ) (hf : ∀ x, f (conj x) = star (f x))
    (X : FDRep ℂ G) [Simple X] :
    ∃! i, ∀ g, X.character g = f (table i (d.index g)) := by
  obtain ⟨i, hi⟩ : X.character ∈ Set.range fun i g ↦ f (table i (d.index g)) := by
    rw [← h.irreducibleCharacters_eq_range f hf]
    exact X.character_mem_irreducibleCharacters
  refine ⟨i, fun g ↦ (congrFun hi g).symm, fun j hj ↦ ?_⟩
  obtain ⟨τ, hτ, -⟩ := h.exists_equiv_characterTable f hf
  refine τ.injective (irreducibleCharacter_injective ℂ (funext fun g ↦ ?_))
  rw [← characterTable_apply, ← characterTable_apply, hτ, hτ, ← hj, ← hi]

end IsExactCharacterTableSpec

end TauCeti.ClassData
