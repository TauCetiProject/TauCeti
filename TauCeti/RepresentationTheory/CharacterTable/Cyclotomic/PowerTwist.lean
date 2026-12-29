/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.Action
import TauCeti.Data.ZMod.Units

/-!
# Power-map twists of irreducible characters

For a finite group `G` of exponent `e` and `j` coprime to `e`, the function
`χ^{(j)} : g ↦ χ(g ^ j)` is an irreducible character whenever `χ` is
(`TauCeti.apply_pow_mem_irreducibleCharacters`), over any algebraically closed field of
characteristic zero. It is the image of `χ` under the cyclotomic Galois action of the automorphism
`ζ ↦ ζ ^ j` of the `e`-th cyclotomic field, embedded in the coefficient field. Hence
`χ ↦ χ^{(j)}` is a permutation of the irreducible characters.

## Main definitions

* `TauCeti.powEquivIrreducibleCharacters`: the permutation `χ ↦ χ^{(n)}` of the irreducible
  characters, for `n` coprime to the exponent of `G`.

## Main results

* `TauCeti.apply_pow_mem_irreducibleCharacters`: `χ^{(j)}` is irreducible for `j` coprime to the
  exponent of `G`.
-/

public section

namespace TauCeti

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- **Power maps preserve irreducible characters.** For `j` coprime to the exponent of `G`,
the function `g ↦ χ(g ^ j)` is an irreducible character of `G` whenever `χ` is. -/
theorem apply_pow_mem_irreducibleCharacters {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G)
    {j : ℕ} (hj : j.Coprime (Monoid.exponent G)) :
    (fun g => χ (g ^ j)) ∈ irreducibleCharacters k G := by
  obtain ⟨K, -, _, -⟩ :=
    HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ (M := k)
      (Monoid.exponent G)
  have hζ := IsCyclotomicExtension.zeta_spec (Monoid.exponent G) ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (Monoid.exponent G))
  let σ := (IsCyclotomicExtension.autEquivPow K hirr).symm (ZMod.unitOfCoprime j hj)
  have hσ : (hζ.autToPow ℚ σ : ZMod (Monoid.exponent G)).val = j % Monoid.exponent G := by
    rw [← IsCyclotomicExtension.autEquivPow_apply _ hirr, MulEquiv.apply_symm_apply,
      ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  convert (hζ.cyclotomicIrreducibleCharacterAction (L := k) dvd_rfl σ ⟨χ, hχ⟩).property using 1
  funext g
  rw [IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction_apply, hσ,
    ← Monoid.pow_eq_mod_exponent]

/-- **Power maps permute the irreducible characters**: for `n` prime to the exponent of the finite
group `G`, the permutation `χ ↦ (g ↦ χ(g ^ n))`. It is the counterpart on characters of the
permutation `ConjClasses.powEquiv` of the conjugacy classes. -/
noncomputable def powEquivIrreducibleCharacters {n : ℕ} (hn : n.Coprime (Monoid.exponent G)) :
    irreducibleCharacters k G ≃ irreducibleCharacters k G :=
  have hm := ZMod.mul_val_inv_modEq_one hn
  { toFun χ := ⟨_, apply_pow_mem_irreducibleCharacters χ.property hn⟩
    invFun χ := ⟨_, apply_pow_mem_irreducibleCharacters χ.property
      (Nat.coprime_of_mul_modEq_one n (by rwa [mul_comm] at hm))⟩
    left_inv χ := Subtype.ext <| funext fun g ↦ by
      simp only [← pow_mul]
      rw [mul_comm, pow_eq_pow_of_modEq hm (Monoid.pow_exponent_eq_one g), pow_one]
    right_inv χ := Subtype.ext <| funext fun g ↦ by
      simp only [← pow_mul]
      rw [pow_eq_pow_of_modEq hm (Monoid.pow_exponent_eq_one g), pow_one] }

/-- The value formula for `TauCeti.powEquivIrreducibleCharacters`. -/
@[simp]
theorem powEquivIrreducibleCharacters_apply {n : ℕ} (hn : n.Coprime (Monoid.exponent G))
    (χ : irreducibleCharacters k G) (g : G) :
    (powEquivIrreducibleCharacters hn χ : G → k) g = (χ : G → k) (g ^ n) :=
  (rfl)

end TauCeti
