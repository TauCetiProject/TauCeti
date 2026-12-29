/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.Action
import TauCeti.Algebra.Group.Exponent
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Power-map twists of irreducible characters

For a finite group `G` of exponent `e` and `j` coprime to `e`, the function
`χ^{(j)} : g ↦ χ(g ^ j)` is an irreducible character whenever `χ` is
(`TauCeti.apply_pow_mem_irreducibleCharacters`), over any algebraically closed field of
characteristic zero. It is the image of `χ` under the cyclotomic Galois action of the automorphism
`ζ ↦ ζ ^ j` of the `e`-th cyclotomic field, embedded in the coefficient field. Hence
`χ ↦ χ^{(j)}` is a permutation of the irreducible characters.

## Main definitions

* `Nat.Coprime.powEquivIrreducibleCharacters`: the permutation `χ ↦ χ^{(n)}` of the irreducible
  characters, for `n` coprime to the exponent of `G`.

## Main results

* `IsPrimitiveRoot.exists_cyclotomicIrreducibleCharacterAction_apply_eq_apply_pow`: for `j` coprime
  to the exponent of `G`, some automorphism of a normal extension of `ℚ` containing the requisite
  roots of unity acts on every irreducible character by `χ ↦ χ^{(j)}`.
* `TauCeti.apply_pow_mem_irreducibleCharacters`: `χ^{(j)}` is irreducible for `j` coprime to the
  exponent of `G`.
-/

public section

namespace TauCeti

/-- **Power maps come from the Galois group.** Let `K` be a normal extension of `ℚ` containing a
primitive `n`-th root of unity, with `n` a multiple of the exponent of the finite group `G`. For
every `j` coprime to the exponent of `G`, some automorphism of `K` sends each irreducible character
`χ` of `G` over an algebraically closed extension of `K` to `g ↦ χ(g ^ j)`. -/
theorem _root_.IsPrimitiveRoot.exists_cyclotomicIrreducibleCharacterAction_apply_eq_apply_pow
    {K L G : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Normal ℚ K]
    [Group G] [Finite G] [IsAlgClosed L] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) {j : ℕ}
    (hj : j.Coprime (Monoid.exponent G)) :
    ∃ σ : Gal(K/ℚ), ∀ (χ : irreducibleCharacters L G) (g : G),
      (hζ.cyclotomicIrreducibleCharacterAction hG σ χ : G → L) g = (χ : G → L) (g ^ j) := by
  -- Lift the exponent to a unit modulo `n`, and the unit to an automorphism.
  obtain ⟨a, ha, haj⟩ := hj.exists_coprime_modEq (NeZero.ne n)
  obtain ⟨σ, hσ⟩ := hζ.autToPow_surjective
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) (ZMod.unitOfCoprime a ha)
  refine ⟨σ, fun χ g ↦ ?_⟩
  rw [IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction_apply, hσ, ZMod.coe_unitOfCoprime,
    ZMod.val_natCast]
  exact congrArg _ (pow_eq_pow_of_modEq (((Nat.mod_modEq a n).of_dvd hG).trans haj)
    (Monoid.pow_exponent_eq_one g))

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- A coprime power map agrees with a permutation from the cyclotomic Galois action. -/
private theorem exists_powEquivIrreducibleCharacters {n : ℕ} (hn : n.Coprime (Monoid.exponent G)) :
    ∃ e : Equiv.Perm (irreducibleCharacters k G),
      ∀ (χ : irreducibleCharacters k G) (g : G), (e χ : G → k) g = (χ : G → k) (g ^ n) := by
  obtain ⟨K, ζ, _, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ (M := k)
      (Monoid.exponent G)
  have := IsCyclotomicExtension.isGalois {Monoid.exponent G} ℚ K
  obtain ⟨σ, hσ⟩ :=
    hζ.exists_cyclotomicIrreducibleCharacterAction_apply_eq_apply_pow (L := k) dvd_rfl hn
  exact ⟨hζ.cyclotomicIrreducibleCharacterAction dvd_rfl σ, hσ⟩

/-- **Power maps permute the irreducible characters**: for `n` prime to the exponent of the finite
group `G`, the permutation `χ ↦ (g ↦ χ(g ^ n))`. It is the counterpart on characters of the
permutation `ConjClasses.powEquiv` of the conjugacy classes. -/
noncomputable def _root_.Nat.Coprime.powEquivIrreducibleCharacters {n : ℕ}
    (hn : n.Coprime (Monoid.exponent G)) :
    irreducibleCharacters k G ≃ irreducibleCharacters k G :=
  (exists_powEquivIrreducibleCharacters (k := k) hn).choose

/-- The value formula for `Nat.Coprime.powEquivIrreducibleCharacters`. -/
@[simp]
theorem _root_.Nat.Coprime.powEquivIrreducibleCharacters_apply {n : ℕ}
    (hn : n.Coprime (Monoid.exponent G))
    (χ : irreducibleCharacters k G) (g : G) :
    (hn.powEquivIrreducibleCharacters χ : G → k) g = (χ : G → k) (g ^ n) :=
  (exists_powEquivIrreducibleCharacters (k := k) hn).choose_spec χ g

/-- **Power maps preserve irreducible characters.** For `j` coprime to the exponent of `G`,
the function `g ↦ χ(g ^ j)` is an irreducible character of `G` whenever `χ` is. -/
theorem apply_pow_mem_irreducibleCharacters {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G)
    {j : ℕ} (hj : j.Coprime (Monoid.exponent G)) :
    (fun g => χ (g ^ j)) ∈ irreducibleCharacters k G := by
  rw [← funext (hj.powEquivIrreducibleCharacters_apply ⟨χ, hχ⟩)]
  exact (hj.powEquivIrreducibleCharacters ⟨χ, hχ⟩).property

end TauCeti
