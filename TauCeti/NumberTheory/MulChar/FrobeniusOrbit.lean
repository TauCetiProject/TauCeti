/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Group.FrobeniusOrbit

import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius orbits and regularity of finite-field multiplicative characters

Let `k` be a finite field of cardinality `q = Fintype.card k` and `L` a finite field extension of
`k` of degree `d = Module.finrank k L`. Every multiplicative character `χ : MulChar L R` satisfies
`χ ^ (q ^ d) = χ`, so the `d`-step `q`-th-power orbit `TauCeti.frobeniusOrbit q d χ` partitions
`MulChar L R` into Frobenius orbits. A character `χ` is *regular* over `k`
(`MulChar.IsFrobeniusRegular`) when `L / k` is finite and its `d` Frobenius conjugates
`χ ^ (q ^ i)` (`0 ≤ i < d`) are pairwise distinct, equivalently when
`TauCeti.frobeniusOrbit q d χ` has cardinality `d`.

## Main definitions

* `MulChar.IsFrobeniusRegular`: a character `χ : MulChar L R` of a field extension `L / k` is
  regular over a finite field `k` if `L / k` is finite and its `Module.finrank k L` Frobenius
  conjugates `χ ^ (Fintype.card k ^ i)` are pairwise distinct.

## Main results

* `MulChar.isFrobeniusRegular_def`, `MulChar.isFrobeniusRegular_iff`: defining equivalences for
  `MulChar.IsFrobeniusRegular`.
* `MulChar.pow_card_pow_finrank_eq_self`: `χ ^ (Fintype.card k ^ d) = χ` on a degree-`d` finite
  extension `L / k`.
* `MulChar.frobeniusOrbit_eq_of_mem`: Frobenius orbits of length `Module.finrank k L` partition
  `MulChar L R`.
* `MulChar.isFrobeniusRegular_iff_card_frobeniusOrbit`: `χ` is regular over `k` iff
  `(TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ).card = Module.finrank k L`.
* `MulChar.IsFrobeniusRegular.of_mem_frobeniusOrbit`: regularity is invariant along a Frobenius
  orbit.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

namespace MulChar

variable (k : Type*) [Field k] [Fintype k] {L R : Type*} [Field L] [Algebra k L]
  [CommMonoidWithZero R]

/-- A multiplicative character `χ` of a field extension `L / k` is *regular* over a finite field
`k` if `L / k` is finite and its `Module.finrank k L` Frobenius conjugates
`χ ^ (Fintype.card k ^ i)` are pairwise distinct. -/
def IsFrobeniusRegular (χ : MulChar L R) : Prop :=
  Module.Finite k L ∧
    Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Fintype.card k ^ (i : ℕ))

/-- Defining equivalence for `MulChar.IsFrobeniusRegular`. -/
theorem isFrobeniusRegular_def (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      Module.Finite k L ∧
        Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Fintype.card k ^ (i : ℕ)) :=
  Iff.rfl

variable [Finite L]

/-- Over a finite field extension `L / k`, `MulChar.IsFrobeniusRegular k χ` holds iff the
`Module.finrank k L` Frobenius conjugates `χ ^ (Fintype.card k ^ i)` are pairwise distinct. -/
theorem isFrobeniusRegular_iff (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Fintype.card k ^ (i : ℕ)) :=
  and_iff_right inferInstance

/-- On a finite field extension `L / k` of degree `d`, every multiplicative character satisfies
`χ ^ (Fintype.card k ^ d) = χ`. -/
theorem pow_card_pow_finrank_eq_self (χ : MulChar L R) :
    χ ^ Fintype.card k ^ Module.finrank k L = χ := by
  have := Fintype.ofFinite L
  have hcard : Fintype.card k ^ Module.finrank k L = Fintype.card L :=
    (Module.card_eq_pow_finrank (K := k) (V := L)).symm
  ext x
  rw [MulChar.pow_apply_coe, hcard, ← map_pow, FiniteField.pow_card]

/-- If `ψ` lies in the Frobenius orbit of `χ` over `k`, then `ψ` and `χ` have the same Frobenius
orbit. -/
theorem frobeniusOrbit_eq_of_mem {χ ψ : MulChar L R}
    (h : ψ ∈ TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ) :
    TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) ψ =
      TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ := by
  have hd : 0 < Module.finrank k L := Module.finrank_pos
  have hpow : ∀ (τ : MulChar L R) (m : ℕ), τ ^ Fintype.card k ^ m ∈
      TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) τ := fun τ m ↦ by
    induction m with
    | zero => simpa using TauCeti.mem_frobeniusOrbit_self hd τ
    | succ m ih =>
      rw [Nat.pow_add_one, pow_mul]
      exact TauCeti.pow_mem_frobeniusOrbit ih (pow_card_pow_finrank_eq_self k τ)
  obtain ⟨i, hi, rfl⟩ := TauCeti.mem_frobeniusOrbit.mp h
  ext τ
  simp only [TauCeti.mem_frobeniusOrbit]
  constructor
  · rintro ⟨j, -, rfl⟩
    rw [← pow_mul, ← pow_add]
    exact TauCeti.mem_frobeniusOrbit.mp (hpow χ (i + j))
  · rintro ⟨j, -, rfl⟩
    have hψ : (χ ^ Fintype.card k ^ i) ^ Fintype.card k ^ (Module.finrank k L - i + j) =
        χ ^ Fintype.card k ^ j := by
      rw [← pow_mul, ← pow_add, ← add_assoc, Nat.add_sub_of_le hi.le, pow_add, pow_mul,
        pow_card_pow_finrank_eq_self]
    refine TauCeti.mem_frobeniusOrbit.mp ?_
    rw [← hψ]
    exact hpow (χ ^ Fintype.card k ^ i) (Module.finrank k L - i + j)

/-- A multiplicative character of `L` is regular over `k` if and only if its Frobenius orbit has
cardinality `Module.finrank k L`. -/
theorem isFrobeniusRegular_iff_card_frobeniusOrbit (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      (TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ).card =
        Module.finrank k L := by
  classical
  have horb : TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ =
      (Finset.range (Module.finrank k L)).image (fun i : ℕ ↦ χ ^ Fintype.card k ^ i) := by
    ext ψ
    simp [TauCeti.mem_frobeniusOrbit]
  rw [isFrobeniusRegular_iff, horb]
  conv_rhs => rhs; rw [← Finset.card_range (Module.finrank k L)]
  rw [Finset.card_image_iff]
  constructor
  · intro hinj i hi j hj h
    exact congrArg Fin.val (hinj (a₁ := ⟨i, Finset.mem_range.mp hi⟩)
      (a₂ := ⟨j, Finset.mem_range.mp hj⟩) h)
  · intro hinj i j h
    exact Fin.ext (hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h)

/-- Every character in the Frobenius orbit of a regular character is regular. -/
theorem IsFrobeniusRegular.of_mem_frobeniusOrbit {χ ψ : MulChar L R}
    (hreg : IsFrobeniusRegular k χ)
    (hmem : ψ ∈ TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ) :
    IsFrobeniusRegular k ψ := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit, frobeniusOrbit_eq_of_mem k hmem,
    ← isFrobeniusRegular_iff_card_frobeniusOrbit]
  exact hreg

end MulChar
