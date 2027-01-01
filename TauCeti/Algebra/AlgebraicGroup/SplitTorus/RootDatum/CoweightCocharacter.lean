/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Dominance

/-!
# The cocharacter of a coweight

Let `P` be a root pairing over `ℤ` with weight lattice `M` and coweight lattice `N`. Its perfect
pairing identifies `N` with the cocharacters of the diagonalizable group `D(M)`: the coweight `y`
gives the cocharacter `P.coweightCocharacter y`, which pairs with a character `m` to `⟨m, y⟩`.

## Main declarations

* `RootPairing.coweightCocharacter`: the cocharacter of `D(M)` given by a coweight.
* `RootPairing.pairing_ofAdd_coweightCocharacter`: its pairings with the characters.
* `RootPairing.pairing_ofAdd_root_reflectionPerm_of_pairing_eq_zero`: the reflection in a root that
  pairs to zero with a cocharacter preserves the pairings of the roots with that cocharacter.
* `RootPairing.coweightCocharacter_bijective`: every cocharacter comes from exactly one coweight.
* `RootPairing.pairing_ofAdd_root_ne_zero_of_forall_mem_support`: a cocharacter which is positive on
  the simple roots is regular.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21 (root data of split reductive groups).
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- **The cocharacter of a coweight**: the cocharacter of the diagonalizable group `D(M)` which
sends the character `m` to its pairing with the coweight `y`, written multiplicatively. It is
`LinearMap.coweightCocharacter` for the pairing of `P`. -/
noncomputable def coweightCocharacter (y : N) : Multiplicative M →* Multiplicative ℤ :=
  P.toLinearMap.coweightCocharacter y

/-- The cocharacter of a coweight is the one given by the bilinear pairing of `P`. -/
theorem coweightCocharacter_eq_toLinearMap (y : N) :
    P.coweightCocharacter y = P.toLinearMap.coweightCocharacter y := by
  rw [coweightCocharacter]

/-- A character pairs with the cocharacter of a coweight as it pairs with the coweight. -/
@[simp]
theorem pairing_ofAdd_coweightCocharacter (m : M) (y : N) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) (P.coweightCocharacter y) =
      P.toLinearMap m y := by
  simp [coweightCocharacter]

/-- Let `ψ` be a cocharacter that pairs to zero with the root `α_i`. Then the reflection in `α_i`
does not change the pairings of the roots with `ψ`. -/
theorem pairing_ofAdd_root_reflectionPerm_of_pairing_eq_zero
    (ψ : Multiplicative M →* Multiplicative ℤ) {i : ι}
    (hi : DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0) (j : ι) :
    DiagonalizableGroup.pairing (.ofAdd (P.root (P.reflectionPerm i j))) ψ =
      DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ := by
  rw [P.root_reflectionPerm, P.reflection_apply_root, ofAdd_sub, ofAdd_zsmul,
    DiagonalizableGroup.pairing_div_left, DiagonalizableGroup.pairing_zpow_left, hi, mul_zero,
    sub_zero]

/-- **A cocharacter which is positive on the simple roots is regular**: it pairs to a nonzero
integer with every root. -/
theorem pairing_ofAdd_root_ne_zero_of_forall_mem_support {b : P.Base}
    {ψ : Multiplicative M →* Multiplicative ℤ}
    (hψ : ∀ i ∈ b.support, 0 < DiagonalizableGroup.pairing (Multiplicative.ofAdd (P.root i)) ψ)
    (i : ι) : DiagonalizableGroup.pairing (Multiplicative.ofAdd (P.root i)) ψ ≠ 0 := by
  simpa [DiagonalizableGroup.pairing_def] using P.map_root_ne_zero_of_forall_mem_support b
    (f := AddMonoidHom.toMultiplicative.symm ψ)
    (by simpa [DiagonalizableGroup.pairing_def] using hψ) i

/-- The value of the cocharacter of a coweight at a character. -/
@[simp]
theorem coweightCocharacter_apply (y : N) (m : Multiplicative M) :
    P.coweightCocharacter y m = Multiplicative.ofAdd (P.toLinearMap m.toAdd y) := by
  simp [coweightCocharacter]

/-- The coweight zero gives the trivial cocharacter. -/
@[simp]
theorem coweightCocharacter_zero : P.coweightCocharacter 0 = 1 :=
  MonoidHom.ext fun m ↦ by simp [coweightCocharacter_apply]

/-- The cocharacter of a sum of coweights is the product of their cocharacters. -/
@[simp]
theorem coweightCocharacter_add (y z : N) :
    P.coweightCocharacter (y + z) = P.coweightCocharacter y * P.coweightCocharacter z :=
  MonoidHom.ext fun m ↦ by simp [coweightCocharacter_apply]

/-- The cocharacter of the opposite coweight is the inverse cocharacter. -/
@[simp]
theorem coweightCocharacter_neg (y : N) :
    P.coweightCocharacter (-y) = (P.coweightCocharacter y)⁻¹ :=
  MonoidHom.ext fun m ↦ by simp [coweightCocharacter_apply]

/-- The cocharacter of a difference of coweights is the quotient of their cocharacters. -/
@[simp]
theorem coweightCocharacter_sub (y z : N) :
    P.coweightCocharacter (y - z) = P.coweightCocharacter y / P.coweightCocharacter z := by
  rw [sub_eq_add_neg, coweightCocharacter_add, coweightCocharacter_neg, div_eq_mul_inv]

/-- **The coweights are the cocharacters of `D(M)`**, because the root pairing is perfect. -/
theorem coweightCocharacter_bijective : Function.Bijective P.coweightCocharacter := by
  refine ⟨fun y z h ↦ P.flip.toLinearMap.toPerfPair.injective (LinearMap.ext fun m ↦ ?_),
    fun ψ ↦ ?_⟩
  · have := congrArg (DiagonalizableGroup.pairing (Multiplicative.ofAdd m)) h
    simpa using this
  · obtain ⟨y, hy⟩ := P.flip.toLinearMap.toPerfPair.surjective
      (AddMonoidHom.toMultiplicative.symm ψ).toIntLinearMap
    refine ⟨y, MonoidHom.ext fun m ↦ ?_⟩
    simpa [coweightCocharacter_apply] using
      congrArg Multiplicative.ofAdd (DFunLike.congr_fun hy m.toAdd)

end RootPairing
