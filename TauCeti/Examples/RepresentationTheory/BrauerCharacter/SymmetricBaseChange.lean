/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RepresentationTheory.BrauerCharacter.Permutation
public import TauCeti.RepresentationTheory.Symmetric.Modular.Three.CharTwo
public import TauCeti.RepresentationTheory.Symmetric.Standard
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Examples: the Brauer table of `S₃` over a field without a cube root of unity

Over a field `k` of characteristic `2`, for instance `𝔽₂`, the simple modules of
`S₃ = Equiv.Perm (Fin 3)` are the trivial line and the two-dimensional standard representation
(`Representation.IsIrreducible.nonempty_equiv_trivial_or_standard_perm_fin_three`). `𝔽₂` contains
no primitive cube root of unity, so their Brauer characters are read on the scalar extension to a
field `K` that has one, for instance `𝔽₄`: for every `τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L`
into a domain `L`, on the classes of `1` and of the `3`-cycle `r = (0 1 2)`, the trivial line has
Brauer values `(1, 1)` and the standard representation `(2, -1)`
(`brauerCharacter_baseChange_standardRepresentation_one`,
`brauerCharacter_baseChange_standardRepresentation_r`), the number of fixed points of `r` on
`Fin 3` less one, through `Representation.brauerCharacter_baseChange_augmentationSubrepresentation`.
The table `[[1, 1], [2, -1]]` has determinant `-3` (`det_brauerTable`), nonzero when `3 ≠ 0` in
`L`, so these two Brauer characters are independent on the two `2`-regular classes although
neither the algebraically closed form of the basis theorem nor the root-of-unity criterion applies
to `𝔽₂`.
-/

public section

namespace TauCeti.Examples.BrauerCharacterSymmetricBaseChange

open _root_.Representation

/-- The `3`-cycle `r = (0 1 2)` of `S₃`. -/
abbrev r : Equiv.Perm (Fin 3) := c[0, 1, 2]

theorem orderOf_r : orderOf r = 3 :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime (by decide) (by decide)

/-- `𝔽₂` contains no primitive cube root of unity: `X² + X + 1` has no root in `𝔽₂`. -/
theorem zmod_two_sq_add_self_add_one_ne_zero (x : ZMod 2) : x ^ 2 + x + 1 ≠ 0 := by
  revert x
  decide

-- Over every field of characteristic `2`, for instance `𝔽₂`, the simple modules of `S₃` are the
-- trivial line and the standard representation.
example {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    {σ : Representation k (Equiv.Perm (Fin 3)) V} (hσ : σ.IsIrreducible) :
    Nonempty (σ.Equiv (trivial k (Equiv.Perm (Fin 3)) k)) ∨
      Nonempty (σ.Equiv (TauCeti.standardRepresentation k (Fin 3))) :=
  hσ.nonempty_equiv_trivial_or_standard_perm_fin_three

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [HasEnoughRootsOfUnity K 3]
  [CommRing L] [IsDomain L] (τ : rootsOfUnity 3 K ≃* rootsOfUnity 3 L)

omit [HasEnoughRootsOfUnity K 3] [IsDomain L] in
/-- The scalar extension of the trivial line has Brauer character `1` at every `2`-regular
element. -/
theorem brauerCharacter_baseChange_trivial {g : Equiv.Perm (Fin 3)}
    (hg : Nat.Coprime 2 (orderOf g)) :
    ((trivial k (Equiv.Perm (Fin 3)) k).baseChange K).brauerCharacter 2 τ g = 1 := by
  rw [brauerCharacter_of_apply_eq_one 2 τ _ hg (by ext; simp [baseChange_apply]),
    Module.finrank_baseChange, Module.finrank_self, Nat.cast_one]

/-- The scalar extension of the standard representation of `S₃` has Brauer character `2` at
`1`. -/
theorem brauerCharacter_baseChange_standardRepresentation_one :
    ((TauCeti.standardRepresentation k (Fin 3)).baseChange K).brauerCharacter 2 τ 1 = 2 := by
  rw [← TauCeti.toRepresentation_augmentationSubrepresentation,
    brauerCharacter_baseChange_augmentationSubrepresentation,
    brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one 2 τ (by simp) (by simp)]
  norm_num [MulAction.fixedBy_one_eq_univ, Nat.card_eq_fintype_card]

/-- The scalar extension of the standard representation of `S₃` has Brauer character `-1` at the
`3`-cycle `r`, which fixes no element of `Fin 3`. -/
theorem brauerCharacter_baseChange_standardRepresentation_r :
    ((TauCeti.standardRepresentation k (Fin 3)).baseChange K).brauerCharacter 2 τ r = -1 := by
  rw [← TauCeti.toRepresentation_augmentationSubrepresentation,
    brauerCharacter_baseChange_augmentationSubrepresentation,
    brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one 2 τ
      (by rw [orderOf_r]; decide) (by rw [orderOf_r])]
  have : MulAction.fixedBy (Fin 3) r = ∅ := by
    ext x
    simp only [MulAction.mem_fixedBy, Equiv.Perm.smul_def, Set.mem_empty_iff_false, iff_false]
    revert x
    decide
  simp [this]

/-- The Brauer table of `S₃` at `p = 2` read on the scalar extensions to `K` of the trivial line
and the standard representation over `k`: columns the classes of `1` and of `r`. -/
noncomputable def brauerTable : Matrix (Fin 2) (Fin 2) L :=
  !![((trivial k (Equiv.Perm (Fin 3)) k).baseChange K).brauerCharacter 2 τ 1,
      ((trivial k (Equiv.Perm (Fin 3)) k).baseChange K).brauerCharacter 2 τ r;
    ((TauCeti.standardRepresentation k (Fin 3)).baseChange K).brauerCharacter 2 τ 1,
      ((TauCeti.standardRepresentation k (Fin 3)).baseChange K).brauerCharacter 2 τ r]

theorem brauerTable_eq : brauerTable (k := k) τ = !![1, 1; 2, -1] := by
  rw [brauerTable, brauerCharacter_baseChange_trivial τ (by simp),
    brauerCharacter_baseChange_trivial τ (by rw [orderOf_r]; decide),
    brauerCharacter_baseChange_standardRepresentation_one,
    brauerCharacter_baseChange_standardRepresentation_r]

/-- The Brauer table of `S₃` at `p = 2` over `k`, read on `K`, has determinant `-3`. -/
theorem det_brauerTable : (brauerTable (k := k) τ).det = -3 := by
  rw [brauerTable_eq, Matrix.det_fin_two_of]
  ring

end TauCeti.Examples.BrauerCharacterSymmetricBaseChange
