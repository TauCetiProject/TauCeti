/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Module.TransferInstance
public import TauCeti.Algebra.Lie.Abelian

/-!
# Twisting a Lie module by a character

Let `χ : L → R` be a character of a Lie algebra `L` over `R`, that is, a linear form killing every
bracket. For a Lie module `M` the formula `⁅x, m⁆' = ⁅x, m⁆ + χ x • m` defines another Lie module
on the same `R`-module. It is the tensor product of `M` with the line on which `L` acts by `χ`.

The new bracket needs a new carrier. As for `TauCeti.GlTraceTwist`, which is the case of a multiple
of the trace on `gl n`, the carrier is a one-field structure whose module structure is transported
from `M`, so that `χ` can be read off the type.

Scalars preserve every submodule, so the twist has the same Lie submodules as `M`
(`TauCeti.LieCharacterTwist.lieSubmoduleOrderIso`).

## Main definitions

* `TauCeti.LieCharacterTwist χ M`: the twist of the Lie module `M` by the character `χ`.
* `TauCeti.LieCharacterTwist.linearEquiv`: the identification of the underlying `R`-modules.
* `TauCeti.LieCharacterTwist.lieSubmoduleOrderIso`: the twist has the same Lie submodules.
* `TauCeti.LieCharacterTwist.map`, `TauCeti.LieCharacterTwist.equivOfEqZero`,
  `TauCeti.LieCharacterTwist.twistEquiv`: twisting is functorial and an action of the additive group
  of characters.
-/

public section

namespace TauCeti

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The twist of a Lie module `M` by a Lie character `χ`**: a copy of the `R`-module `M`, with the
bracket `⁅x, m⁆ + χ x • m`. The bracket is computed by `TauCeti.LieCharacterTwist.ofTwist_lie`. -/
structure LieCharacterTwist (χ : LieCharacter R L) (M : Type*) where
  /-- Read a vector of `M` as a vector of the twist. -/
  toTwist (χ) ::
  /-- Read a vector of the twist as a vector of `M`. -/
  ofTwist : M

namespace LieCharacterTwist

variable {χ : LieCharacter R L} {M : Type*}

variable (χ M) in
/-- The twist has the same underlying type. -/
protected def equiv : LieCharacterTwist χ M ≃ M where
  toFun := ofTwist
  invFun := toTwist χ
  left_inv _ := rfl
  right_inv _ := rfl

theorem ofTwist_injective : Function.Injective (ofTwist : LieCharacterTwist χ M → M) :=
  (LieCharacterTwist.equiv χ M).injective

theorem ofTwist_toTwist (m : M) : ofTwist (toTwist χ m) = m := (rfl)

@[simp]
theorem toTwist_ofTwist (m : LieCharacterTwist χ M) : toTwist χ (ofTwist m) = m := (rfl)

instance [Nontrivial M] : Nontrivial (LieCharacterTwist χ M) :=
  (LieCharacterTwist.equiv χ M).nontrivial

variable [AddCommGroup M]

instance : AddCommGroup (LieCharacterTwist χ M) :=
  (LieCharacterTwist.equiv χ M).addCommGroup

variable (χ M) in
/-- The twist has the same underlying additive group. -/
protected def addEquiv : LieCharacterTwist χ M ≃+ M where
  __ := LieCharacterTwist.equiv χ M
  map_add' _ _ := rfl

@[simp]
theorem ofTwist_add (m n : LieCharacterTwist χ M) : ofTwist (m + n) = ofTwist m + ofTwist n :=
  (rfl)

@[simp]
theorem ofTwist_zero : ofTwist (0 : LieCharacterTwist χ M) = 0 :=
  (rfl)

variable [Module R M]

instance : Module R (LieCharacterTwist χ M) :=
  (LieCharacterTwist.addEquiv χ M).module R

variable (χ M) in
/-- The twist has the same underlying `R`-module. -/
protected def linearEquiv : LieCharacterTwist χ M ≃ₗ[R] M where
  __ := LieCharacterTwist.addEquiv χ M
  map_smul' _ _ := rfl

@[simp]
theorem linearEquiv_apply (m : LieCharacterTwist χ M) :
    LieCharacterTwist.linearEquiv χ M m = ofTwist m :=
  (rfl)

@[simp]
theorem linearEquiv_symm_apply (m : M) :
    (LieCharacterTwist.linearEquiv χ M).symm m = toTwist χ m :=
  (rfl)

@[simp]
theorem ofTwist_smul (r : R) (m : LieCharacterTwist χ M) : ofTwist (r • m) = r • ofTwist m :=
  (rfl)

variable [LieRingModule L M] [LieModule R L M]

instance : LieRingModule L (LieCharacterTwist χ M) where
  bracket x m := toTwist χ (⁅x, ofTwist m⁆ + χ x • ofTwist m)
  add_lie x y m := ofTwist_injective <| by
    simp only [ofTwist_add, add_lie, map_add, add_smul]
    abel
  lie_add x m n := ofTwist_injective <| by
    simp only [ofTwist_add, lie_add, smul_add]
    abel
  leibniz_lie x y m := ofTwist_injective <| by
    simp only [ofTwist_add, lie_add, lie_smul, smul_add, lieCharacter_apply_lie, zero_smul,
      add_zero, leibniz_lie x y (ofTwist m), smul_comm (χ y) (χ x)]
    abel

/-- **The bracket of the twist** adds the scalar `χ x` to the action of `x`. -/
@[simp]
theorem ofTwist_lie (x : L) (m : LieCharacterTwist χ M) :
    ofTwist ⁅x, m⁆ = ⁅x, ofTwist m⁆ + χ x • ofTwist m :=
  (rfl)

instance : LieModule R L (LieCharacterTwist χ M) where
  smul_lie r x m := ofTwist_injective <| by simp [smul_add, smul_smul]
  lie_smul r x m := ofTwist_injective <| by simp [smul_comm (χ x) r]

variable (χ M) in
/-- **The twist has the same Lie submodules**: the two brackets with `x` differ by a scalar. -/
def lieSubmoduleOrderIso : LieSubmodule R L (LieCharacterTwist χ M) ≃o LieSubmodule R L M where
  toFun N :=
    { toSubmodule := N.toSubmodule.comap (LieCharacterTwist.linearEquiv χ M).symm.toLinearMap
      lie_mem {x m} hm := by
        have h : toTwist χ m ∈ N := hm
        have h' := sub_mem (N.lie_mem (x := x) h) (N.smul_mem (χ x) h)
        have e : ⁅x, toTwist χ m⁆ - χ x • toTwist χ m = toTwist χ ⁅x, m⁆ := by
          rw [sub_eq_iff_eq_add]
          exact ofTwist_injective (by simp)
        rwa [e] at h' }
  invFun N :=
    { toSubmodule := N.toSubmodule.comap (LieCharacterTwist.linearEquiv χ M).toLinearMap
      lie_mem {x m} hm := by
        have h : ofTwist m ∈ N := hm
        have h' : ofTwist ⁅x, m⁆ ∈ N := by
          rw [ofTwist_lie]
          exact add_mem (N.lie_mem h) (N.smul_mem _ h)
        exact h' }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {N N'} := ⟨fun h m hm ↦ h (show ofTwist m ∈ _ from hm), fun h _ hm ↦ h hm⟩

@[simp]
theorem mem_lieSubmoduleOrderIso {N : LieSubmodule R L (LieCharacterTwist χ M)} {m : M} :
    m ∈ lieSubmoduleOrderIso χ M N ↔ toTwist χ m ∈ N :=
  (Iff.rfl)

@[simp]
theorem mem_lieSubmoduleOrderIso_symm {N : LieSubmodule R L M} {m : LieCharacterTwist χ M} :
    m ∈ (lieSubmoduleOrderIso χ M).symm N ↔ ofTwist m ∈ N :=
  (Iff.rfl)

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

variable (χ) in
/-- A morphism of Lie modules is also a morphism of the twists by `χ`. -/
def map (f : M →ₗ⁅R,L⁆ N) : LieCharacterTwist χ M →ₗ⁅R,L⁆ LieCharacterTwist χ N where
  toLinearMap := (LieCharacterTwist.linearEquiv χ N).symm.toLinearMap ∘ₗ
    f.toLinearMap ∘ₗ (LieCharacterTwist.linearEquiv χ M).toLinearMap
  map_lie' := ofTwist_injective (by simp)

@[simp]
theorem ofTwist_map (f : M →ₗ⁅R,L⁆ N) (m : LieCharacterTwist χ M) :
    ofTwist (map χ f m) = f (ofTwist m) :=
  (rfl)

variable (M) in
/-- The twist by the zero character is `M`. The character is only required to be equal to zero, so
that this applies to a sum of opposite characters. -/
def equivOfEqZero (h : χ = 0) : LieCharacterTwist χ M ≃ₗ⁅R,L⁆ M where
  __ := LieCharacterTwist.linearEquiv χ M
  map_lie' := by simp [h]

@[simp]
theorem equivOfEqZero_apply (h : χ = 0) (m : LieCharacterTwist χ M) :
    equivOfEqZero M h m = ofTwist m :=
  (rfl)

@[simp]
theorem equivOfEqZero_symm_apply (h : χ = 0) (m : M) : (equivOfEqZero M h).symm m = toTwist χ m :=
  (rfl)

variable (χ M) in
/-- Twisting by `χ` and then by `ψ` is twisting by the sum. -/
def twistEquiv (ψ : LieCharacter R L) :
    LieCharacterTwist ψ (LieCharacterTwist χ M) ≃ₗ⁅R,L⁆ LieCharacterTwist (ψ + χ) M where
  __ := (LieCharacterTwist.linearEquiv ψ _).trans <|
    (LieCharacterTwist.linearEquiv χ M).trans (LieCharacterTwist.linearEquiv (ψ + χ) M).symm
  map_lie' := ofTwist_injective (by simp [add_smul]; abel)

@[simp]
theorem ofTwist_twistEquiv (ψ : LieCharacter R L)
    (m : LieCharacterTwist ψ (LieCharacterTwist χ M)) :
    ofTwist (twistEquiv χ M ψ m) = ofTwist (ofTwist m) :=
  (rfl)

@[simp]
theorem twistEquiv_symm_apply (ψ : LieCharacter R L) (m : LieCharacterTwist (ψ + χ) M) :
    (twistEquiv χ M ψ).symm m = toTwist ψ (toTwist χ (ofTwist m)) :=
  (rfl)

end LieCharacterTwist

end TauCeti
