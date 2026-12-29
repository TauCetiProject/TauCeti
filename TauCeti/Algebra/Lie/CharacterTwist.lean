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

The new bracket needs a new carrier. As for Mathlib's `WithLp`, the carrier is a one-field structure
whose module structure is transported from `M`, so that `χ` can be read off the type.

Scalars preserve every submodule, so the twist has the same Lie submodules as `M`
(`TauCeti.LieCharacterTwist.lieSubmoduleOrderIso`).

The same formula twists a Lie homomorphism `f` from `L` into an associative algebra, to
`x ↦ f x + χ x • 1`. For the action of `L` on `M` this is the action on the twist of `M`
(`LieHom.charTwist_toEnd_apply`).

## Main definitions

* `LieHom.charTwist f χ`: the twist of a homomorphism `f` into an associative algebra by `χ`.

* `TauCeti.LieCharacterTwist χ M`: the twist of the Lie module `M` by the character `χ`.
* `TauCeti.LieCharacterTwist.linearEquiv`: the identification of the underlying `R`-modules.
* `TauCeti.LieCharacterTwist.lieSubmoduleOrderIso`: the twist has the same Lie submodules.
* `TauCeti.LieCharacterTwist.map`, `TauCeti.LieCharacterTwist.equivOfEqZero`,
  `TauCeti.LieCharacterTwist.twistTwistEquiv`: twisting is functorial and an action of the additive
  group of characters.
-/

public section

namespace TauCeti

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section LieHom

variable {A : Type*} [Ring A] [Algebra R A]

/-- **The twist of a Lie homomorphism `f` into an associative algebra by a character `χ`**: the map
`x ↦ f x + χ x • 1`. It is again a homomorphism because `χ` kills every bracket and `1` is
central. -/
def _root_.LieHom.charTwist (f : L →ₗ⁅R⁆ A) (χ : LieCharacter R L) : L →ₗ⁅R⁆ A where
  toLinearMap := f.toLinearMap + χ.toLinearMap.smulRight 1
  map_lie' {x y} := by
    simp [LieRing.of_associative_ring_bracket, add_mul, mul_add]
    module

@[simp]
theorem _root_.LieHom.charTwist_apply (f : L →ₗ⁅R⁆ A) (χ : LieCharacter R L) (x : L) :
    f.charTwist χ x = f x + χ x • 1 :=
  (rfl)

@[simp]
theorem _root_.LieHom.charTwist_zero (f : L →ₗ⁅R⁆ A) : f.charTwist 0 = f :=
  LieHom.ext fun _ ↦ by simp

/-- Twisting by `χ` and then by `ψ` is twisting by the sum. -/
@[simp]
theorem _root_.LieHom.charTwist_charTwist (f : L →ₗ⁅R⁆ A) (χ ψ : LieCharacter R L) :
    (f.charTwist χ).charTwist ψ = f.charTwist (ψ + χ) :=
  LieHom.ext fun _ ↦ by simp [add_smul]; abel

end LieHom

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

@[simp]
theorem equiv_apply (m : LieCharacterTwist χ M) : LieCharacterTwist.equiv χ M m = ofTwist m :=
  (rfl)

@[simp]
theorem equiv_symm_apply (m : M) : (LieCharacterTwist.equiv χ M).symm m = toTwist χ m :=
  (rfl)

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
theorem addEquiv_apply (m : LieCharacterTwist χ M) :
    LieCharacterTwist.addEquiv χ M m = ofTwist m :=
  (rfl)

@[simp]
theorem addEquiv_symm_apply (m : M) : (LieCharacterTwist.addEquiv χ M).symm m = toTwist χ m :=
  (rfl)

@[simp]
theorem ofTwist_add (m n : LieCharacterTwist χ M) : ofTwist (m + n) = ofTwist m + ofTwist n :=
  (rfl)

@[simp]
theorem ofTwist_zero : ofTwist (0 : LieCharacterTwist χ M) = 0 :=
  (rfl)

@[simp]
theorem ofTwist_neg (m : LieCharacterTwist χ M) : ofTwist (-m) = -ofTwist m :=
  (rfl)

@[simp]
theorem ofTwist_sub (m n : LieCharacterTwist χ M) : ofTwist (m - n) = ofTwist m - ofTwist n :=
  (rfl)

@[simp]
theorem toTwist_add (m n : M) : toTwist χ (m + n) = toTwist χ m + toTwist χ n :=
  (rfl)

@[simp]
theorem toTwist_zero : toTwist χ (0 : M) = 0 :=
  (rfl)

@[simp]
theorem toTwist_neg (m : M) : toTwist χ (-m) = -toTwist χ m :=
  (rfl)

@[simp]
theorem toTwist_sub (m n : M) : toTwist χ (m - n) = toTwist χ m - toTwist χ n :=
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

@[simp]
theorem toTwist_smul (r : R) (m : M) : toTwist χ (r • m) = r • toTwist χ m :=
  (rfl)

instance [Module.Finite R M] : Module.Finite R (LieCharacterTwist χ M) :=
  Module.Finite.equiv (LieCharacterTwist.linearEquiv χ M).symm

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

/-- The twist of the action on `M` is the action on the twist of `M`. -/
theorem _root_.LieHom.charTwist_toEnd_apply (x : L) (m : M) :
    (LieModule.toEnd R L M).charTwist χ x m = ofTwist ⁅x, toTwist χ m⁆ := by
  simp

/-- The bracket of `M`, computed in the twist. -/
theorem toTwist_lie (x : L) (m : M) :
    toTwist χ ⁅x, m⁆ = ⁅x, toTwist χ m⁆ - χ x • toTwist χ m :=
  ofTwist_injective (by simp)

instance : LieModule R L (LieCharacterTwist χ M) where
  smul_lie r x m := ofTwist_injective <| by simp [smul_add, smul_smul]
  lie_smul r x m := ofTwist_injective <| by simp [smul_comm (χ x) r]

variable (χ M) in
/-- **The twist has the same Lie submodules**: the two brackets with `x` differ by a scalar. -/
def lieSubmoduleOrderIso : LieSubmodule R L (LieCharacterTwist χ M) ≃o LieSubmodule R L M where
  toFun N :=
    { toSubmodule := N.toSubmodule.comap (LieCharacterTwist.linearEquiv χ M).symm.toLinearMap
      lie_mem {x m} hm := by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
          linearEquiv_symm_apply, LieSubmodule.mem_toSubmodule] at hm ⊢
        rw [toTwist_lie]
        exact sub_mem (N.lie_mem hm) (N.smul_mem _ hm) }
  invFun N :=
    { toSubmodule := N.toSubmodule.comap (LieCharacterTwist.linearEquiv χ M).toLinearMap
      lie_mem {x m} hm := by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
          linearEquiv_apply, LieSubmodule.mem_toSubmodule, ofTwist_lie] at hm ⊢
        exact add_mem (N.lie_mem hm) (N.smul_mem _ hm) }
  -- The two preimages are taken along inverse bijections, whose composites are the identity by
  -- definition.
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {N N'} := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← LieSubmodule.toSubmodule_le_toSubmodule]
    exact Submodule.comap_le_comap_iff_of_surjective
      (LieCharacterTwist.linearEquiv χ M).symm.surjective

@[simp]
theorem mem_lieSubmoduleOrderIso {N : LieSubmodule R L (LieCharacterTwist χ M)} {m : M} :
    m ∈ lieSubmoduleOrderIso χ M N ↔ toTwist χ m ∈ N :=
  (Iff.rfl)

@[simp]
theorem mem_lieSubmoduleOrderIso_symm {N : LieSubmodule R L M} {m : LieCharacterTwist χ M} :
    m ∈ (lieSubmoduleOrderIso χ M).symm N ↔ ofTwist m ∈ N :=
  (Iff.rfl)

/-- The Lie submodule of `M` corresponding to the one generated by `s` is generated by the
underlying vectors of `s`. -/
@[simp]
theorem lieSubmoduleOrderIso_lieSpan (s : Set (LieCharacterTwist χ M)) :
    lieSubmoduleOrderIso χ M (LieSubmodule.lieSpan R L s) =
      LieSubmodule.lieSpan R L (ofTwist '' s) :=
  eq_of_forall_ge_iff fun N ↦ by
    simp only [← OrderIso.le_symm_apply, LieSubmodule.lieSpan_le, Set.subset_def,
      Set.forall_mem_image, SetLike.mem_coe, mem_lieSubmoduleOrderIso_symm]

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

@[simp]
theorem map_id : map χ (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = LieModuleHom.id :=
  LieModuleHom.ext fun _ ↦ ofTwist_injective (by simp)

theorem map_comp {P : Type*} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
    (g : N →ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) : map χ (g.comp f) = (map χ g).comp (map χ f) :=
  LieModuleHom.ext fun _ ↦ ofTwist_injective (by simp)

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
def twistTwistEquiv (ψ : LieCharacter R L) :
    LieCharacterTwist ψ (LieCharacterTwist χ M) ≃ₗ⁅R,L⁆ LieCharacterTwist (ψ + χ) M where
  __ := (LieCharacterTwist.linearEquiv ψ _).trans <|
    (LieCharacterTwist.linearEquiv χ M).trans (LieCharacterTwist.linearEquiv (ψ + χ) M).symm
  map_lie' := ofTwist_injective (by simp [add_smul]; abel)

@[simp]
theorem ofTwist_twistTwistEquiv (ψ : LieCharacter R L)
    (m : LieCharacterTwist ψ (LieCharacterTwist χ M)) :
    ofTwist (twistTwistEquiv χ M ψ m) = ofTwist (ofTwist m) :=
  (rfl)

@[simp]
theorem twistTwistEquiv_symm_apply (ψ : LieCharacter R L) (m : LieCharacterTwist (ψ + χ) M) :
    (twistTwistEquiv χ M ψ).symm m = toTwist ψ (toTwist χ (ofTwist m)) :=
  (rfl)

end LieCharacterTwist

end TauCeti
