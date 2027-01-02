/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The tautological character with values in a group algebra

A homomorphism `κ : G → Λ` from a monoid to a group gives the character `g ↦ [κ(g)]` of `G` with
values in the units of the group algebra `R[Λ]`, the *tautological character* of `κ`. Its composites
with the algebra homomorphisms `R[Λ] → A` are the characters `χ ∘ κ`, for `χ : Λ → Aˣ`.

For a topological group `G`, the smoothness of this character is studied in
`TauCeti.Topology.Algebra.Group.TautologicalCharacter`.

## Main definitions

* `MonoidHom.tautologicalCharacter`: the character `g ↦ [κ(g)]`.

## Main results

* `MonoidHom.ker_tautologicalCharacter`: over a nontrivial ring, the kernel of the tautological
  character of a homomorphism of groups `κ` is the kernel of `κ`.
* `MonoidHom.unitsMap_comp_tautologicalCharacter`: the composite with the algebra homomorphism of a
  character `χ` of `Λ` is `χ ∘ κ`.

## References

* J. Bernstein, *Representations of `p`-adic groups*, lectures at Harvard University (1992), written
  by K. E. Rumelhart, Chapter II, §3.
-/

public section

namespace MonoidHom

section Algebra

variable {G H Λ : Type*} [Monoid G] [Monoid H] [Group Λ] (κ : G →* Λ) (R : Type*) [Semiring R]

/-- **The tautological character** `g ↦ [κ(g)]` of a homomorphism `κ : G → Λ` to a group, with
values in the units of the group algebra `R[Λ]`. -/
noncomputable def tautologicalCharacter : G →* (MonoidAlgebra R Λ)ˣ :=
  (MonoidAlgebra.of R Λ).toHomUnits.comp κ

/-- The value of the tautological character at `g` is the basis element of `κ g`. -/
@[simp]
theorem coe_tautologicalCharacter_apply (g : G) :
    (κ.tautologicalCharacter R g : MonoidAlgebra R Λ) = MonoidAlgebra.single (κ g) 1 :=
  (rfl)

/-- The tautological character is functorial in the group. -/
theorem tautologicalCharacter_comp (f : H →* G) :
    (κ.comp f).tautologicalCharacter R = (κ.tautologicalCharacter R).comp f :=
  (rfl)

end Algebra

section Kernel

variable {G Λ : Type*} [Group G] [Group Λ] (κ : G →* Λ) (R : Type*) [Semiring R]

/-- The tautological character is trivial on the kernel of `κ`. -/
theorem ker_le_ker_tautologicalCharacter : κ.ker ≤ (κ.tautologicalCharacter R).ker :=
  fun g hg ↦ mem_ker.2 <| by rw [tautologicalCharacter, comp_apply, mem_ker.1 hg, map_one]

/-- Over a nontrivial ring, the kernel of the tautological character is the kernel of `κ`. -/
@[simp]
theorem ker_tautologicalCharacter [Nontrivial R] : (κ.tautologicalCharacter R).ker = κ.ker := by
  ext g
  rw [mem_ker, mem_ker, ← Units.val_inj, coe_tautologicalCharacter_apply, Units.val_one,
    MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero]

end Kernel

section Lift

variable {G Λ R A : Type*} [Monoid G] [Group Λ] (κ : G →* Λ) [CommSemiring R] [Semiring A]
  [Algebra R A]

/-- **The composites of the tautological character** with the algebra homomorphisms `R[Λ] → A` are
the characters `χ ∘ κ`. -/
theorem unitsMap_comp_tautologicalCharacter (χ : Λ →* Aˣ) :
    (Units.map (MonoidAlgebra.lift R A Λ ((Units.coeHom A).comp χ) : MonoidAlgebra R Λ →* A)).comp
      (κ.tautologicalCharacter R) = χ.comp κ :=
  ext fun g ↦ Units.ext <| by simp

end Lift

end MonoidHom
