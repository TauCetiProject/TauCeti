/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.GroupTheory.ZStar.Basic

/-!
# Regression examples: the subgroup `Z*(G)`

These examples exercise `TauCeti.GroupTheory.ZStar.Basic` at the prime `2`:

* in `S₃` the transposition `(0 1)` is not central, but it lies in `Z*(S₃)`: every commutator
  with it is an even permutation, and `A₃` has odd order `3`;
* in the dihedral group `D₈` of order eight, a `2`-group, `Z*(D₈)` is the centre, so the
  reflection `sr 0` does not lie in it, while the rotation `r 2` does.
-/

open Equiv TauCeti

-- The transposition `(0 1)` of `S₃` is not central.
example : swap (0 : Fin 3) 1 ∉ Subgroup.center (Perm (Fin 3)) := by
  rw [Subgroup.mem_center_iff]
  decide

-- The transposition `(0 1)` of `S₃` lies in `Z*(S₃)`, through the existence form with `N = A₃`.
example : swap (0 : Fin 3) 1 ∈ zStar 2 (Perm (Fin 3)) := by
  refine mem_zStar_two_iff_exists_odd.mpr ⟨alternatingGroup (Fin 3), inferInstance, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  · intro g
    rw [Perm.mem_alternatingGroup]
    simp [Perm.sign_mul, Perm.sign_inv, mul_comm (Perm.sign g)]

-- `Z*(D₈)` is the centre of `D₈`.
example : zStar 2 (DihedralGroup 4) = Subgroup.center (DihedralGroup 4) :=
  IsPGroup.zStar_eq_center (IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl))

-- The reflection `sr 0` of `D₈` does not lie in `Z*(D₈)`, while the rotation `r 2` does.
example : DihedralGroup.sr 0 ∉ zStar 2 (DihedralGroup 4) ∧
    DihedralGroup.r 2 ∈ zStar 2 (DihedralGroup 4) := by
  rw [IsPGroup.zStar_eq_center (IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)),
    Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  decide
