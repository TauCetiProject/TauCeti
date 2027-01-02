/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.Commutator.CPExteriorSquare
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection

/-!
# Commutativity-preserving wedges in small groups

The commutator map identifies the exterior square of the symmetric group on three letters
with the alternating subgroup. Its value on a transposition and a three-cycle distinguishes
the commutator convention. In the upper unitriangular group of degree three, the same
convention gives the positive product of the two adjacent entries in the corner.
-/

namespace TauCeti.Examples

open CPExteriorSquare

example : Function.Bijective
    ((MulEquiv.subgroupCongr commutator_perm_fin_three_eq_alternatingGroup) ∘ kappa) := by
  apply (MulEquiv.subgroupCongr _).bijective.comp
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (p := 2) (by
      rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two])
  exact ⟨kappa_injective_of_isCyclic_quotient (A := alternatingGroup (Fin 3)), kappa_surjective⟩

example : (kappa (wedge (Equiv.swap (0 : Fin 3) 1) (finRotate 3)) : Equiv.Perm (Fin 3)) =
    finRotate 3 := by
  rw [kappa_wedge]
  decide

open UpperUnitriangularGroup

example {R : Type*} [Ring R] (a b : R) :
    (kappa (wedge (transvection (by decide : (0 : Fin 3) < 1) a)
      (transvection (by decide : (1 : Fin 3) < 2) b)) : upperUnitriangularGroup (Fin 3) R) =
        transvection (by decide : (0 : Fin 3) < 2) (a * b) := by
  simp [commutatorElement_transvection]

example {R : Type*} [Ring R] {a b : R} (h : a * b ≠ 0) :
    wedge (transvection (by decide : (0 : Fin 3) < 1) a)
      (transvection (by decide : (1 : Fin 3) < 2) b) ≠ 1 := by
  simpa only [Ne, wedge_eq_one_iff, ← commutatorElement_eq_one_iff_commute,
    commutatorElement_transvection, transvection_eq_one_iff] using h

end TauCeti.Examples
