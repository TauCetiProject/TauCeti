/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule

import TauCeti.Algebra.Module.CharacterModule.Torsion
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Self-duality of finite abelian groups

A finite abelian group `A` and its `ℚ/ℤ`-character group have the same torsion counts.
Indeed, characters killed by `m` correspond to characters of `A/mA`, and this quotient
has as many elements as the kernel of multiplication by `m` on `A`. The classification
by torsion counts then gives an isomorphism without choosing cyclic generators.
-/

public section

namespace TauCeti

/-- A finite abelian group is noncanonically isomorphic to its group of `ℚ/ℤ`-characters. -/
theorem AddCommGroup.nonempty_addEquiv_characterModule (A : Type*) [AddCommGroup A] [Finite A] :
    Nonempty (A ≃+ CharacterModule A) := by
  apply nonempty_addEquiv_iff_card_torsionBy_eq.mpr
  intro m
  -- The characters killed by m are the characters on A/mA.
  have h := Nat.card_congr
    (CharacterModule.quotientSMulTopDualEquiv A (Ideal.span {(m : ℤ)})).toEquiv
  -- Resolve the two integral module structures before rewriting the torsion submodule.
  rw [Subsingleton.elim (_root_.CharacterModule.instModule ℤ A)
    (AddCommGroup.toIntModule (CharacterModule A))] at h
  rw [natCard_characterModule, Submodule.ideal_span_singleton_smul,
    Submodule.torsionBySet_ideal_span_singleton_eq] at h
  -- AddSubgroup.torsionBy is the underlying subgroup of the integral torsion submodule.
  exact (natCard_quotSMulTop_eq_natCard_torsionBy (m : ℤ) (M := A)).symm.trans h

end TauCeti
