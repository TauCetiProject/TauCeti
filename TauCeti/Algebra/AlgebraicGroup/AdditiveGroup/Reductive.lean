/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# The additive group is not reductive

The additive group over a field is smooth, connected and unipotent, so it is its own unipotent
radical. As it is not trivial, it is not reductive.

## Main results

* `TauCeti.AdditiveGroup.not_reductiveCommHopfAlgProperty_coordinateHopfAlgebra`: `𝔾ₐ` is not
  reductive over any field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 14 and 19.
-/

public section

namespace TauCeti.AdditiveGroup

universe u

/-- **The additive group over a field is not reductive**: it is its own unipotent radical. -/
theorem not_reductiveCommHopfAlgProperty_coordinateHopfAlgebra (k : Type u) [Field k] :
    ¬ reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k)) := by
  intro h
  have hbot := (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_bot_iff
    (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k))).mpr
      ⟨geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k,
        smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra k⟩
  rw [h.unipotentRadicalDefiningIdeal_eq_augmentation] at hbot
  have hx : SymmetricAlgebra.ι k k 1 ∈ HopfIdeal.augmentation k (SymmetricAlgebra k k) := by
    simp
  rw [hbot, HopfIdeal.mem_bot, ← pow_one (SymmetricAlgebra.ι k k 1), ← monomialBasis_apply] at hx
  exact (monomialBasis k).ne_zero 1 hx

end TauCeti.AdditiveGroup
