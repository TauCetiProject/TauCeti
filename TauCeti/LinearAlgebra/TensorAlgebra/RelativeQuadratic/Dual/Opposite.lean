/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.LeftDual
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Opposite
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Dual

/-!
# Quadratic duals over the opposite base

Opposing the values of a left-linear form gives a right-linear form on the opposite
bimodule. The resulting change of generators identifies the opposed left relations
with the right orthogonal relations of the opposite presentation. This uses the ordered
pairings for arbitrary bimodules, so the comparison requires no finite projectivity or
separation hypotheses.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 07 (`07-opposite-and-handedness.patch`,
Git tree `ad7fc35852ca0d6fa68f4434d8340adbded12535`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.RelativeQuadraticAlgebra

open scoped BimoduleLeftDual BimoduleRightDual
open OppositeBimodule

universe v uS uV

variable {k : Type v} {S : Type uS} {V : Type uV} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

local notation "O" => OppositeBimodule k S
local notation "L" => Module.Dual S V

/-- Opposed left relations correspond exactly to the right relations of the opposite. -/
theorem mem_orthogonal_oppositeRelations_iff (z : BalancedTensorProduct k Sᵐᵒᵖ (O L) (O L)) :
    leftDualTensorEquiv k S V z ∈ orthogonal (oppositeRelations R) ↔
      z ∈ oppositeRelations (leftDualRelations R) := by
  rw [mem_orthogonal_iff, mem_oppositeRelations_iff, mem_leftDualRelations_iff]
  constructor
  · intro h x hx
    have he := h (tensorEquiv k S V V x) ((tensorEquiv_mem_oppositeRelations_iff R x).2 hx)
    rw [rightPair_leftDualTensorEquiv, LinearEquiv.symm_apply_apply] at he
    exact congrArg unop he
  · intro h p hp
    rw [rightPair_leftDualTensorEquiv, h _ ((mem_oppositeRelations_iff R p).1 hp), op_zero]

/-- Opposing the left quadratic dual gives the right quadratic dual of the opposite. -/
def leftQuadraticDualOpEquiv :
    (leftQuadraticDual R)ᵐᵒᵖ ≃ₐ[k] rightQuadraticDual (oppositeRelations R) := by
  refine (oppositeEquiv (leftDualRelations R)).symm.trans
    (congrGenerators _ _ (leftDualEquiv k S V) (leftDualEquiv_smul k S V)
      (leftDualEquiv_op_smul k S V) ?_)
  have he : (BalancedTensorProduct.congr (leftDualEquiv k S V) (leftDualEquiv k S V)
      (leftDualEquiv_op_smul k S V) (leftDualEquiv_smul k S V)).toLinearMap =
      (leftDualTensorEquiv k S V).toLinearMap :=
    BalancedTensorProduct.hom_ext fun f g ↦ by simp
  intro z
  exact (LinearMap.congr_fun he z).symm ▸ mem_orthogonal_oppositeRelations_iff R z

/-- The equivalence sends the opposed left-dual generator to the form with opposed values. -/
@[simp]
theorem leftQuadraticDualOpEquiv_ι (f : L) :
    leftQuadraticDualOpEquiv R (op (ι (leftDualRelations R) f)) =
      ι (orthogonal (oppositeRelations R)) (leftDualEquiv k S V (OppositeBimodule.of k S L f)) := by
  have he := oppositeEquiv_ι (leftDualRelations R) (OppositeBimodule.of k S L f)
  rw [LinearEquiv.symm_apply_apply] at he
  rw [leftQuadraticDualOpEquiv, AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply,
    congrGenerators_ι]

/-- The equivalence respects the specified opposite base in both presentations. -/
@[simp]
theorem leftQuadraticDualOpEquiv_base (s : S) :
    leftQuadraticDualOpEquiv R (op (base (leftDualRelations R) s)) =
      base (orthogonal (oppositeRelations R)) (op s) := by
  have he := oppositeEquiv_base (leftDualRelations R) (op s)
  rw [unop_op] at he
  rw [leftQuadraticDualOpEquiv, AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply,
    congrGenerators_base]

end TauCeti.RelativeQuadraticAlgebra
