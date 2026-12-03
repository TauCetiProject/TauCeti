/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Existence
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum

import TauCeti.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.FinCases

/-!
# Chevalley constants of small reductive root data

Three checks of `RootPairing.Base.chevalleyConstants` and of its integral Lie algebra.

* A root-free datum gives the toral Lie algebra on the whole cocharacter lattice.
* The root datum of `SO₄` has type `A₁ × A₁`. Its coroots `±e₀ ± e₁` span a sublattice of index two
  in `ℤ²`. Root vectors of different components commute.
* For `GL₂`, the cocharacter `y = (1, 0)` has weight one on the root line of `α = e₀ - e₁`, although
  it is not in the span of the central cocharacter `(1, 1)` and the coroot `(1, -1)`.
-/

public section

open RootPairing RootPairing.ChevalleyLieAlgebra

namespace TauCeti.Examples.ChevalleyExistence

section RootFree

variable {ι X Y : Type*} [IsEmpty ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced] (b : P.Base)

example : b.chevalleyConstants = .ofIsEmpty P := Subsingleton.elim _ _

example : IsLieAbelian (ChevalleyLieAlgebra b.chevalleyConstants) := inferInstance

/-- A root-free datum of rank one gives the toral Lie algebra of rank one. -/
theorem finrank_root_free_rank_one {P : RootPairing ι ℤ ℤ ℤ} [P.IsReduced] (b : P.Base) :
    Module.finrank ℤ (ChevalleyLieAlgebra b.chevalleyConstants) = 1 := by
  rw [← (cartanEquivOfIsEmpty b.chevalleyConstants).finrank_eq, Module.finrank_self]

end RootFree

section TypeAOneTimesAOne

open DynkinType _root_.Matrix

private instance : (typeDClassicalRootDatum 2).IsReduced :=
  isReduced_of_pairing_comm _ fun i j ↦ by
    rw [typeDClassicalRootDatum_pairing, typeDClassicalRootDatum_pairing, dotProduct_comm]

private abbrev subRoot : TypeDRoot 2 := typeDRootSub (i := 0) (j := 1) (by decide)

private abbrev addRoot : TypeDRoot 2 := typeDRootAdd (i := 0) (j := 1) (by decide)

/-- A root not orthogonal to a vector of coordinate sum zero has coordinate sum zero. -/
private theorem add_eq_zero_of_dotProduct_ne_zero {x : Fin 2 → ℤ} (y : TypeDRoot 2)
    (hx : x 0 + x 1 = 0) (h : x ⬝ᵥ y.val ≠ 0) : y.val 0 + y.val 1 = 0 := by
  obtain ⟨i, j, hij, hy⟩ := y.exists_eq_single_sub_or_add_or_neg_add
  rcases hy with hy | hy | hy <;> rw [hy] at h ⊢ <;> fin_cases i <;> fin_cases j <;>
    simp_all [dotProduct, Fin.sum_univ_two] <;> omega

private theorem add_eq_zero_of_reachable {x y : TypeDRoot 2}
    (h : (typeDClassicalRootDatum 2).nonorthogonalGraph.Reachable x y)
    (hx : x.val 0 + x.val 1 = 0) : y.val 0 + y.val 1 = 0 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | @cons x y _ hadj _ ih =>
    refine ih (add_eq_zero_of_dotProduct_ne_zero y hx fun h0 ↦ ?_)
    refine ((nonorthogonalGraph_adj _).mp hadj).2 ⟨?_, ?_⟩
    · rw [typeDClassicalRootDatum_pairing, h0]
    · rw [typeDClassicalRootDatum_pairing, dotProduct_comm, h0]

private theorem componentOf_ne : (typeDClassicalRootDatum 2).componentOf subRoot ≠
    (typeDClassicalRootDatum 2).componentOf addRoot := fun h ↦ by
  have := add_eq_zero_of_reachable (SimpleGraph.ConnectedComponent.exact h) (by simp)
  simp at this

/-- Root vectors of the two components of type `A₁ × A₁` commute. -/
example : ⁅root (typeDClassicalBase le_rfl).chevalleyConstants subRoot,
    root (typeDClassicalBase le_rfl).chevalleyConstants addRoot⁆ = 0 :=
  root_lie_root_of_componentOf_ne _ componentOf_ne

/-- The cocharacter `(1, 0)` outside the coroot lattice acts on both components. -/
example (i : TypeDRoot 2) :
    ⁅cartan (typeDClassicalBase le_rfl).chevalleyConstants (Pi.single 0 1),
      root (typeDClassicalBase le_rfl).chevalleyConstants i⁆ =
      i.val 0 • root (typeDClassicalBase le_rfl).chevalleyConstants i := by
  simp

end TypeAOneTimesAOne

section GeneralLinearTwo

private noncomputable abbrev glTwoTable :=
  (GeneralLinear.diagonalRootBase.{0} 1).chevalleyConstants

private def positiveRoot : GeneralLinear.DiagonalRootIndex.{0} 2 :=
  ⟨(ULift.up 0, ULift.up 1), by decide⟩

private def firstCocharacter : ULift.{0} (Fin 2) → ℤ := fun i ↦ if i.down = 0 then 1 else 0

/-- The cocharacter `(1, 0)` has weight one on the positive root line of `GL₂`. -/
example : ⁅cartan glTwoTable firstCocharacter, root glTwoTable positiveRoot⁆ =
    root glTwoTable positiveRoot := by
  rw [cartan_lie_root]
  simp [GeneralLinear.diagonalRootDatum_toLinearMap, GeneralLinear.diagonalRootDatum_root,
    GeneralLinear.diagonalRoot_eq_coordinateRoot, SplitTorus.coordinateRoot_def,
    positiveRoot, firstCocharacter]

/-- The cocharacter `(1, 0)` is not an integral combination of the central cocharacter `(1, 1)`
and the coroot `(1, -1)`. -/
example : firstCocharacter ∉ Submodule.span ℤ
    {fun _ ↦ 1, (GeneralLinear.diagonalRootDatum.{0} 2).coroot positiveRoot} := by
  rw [Submodule.mem_span_pair]
  rintro ⟨a, b, h⟩
  have h0 := congrFun h (ULift.up 0)
  have h1 := congrFun h (ULift.up 1)
  simp [firstCocharacter, positiveRoot] at h0 h1
  omega

end GeneralLinearTwo

end TauCeti.Examples.ChevalleyExistence
