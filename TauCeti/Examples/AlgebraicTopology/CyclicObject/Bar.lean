/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Checks for the cyclic bar constructions

* The structure maps of `TauCeti.cyclicBar` on short tuples: `t(x, y, z) = (z, x, y)`,
  `d₂(x, y, z) = (z x, y)` and `s₀(x, y) = (x, 1, y)`.
* For the monoid with zero `Π₂ = {0, 1, x}`, `x² = 0`, which has the dual numbers as pointed monoid
  algebra, the weight with `w x = 1` is not a homomorphism to a monoid. The `1`-simplex `(x, x)` of
  `TauCeti.reducedCyclicBar` has weight `2` and is not the basepoint, while its faces are.
* For the two axes in the plane, `(x₀, x₁)` and `(x₁, x₀)` have the same cyclic word. The cyclic
  word `x₀ x₀` has a cyclic repetition, and its part contains the `0`-simplex `(x₀²)`: the
  description of the parts below degree `m - 1` fails without the hypothesis on repetitions.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.Examples.CyclicBar

section Monoid

variable {M : Type} [Monoid M] (x y z : M)

example : (cyclicBar M).map (CyclicCategory.τ 2).op ![x, y, z] = ![z, x, y] := by
  refine (cyclicBar.map_τ _).trans ?_
  refine funext fun i : Fin 3 ↦ ?_
  fin_cases i <;> rfl

example : (cyclicBar M).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ (Fin.last 2))).op
    ![x, y, z] = ![z * x, y] := by
  refine (cyclicBar.map_δ _ _).trans ((hochschildFace_last _).trans ?_)
  ext i
  fin_cases i <;> rfl

example : (cyclicBar M).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ (0 : Fin 2))).op
    ![x, y] = ![x, 1, y] := by
  refine (cyclicBar.map_σ _ _).trans ?_
  refine funext fun i : Fin 3 ↦ ?_
  fin_cases i <;> rfl

end Monoid

/-- The monoid with zero `{0, 1, x}` with `x² = 0`. -/
inductive DualNumberMonoid : Type
  | zero
  | one
  | x
  deriving DecidableEq, Fintype

namespace DualNumberMonoid

/-- The multiplication with `x² = 0`. -/
protected def mul : DualNumberMonoid → DualNumberMonoid → DualNumberMonoid
  | one, b => b
  | a, one => a
  | _, _ => zero

instance : MonoidWithZero DualNumberMonoid where
  zero := zero
  one := one
  mul := DualNumberMonoid.mul
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide

/-- The weight on `{0, 1, x}` with `w x = 1`. -/
def weight : PointedMonoidWeight DualNumberMonoid ℕ where
  toFun
    | x => 1
    | _ => 0
  map_zero' := rfl
  map_one' := rfl
  map_mul' {a b} := by revert a b; decide

end DualNumberMonoid

open DualNumberMonoid reducedCyclicBar

example : mk (a := .mk 1) ![x, x] ≠ ((reducedCyclicBar DualNumberMonoid).obj _).point := by
  rw [ne_eq, mk_eq_point_iff]
  decide

example : mk (a := .mk 1) ![x, x] ∈
    Set.range ((weightPartι DualNumberMonoid.weight 2).app (op (.mk 1))).toFun :=
  (mk_mem_range_weightPartι_iff _ _).2 (.inr rfl)

example : mk (a := .mk 1) ![x, x] ∉
    Set.range ((weightPartι DualNumberMonoid.weight 1).app (op (.mk 1))).toFun := by
  rw [mk_mem_range_weightPartι_iff]
  decide

example (i : Fin 2) : ((reducedCyclicBar DualNumberMonoid).map
    (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op).toFun (mk (a := .mk 1) ![x, x]) =
      ((reducedCyclicBar DualNumberMonoid).obj _).point := by
  have h : hochschildFace i ![x, x] 0 = 0 := by
    cases i using Fin.lastCases with
    | last => rw [hochschildFace_last]; rfl
    | cast i => rw [hochschildFace_castSucc, Subsingleton.elim i 0]; rfl
  exact (map_δ_mk i _).trans (mk_eq_point_iff.2 ⟨0, h⟩)

/-! ### Coordinate axes -/

open CoordinateAxesMonoid (X wordPartι tupleWord_def tupleWord_X mk_mem_range_wordPartι_iff)

example : mk (a := .mk 1) (fun i ↦ X (![0, 1] i)) ∈
    Set.range ((wordPartι (([0, 1] : List (Fin 2)) : Cycle (Fin 2))).app (op (.mk 1))).toFun :=
  mk_mem_range_wordPartι_iff.2 (.inr (congrArg _ (tupleWord_X _)))

example : mk (a := .mk 1) (fun i ↦ X (![1, 0] i)) ∈
    Set.range ((wordPartι (([0, 1] : List (Fin 2)) : Cycle (Fin 2))).app (op (.mk 1))).toFun :=
  mk_mem_range_wordPartι_iff.2 (.inr ((congrArg _ (tupleWord_X _)).trans
    (Cycle.coe_eq_coe.2 ⟨1, rfl⟩)))

example : mk (a := .mk 0) (fun _ ↦ X (0 : Fin 2) ^ 2) ∈
    Set.range ((wordPartι (([0, 0] : List (Fin 2)) : Cycle (Fin 2))).app (op (.mk 0))).toFun :=
  mk_mem_range_wordPartι_iff.2 (.inr (congrArg _ (by simp [tupleWord_def, List.replicate_succ])))

example : mk (a := .mk 0) (fun _ ↦ X (0 : Fin 2) ^ 2) ≠
    ((reducedCyclicBar (CoordinateAxesMonoid (Fin 2))).obj _).point := by
  rw [ne_eq, mk_eq_point_iff]
  simp

end TauCeti.Examples.CyclicBar
