/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.TruncatedPolynomial
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Basic
import Mathlib.Tactic.FinCases

/-!
# Checks for the cyclic bar constructions

* The structure maps of `TauCeti.cyclicBar` on short tuples: `t(x, y, z) = (z, x, y)`,
  `d₂(x, y, z) = (z x, y)` and `s₀(x, y) = (x, 1, y)`.
* For the monoid with zero `Π₂ = {0, 1, x}`, `x² = 0` (`TauCeti.TruncatedPolynomialMonoid 2`), which
  has the dual numbers as pointed monoid algebra, the degree weight with `w x = 1` is not a
  homomorphism to a monoid. The `1`-simplex `(x, x)` of `TauCeti.reducedCyclicBar` has weight `2`
  and is not the basepoint, while its faces are.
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

/-! ### The dual numbers -/

open reducedCyclicBar

section DualNumbers

open TruncatedPolynomialMonoid (X degree degree_X)

example : mk (a := .mk 1) (fun _ ↦ (X : TruncatedPolynomialMonoid 2)) ≠
    ((reducedCyclicBar (TruncatedPolynomialMonoid 2)).obj _).point := by
  rw [ne_eq, mk_eq_point_iff]
  simp

example : mk (a := .mk 1) (fun _ ↦ (X : TruncatedPolynomialMonoid 2)) ∈
    Set.range ((weightPartι degree 2).app (op (.mk 1))).toFun := by
  refine (mk_mem_range_weightPartι_iff _ _).2 (.inr ?_)
  rw [Finset.sum_const, degree_X one_lt_two, smul_eq_mul, mul_one]
  exact Finset.card_fin _

example : mk (a := .mk 1) (fun _ ↦ (X : TruncatedPolynomialMonoid 2)) ∉
    Set.range ((weightPartι degree 1).app (op (.mk 1))).toFun := by
  rw [mk_mem_range_weightPartι_iff, Finset.sum_const, degree_X one_lt_two, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin]
  simp

example (i : Fin 2) : ((reducedCyclicBar (TruncatedPolynomialMonoid 2)).map
    (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op).toFun
      (mk (a := .mk 1) fun _ ↦ X) =
        ((reducedCyclicBar (TruncatedPolynomialMonoid 2)).obj _).point := by
  have h : hochschildFace i (fun _ ↦ (X : TruncatedPolynomialMonoid 2)) 0 = 0 := by
    cases i using Fin.lastCases with
    | last => rw [hochschildFace_last]; simp [← pow_two]
    | cast i =>
      rw [hochschildFace_castSucc, Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
      simp [← pow_two]
  exact (map_δ_mk i _).trans (mk_eq_point_iff.2 ⟨0, h⟩)

end DualNumbers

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
