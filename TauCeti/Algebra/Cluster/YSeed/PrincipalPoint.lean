/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.Cluster.YSeed.Points
public import TauCeti.Algebra.Cluster.YSeed.Principal

/-!
# Subtraction-free principal coordinates

Transporting independent mutable variables in the principal tropical seed gives the
subtraction-free principal coordinates. Setting the mutable variables to one gives
coordinates in the principal coefficient variables alone.
-/

public section

namespace TauCeti.ExchangeMatrix

variable {K Q : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield Q]

/-- The subtraction-free coordinate of the principal pattern, with initial coordinates
in the left summand and principal coefficient variables in the right summand. -/
noncomputable def principalPoint (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) :
    K → Qsf (K ⊕ K) :=
  B.principalYSeed.pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr)) w (Qsf.X ∘ Sum.inl)

/-- The subtraction-free principal coordinate with all initial mutable coordinates set to one. -/
noncomputable def principalPointAtOne (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) : K → Qsf K :=
  fun j ↦ Qsf.eval (Sum.elim (fun _ ↦ 1) Qsf.X) (B.principalPoint w j)

/-- Before any exchanges, the principal coordinates are the initial mutable variables. -/
@[simp]
theorem principalPoint_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalPoint [] j = Qsf.X (Sum.inl j) := by
  simp [principalPoint]

/-- At the initial principal seed, setting its mutable coordinate to one gives one. -/
@[simp]
theorem principalPointAtOne_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalPointAtOne [] j = 1 := by
  simp [principalPointAtOne]

/-- Evaluating the subtraction-free principal coordinate specializes the entire point word. -/
@[simp]
theorem eval_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (x y : K → Q) (w : List K) (j : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w x j := by
  have h := congrFun (B.principalYSeed.map_pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr))
    (Qsf.eval (Sum.elim x y)) w (Qsf.X ∘ Sum.inl)) j
  simpa [principalPoint, Trop.comp_eval, Function.comp_def] using h

/-- The principal coordinate at one is obtained by setting just the mutable variables
of the subtraction-free principal coordinate to one. -/
theorem eval_one_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    Qsf.eval (Sum.elim (fun _ ↦ 1) Qsf.X) (B.principalPoint w j) = B.principalPointAtOne w j :=
  (rfl)

/-- Evaluating a principal coordinate with mutable coordinates set to one only requires
the values of the principal coefficient variables. -/
@[simp]
theorem eval_principalPointAtOne (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → Q) (w : List K) (j : K) :
    Qsf.eval y (B.principalPointAtOne w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w (fun _ ↦ 1) j := by
  rw [← eval_one_principalPoint, Qsf.map_eval]
  have h : Qsf.eval y ∘ Sum.elim (fun _ : K ↦ 1) Qsf.X = Sum.elim (fun _ ↦ 1) y := by
    funext i
    cases i <;> simp
  rw [h, eval_principalPoint]

end TauCeti.ExchangeMatrix
