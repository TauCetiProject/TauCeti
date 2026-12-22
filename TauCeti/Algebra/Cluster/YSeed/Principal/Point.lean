/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.Cluster.Laurent.FrozenOrder
public import TauCeti.Algebra.Cluster.YSeed.Points
public import TauCeti.Algebra.Cluster.YSeed.Principal.Basic

/-!
# Subtraction-free principal coordinates

Transporting independent mutable variables in the principal tropical seed gives the
subtraction-free principal coordinates. Setting the mutable variables to one gives the
subtraction-free representatives of the F-polynomials.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compositio Mathematica
  143 (2007), §3, Definition 3.1 (principal coefficients) and Definition 3.3 (F-polynomials).
-/

public section

namespace TauCeti.ExchangeMatrix

variable {K Q : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield Q]

/-- The subtraction-free coordinate of the principal pattern, with initial coordinates
in the left summand and principal coefficient variables in the right summand. -/
noncomputable def principalPoint (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) :
    K → Qsf (K ⊕ K) :=
  B.principalYSeed.pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr)) w (Qsf.X ∘ Sum.inl)

/-- The subtraction-free representative of the F-polynomial, obtained by setting all initial
mutable coordinates to one. -/
noncomputable def principalFPolynomial (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) : K → Qsf K :=
  fun j ↦ Qsf.eval (Sum.elim (fun _ ↦ 1) Qsf.X) (B.principalPoint w j)

/-- Before any exchanges, the principal coordinates are the initial mutable variables. -/
@[simp]
theorem principalPoint_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalPoint [] j = Qsf.X (Sum.inl j) := by
  simp [principalPoint]

/-- At the initial principal seed, setting its mutable coordinate to one gives one. -/
@[simp]
theorem principalFPolynomial_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalFPolynomial [] j = 1 := by
  simp [principalFPolynomial]

/-- Appending a mutation leaves each nonpivot principal coordinate unchanged. -/
@[simp]
theorem principalPoint_append_singleton_of_ne (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) {j k : K} (h : j ≠ k) :
    B.principalPoint (w ++ [k]) j = B.principalPoint w j := by
  simp only [principalPoint, YSeed.pointMutationWordEquiv_append, Equiv.trans_apply,
    YSeed.pointMutationWordEquiv_cons, YSeed.pointMutationWordEquiv_nil, Equiv.refl_apply,
    YSeed.pointMutationEquiv_apply, YSeed.pointMutation_of_ne _ _ h]

/-- Appending a mutation leaves each nonpivot F-polynomial representative unchanged. -/
@[simp]
theorem principalFPolynomial_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) {j k : K} (h : j ≠ k) :
    B.principalFPolynomial (w ++ [k]) j = B.principalFPolynomial w j := by
  simp only [principalFPolynomial, principalPoint_append_singleton_of_ne _ _ h]

/-- Evaluating the subtraction-free principal coordinate specializes the entire point word. -/
@[simp]
theorem eval_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (x y : K → Q) (w : List K) (j : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w x j := by
  have h := congrFun (B.principalYSeed.map_pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr))
    (Qsf.eval (Sum.elim x y)) w (Qsf.X ∘ Sum.inl)) j
  simpa [principalPoint, Trop.comp_eval, Function.comp_def] using h

/-- The subtraction-free coordinate of the principal tropical seed is the principal point. -/
theorem principalYSeed_subtractionFreeCoordinate
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    B.principalYSeed.subtractionFreeCoordinate w j = B.principalPoint w j := by
  rw [YSeed.subtractionFreeCoordinate_def, ← B.eval_principalPoint
    (fun i ↦ Qsf.X (Sum.inl i)) (fun j ↦ Qsf.X (Sum.inr j)) w j]
  have helim : Sum.elim (fun i : K ↦ Qsf.X (Sum.inl i)) (fun j : K ↦ Qsf.X (Sum.inr j)) =
      (Qsf.X : K ⊕ K → Qsf (K ⊕ K)) := by
    ext x
    cases x <;> rfl
  simp [helim]

/-- Setting the initial mutable variables of the principal coordinate to one gives the
subtraction-free representative of the F-polynomial. -/
theorem eval_one_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    Qsf.eval (Sum.elim (fun _ ↦ 1) Qsf.X) (B.principalPoint w j) = B.principalFPolynomial w j :=
  (rfl)

/-- Evaluating a principal coordinate with mutable coordinates set to one only requires
the values of the principal coefficient variables. -/
@[simp]
theorem eval_principalFPolynomial (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → Q) (w : List K) (j : K) :
    Qsf.eval y (B.principalFPolynomial w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w (fun _ ↦ 1) j := by
  rw [← eval_one_principalPoint, Qsf.map_eval]
  have h : Qsf.eval y ∘ Sum.elim (fun _ : K ↦ 1) Qsf.X = Sum.elim (fun _ ↦ 1) y := by
    rw [Sum.comp_elim]
    simp only [Function.comp_def, map_one, Qsf.eval_X]
  rw [h, eval_principalPoint]

end TauCeti.ExchangeMatrix
