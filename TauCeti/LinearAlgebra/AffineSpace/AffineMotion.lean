/-
Copyright (c) 2026 Guu Jincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guu Jincheng
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Ring

/-!
# Coincidence times of two actual affine paths

The paths are the native affine `lineMap`s of their endpoints. A coordinate difference
polynomial detects their equality, and one unequal sample rules out permanent coincidence.
The coordinate index type need not be finite. These results do not assert genericity of a
family of diagrams or completeness of its projection events.
-/

public section

namespace AffineMap

variable {ι R : Type*} [CommRing R]

/-- The difference of one coordinate of two actual affine paths, as a polynomial in time. -/
noncomputable def lineMapCoordinateDifferencePolynomial
    (a₀ a₁ b₀ b₁ : ι → R) (i : ι) : Polynomial R :=
  Polynomial.C (a₀ i - b₀ i) +
    Polynomial.C ((a₁ i - a₀ i) - (b₁ i - b₀ i)) * Polynomial.X

/-- Evaluation of the polynomial is the difference of the actual native affine paths. -/
theorem eval_lineMapCoordinateDifferencePolynomial
    (a₀ a₁ b₀ b₁ : ι → R) (i : ι) (t : R) :
    (lineMapCoordinateDifferencePolynomial a₀ a₁ b₀ b₁ i).eval t =
      lineMap a₀ a₁ t i - lineMap b₀ b₁ t i := by
  simp only [lineMapCoordinateDifferencePolynomial, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [IsDomain R]

/-- One unequal sample of two actual affine paths implies finitely many coincidence times. -/
theorem finite_lineMap_coincidence_times (a₀ a₁ b₀ b₁ : ι → R)
    (h : ∃ t : R, lineMap a₀ a₁ t ≠ lineMap b₀ b₁ t) :
    Set.Finite {t : R | lineMap a₀ a₁ t = lineMap b₀ b₁ t} := by
  classical
  obtain ⟨t₀, hne⟩ := h
  have hcoord : ∃ i, lineMap a₀ a₁ t₀ i ≠ lineMap b₀ b₁ t₀ i := by
    by_contra hi
    apply hne
    funext i
    by_contra hni
    exact hi ⟨i, hni⟩
  obtain ⟨i, hi⟩ := hcoord
  have heval : (lineMapCoordinateDifferencePolynomial a₀ a₁ b₀ b₁ i).eval t₀ ≠ 0 := by
    rw [eval_lineMapCoordinateDifferencePolynomial]
    exact sub_ne_zero.mpr hi
  have hp : lineMapCoordinateDifferencePolynomial a₀ a₁ b₀ b₁ i ≠ 0 := by
    intro hp
    apply heval
    rw [hp, Polynomial.eval_zero]
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro t ht
  change (lineMapCoordinateDifferencePolynomial a₀ a₁ b₀ b₁ i).eval t = 0
  rw [eval_lineMapCoordinateDifferencePolynomial]
  exact sub_eq_zero.mpr (congrFun ht i)

end AffineMap
