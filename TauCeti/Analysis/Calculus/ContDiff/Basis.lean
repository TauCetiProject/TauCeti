/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinates of `C^k` maps in a basis

A `C^k` map `f` into a finite-dimensional real normed space is a finite sum `∑ α_l • e_l` of fixed
vectors `e_l` with `C^k` real coefficients `α_l` (`ContDiff.exists_sum_smul_eq`): the coordinates
of `f` in a basis are `C^k`, since the coordinate map of a basis is a continuous linear
equivalence. This is how a smooth family of matrices, such as the action of a group on the fibres
of a vector bundle read in trivializations, separates into scalar smooth coefficients and fixed
matrices.
-/

public section

open scoped ContDiff

/-- **Coordinates of a `C^k` map in a basis.** A `C^k` map into a finite-dimensional real normed
space is a finite sum `∑ α_l • e_l` of fixed vectors `e_l` with `C^k` real coefficients `α_l`. -/
theorem ContDiff.exists_sum_smul_eq {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : WithTop ℕ∞}
    {f : X → F} (hf : ContDiff ℝ k f) :
    ∃ (d : ℕ) (e : Fin d → F) (α : Fin d → X → ℝ),
      (∀ l, ContDiff ℝ k (α l)) ∧ ∀ x, ∑ l, α l x • e l = f x := by
  set b := Module.finBasis ℝ F
  exact ⟨_, b, fun l x ↦ b.equivFunL (f x) l,
    fun l ↦ contDiff_pi.1 (b.equivFunL.contDiff.comp hf) l, fun x ↦ b.sum_equivFun (f x)⟩
