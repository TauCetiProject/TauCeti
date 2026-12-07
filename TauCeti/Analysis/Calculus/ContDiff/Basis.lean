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

A `C^k` map `f` into a finite-dimensional normed space over a complete field `𝕜` is a finite sum
`∑ α_l • e_l` of fixed vectors `e_l` with `C^k` coefficients `α_l` (`ContDiff.exists_sum_smul_eq`):
the coordinates of `f` in a basis are `C^k`, since the coordinate map of a basis is a continuous
linear equivalence. This is how a smooth family of matrices, such as the action of a group on the
fibres of a vector bundle read in trivializations, separates into scalar smooth coefficients and
fixed matrices.
-/

public section

open scoped ContDiff

/-- **Coordinates of a `C^k` map in a basis.** A `C^k` map into a finite-dimensional normed space
over a complete field `𝕜` is a finite sum `∑ α_l • e_l` of fixed vectors `e_l` with `C^k`
coefficients `α_l` in `𝕜`. -/
theorem ContDiff.exists_sum_smul_eq {𝕜 X F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] {k : WithTop ℕ∞} {f : X → F} (hf : ContDiff 𝕜 k f) :
    ∃ (d : ℕ) (e : Fin d → F) (α : Fin d → X → 𝕜),
      (∀ l, ContDiff 𝕜 k (α l)) ∧ ∀ x, ∑ l, α l x • e l = f x := by
  set b := Module.finBasis 𝕜 F
  exact ⟨_, b, fun l x ↦ b.equivFunL (f x) l,
    fun l ↦ contDiff_pi.1 (b.equivFunL.contDiff.comp hf) l, fun x ↦ b.sum_equivFun (f x)⟩
