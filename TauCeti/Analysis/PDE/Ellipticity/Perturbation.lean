/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm

/-!
# Coefficient fields frozen off a set

Coefficients in perturbative regularity estimates are often only known to be close to an elliptic
matrix `A` on a set `s`, and are frozen at `A` off it: the field `s.piecewise a (fun _ => A)` stays
within `δ` of `A` everywhere, in operator norm of the bilinear forms
(`TauCeti.PDE.norm_matrixBilinearForm_piecewise_sub_le`).
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {X n : Type*} [Fintype n] {a : X → Matrix n n ℝ}

/-- **A coefficient field frozen off a set.** Replacing a coefficient field `a` by a matrix `A` off
a set `s` keeps its bilinear forms within `δ ≥ 0` of that of `A` everywhere, as soon as they are
within `δ` on `s`. -/
lemma norm_matrixBilinearForm_piecewise_sub_le {s : Set X} [DecidablePred (· ∈ s)]
    {A : Matrix n n ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) (x : X) :
    ‖matrixBilinearForm (s.piecewise a (fun _ => A) x) - matrixBilinearForm A‖ ≤ δ := by
  by_cases hx : x ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact ha x hx
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ hδ fun η ξ => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, sub_self, zero_apply, norm_zero]
    positivity

end PDE

end TauCeti
