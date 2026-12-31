/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.FDeriv.Slab

/-!
# `C¹` on a closed slab: a one-sided example

On `ℝ × ℝ¹`, `u(t, x) = t² / 2 + x₀` for `t ∈ [0, 1]` and `u(t, x) = 0` otherwise. It is
discontinuous across `t = 0` and `t = 1`, yet `u(t, x) = u(0, x) + ∫₀ᵗ s ds` and `∂₀ u = 1` for
`t ∈ [0, 1]`, so `TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral` makes it `C¹` on the closed
slab `[0, 1] × ℝ¹`: only the values for `t ∈ [0, 1]` matter.
-/

open Function Set

example : ContDiffOn ℝ 1
    (uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦
      if t ∈ Icc 0 1 then t ^ 2 / 2 + x 0 else 0)
    (Icc 0 1 ×ˢ univ) := by
  refine TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral (g := fun s _ ↦ s)
    (w := fun _ _ _ ↦ 1) (fun t ht x ↦ ?_) (fun t ht x i ↦ ?_)
    (by fun_prop) fun _ ↦ continuousOn_const
  · simp [ht, integral_id, add_comm]
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [ht] using (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
