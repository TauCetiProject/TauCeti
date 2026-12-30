/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Iterated directional derivatives along scaled directions

The iterated directional derivative `TauCeti.iteratedFDerivAlong` of a sufficiently smooth map is
homogeneous in each of its directions: scaling the directions `vᵢ` by scalars `cᵢ` multiplies the
derivative by the product of the `cᵢ` (`TauCeti.iteratedFDerivAlong_map_smul`). With the chain rule
for a linear change of variables (`TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt`) this computes
the derivatives of a map precomposed with a dilation of some of its variables.
-/

public section

open scoped ContDiff

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}

/-- Scaling the directions `vᵢ` of an iterated directional derivative by scalars `cᵢ` multiplies it
by the product of the `cᵢ`. -/
theorem iteratedFDerivAlong_map_smul {ι : Type*} {f : E → F} (hf : ContDiff 𝕜 n f) (c : ι → 𝕜)
    (v : ι → E) (l : List ι) (hl : l.length ≤ n) :
    iteratedFDerivAlong 𝕜 (l.map fun i ↦ c i • v i) f =
      (l.map c).prod • iteratedFDerivAlong 𝕜 (l.map v) f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hlt : ((l.map v).length : ℕ∞ω) < n := by
      rw [List.length_map]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hl
    funext x
    rw [List.length_map] at hlt
    rw [List.map_cons, iteratedFDerivAlong_cons_apply, ih hlt.le,
      fderiv_const_smul (hf.differentiable_iteratedFDerivAlong _ (by simpa using hlt) x)]
    simp [iteratedFDerivAlong_cons_apply, smul_smul]

end TauCeti
