/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Orthogonal geometry: inner products of linear combinations

`TauCeti.inner_sum_smul_sum_smul` expands the inner product of two finite linear combinations
using `sum_inner` and `inner_sum`. `TauCeti.inner_linearCombination_linearCombination` gives the
corresponding expansion for `Finsupp.linearCombination`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The inner product of two finite linear combinations is a double sum of pairwise inner
products, with the left coefficients conjugated by `star`. -/
theorem inner_sum_smul_sum_smul (φ : ι → E) (ψ : κ → E) (s : Finset ι) (t : Finset κ)
    (a : ι → 𝕜) (b : κ → 𝕜) :
    ⟪∑ i ∈ s, a i • φ i, ∑ j ∈ t, b j • ψ j⟫_𝕜 =
      ∑ i ∈ s, ∑ j ∈ t, star (a i) * b j * ⟪φ i, ψ j⟫_𝕜 := by
  calc
    ⟪∑ i ∈ s, a i • φ i, ∑ j ∈ t, b j • ψ j⟫_𝕜 =
        ∑ i ∈ s, ∑ j ∈ t, ⟪a i • φ i, b j • ψ j⟫_𝕜 := by
      rw [sum_inner]
      simp only [inner_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_smul_right, inner_smul_left, starRingEnd_apply]
      ac_rfl

/-- The inner product of two `Finsupp.linearCombination`s is a double sum over the coefficient
supports, with the left coefficients conjugated by `star`. -/
theorem inner_linearCombination_linearCombination (φ : ι → E) (ψ : κ → E)
    (a : ι →₀ 𝕜) (b : κ →₀ 𝕜) :
    ⟪Finsupp.linearCombination 𝕜 φ a, Finsupp.linearCombination 𝕜 ψ b⟫_𝕜 =
      a.sum (fun i α ↦ b.sum fun j β ↦ star α * β * ⟪φ i, ψ j⟫_𝕜) := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
    inner_sum_smul_sum_smul φ ψ a.support b.support a b

end TauCeti
