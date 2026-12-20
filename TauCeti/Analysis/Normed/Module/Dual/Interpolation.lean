/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Continuous functionals with prescribed values

Let `v i` be a family of vectors of a normed space, indexed by an arbitrary type, and let `c i` be
scalars. A continuous linear functional of norm at most `M` with the value `c i` at every `v i`
exists if and only if `‖∑ aᵢ cᵢ‖ ≤ M ‖∑ aᵢ vᵢ‖` for every finite linear combination
(`TauCeti.exists_strongDual_norm_le_and_forall_apply_eq_iff`). The dual problem, a vector with
prescribed values under finitely many functionals, is Helly's lemma, in
`TauCeti.Analysis.Normed.Module.Dual.Helly`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2011, §1.1 (the Hahn–Banach theorem).
-/

public section

open Finsupp

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Functionals with prescribed values.** For vectors `v i` of a normed space, scalars `c i` and
`0 ≤ M`, some continuous linear functional `φ` with `‖φ‖ ≤ M` satisfies `φ (v i) = c i` for every
`i` if and only if `‖∑ i, a i * c i‖ ≤ M * ‖∑ i, a i • v i‖` for all finitely supported scalars
`a`. The index type is arbitrary. -/
theorem exists_strongDual_norm_le_and_forall_apply_eq_iff (v : ι → E) (c : ι → 𝕜) {M : ℝ}
    (hM : 0 ≤ M) :
    (∃ φ : StrongDual 𝕜 E, ‖φ‖ ≤ M ∧ ∀ i, φ (v i) = c i) ↔
      ∀ a : ι →₀ 𝕜, ‖linearCombination 𝕜 c a‖ ≤ M * ‖linearCombination 𝕜 v a‖ := by
  refine ⟨fun ⟨φ, hφ, hv⟩ a ↦ ?_, fun h ↦ ?_⟩
  · have : φ (linearCombination 𝕜 v a) = linearCombination 𝕜 c a := by
      simp [linearCombination_apply, Finsupp.sum, hv]
    rw [← this]
    exact φ.le_of_opNorm_le hφ _
  · -- The prescribed values define a functional of norm at most `M` on the span of the `v i`,
    -- which Hahn–Banach extends.
    let L := linearCombination 𝕜 v
    let l := linearCombination 𝕜 c
    have hker : LinearMap.ker L ≤ LinearMap.ker l := fun a ha ↦ by
      have := h a
      rw [LinearMap.mem_ker.1 ha, norm_zero, mul_zero, norm_le_zero_iff] at this
      exact this
    let ψ : LinearMap.range L →ₗ[𝕜] 𝕜 :=
      (LinearMap.ker L).liftQ l hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap
    have hψ : ∀ a, ψ ⟨L a, LinearMap.mem_range_self L a⟩ = l a := fun a ↦ by
      simp [ψ, LinearMap.quotKerEquivRange_symm_apply_image]
    have hψM : ∀ w, ‖ψ w‖ ≤ M * ‖w‖ := by
      rintro ⟨_, a, rfl⟩
      rw [hψ]
      exact h a
    obtain ⟨φ, hφ, hφn⟩ := exists_extension_norm_eq (LinearMap.range L) (ψ.mkContinuous M hψM)
    refine ⟨φ, hφn.trans_le (ψ.mkContinuous_norm_le hM hψM), fun i ↦ ?_⟩
    have hi := hφ ⟨L (single i 1), LinearMap.mem_range_self L _⟩
    rw [LinearMap.mkContinuous_apply, hψ] at hi
    simpa [L, l] using hi

end TauCeti
