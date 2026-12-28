/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum

/-!
# Lower bounds for multiplication from finite-level boundary points

Suppose a function and an equation are approximated simultaneously from norm-preserving
charts. A boundary point on each chart detects the norm of the approximating function and
bounds the equation away from zero. The same lower bound for multiplication holds in the
limit. It requires no point attaining a supremum on the limiting space.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.4 and Remark II.1.5 (the application to untilt divisors).
-/

public section

namespace TauCeti

/-- A lower bound on boundary points passes to a limit of pairs of elements. The first
coordinate approximates the multiplier, the second the function. At finite level it suffices
to find a single point for each function, and the point may vary with the function. -/
theorem Spectrum.mul_norm_le_norm_mul_of_mem_closure
    {A : Type*} [SeminormedRing A] {ι : Type*} {B : ι → Type*} [∀ i, SeminormedRing (B i)]
    (f : ∀ i, B i →+* A) (hf : ∀ i b, ‖f i b‖ = ‖b‖) (z : ∀ i, B i)
    {c : ℝ} (h : ∀ i b, ∃ v : Spectrum (B i), c ≤ v (z i) ∧ v b = ‖b‖)
    {ξ a : A} (ha : (ξ, a) ∈ closure (⋃ i, Set.range fun b ↦ (f i (z i), f i b))) :
    c * ‖a‖ ≤ ‖ξ * a‖ := by
  let S := {p : A × A | c * ‖p.2‖ ≤ ‖p.1 * p.2‖}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hS ha
  refine Set.iUnion_subset fun i ↦ ?_
  rintro _ ⟨b, rfl⟩
  simp only [S, Set.mem_ofPred_eq]
  rw [← map_mul, hf, hf]
  obtain ⟨v, hz, hb⟩ := h i b
  calc
    c * ‖b‖ ≤ v (z i) * ‖b‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = v (z i * b) := by rw [map_mul, hb]
    _ ≤ _ := v.apply_le_norm _

end TauCeti
