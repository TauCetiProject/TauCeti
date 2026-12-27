/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Positivity

/-!
# Jensen's inequality over a semifield

Mathlib proves `Convex.sum_mem` and Jensen's inequality `ConvexOn.map_sum_le` for modules over a
linearly ordered field. The nonnegative reals only form a semifield, so these results do not apply
to functions with values in `ℝ≥0∞`, which are convex over `ℝ≥0`. We prove both over a linearly
ordered semifield, for modules that need not have subtraction.

## Main results

* `Convex.sum_mem_of_semifield`: a convex set contains the convex combinations of its points.
* `ConvexOn.map_sum_le_of_semifield`: Jensen's inequality for finite sums.

## References

* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/MeasureTheory/Integral/LintegralJensen.lean`.
-/

public section

variable {𝕜 E β ι : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] {s : Set E} {t : Finset ι} {w : ι → 𝕜} {p : ι → E}

/-- A convex set over a linearly ordered semifield contains every finite convex combination of its
points. -/
theorem Convex.sum_mem_of_semifield (hs : Convex 𝕜 s) (h₀ : ∀ i ∈ t, 0 ≤ w i)
    (h₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) : ∑ i ∈ t, w i • p i ∈ s := by
  induction t using Finset.cons_induction generalizing w with
  | empty => simp at h₁
  | cons a t ha ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h₀ hp
    rw [Finset.sum_cons] at h₁ ⊢
    rcases (Finset.sum_nonneg h₀.2).eq_or_lt with hW | hW
    · -- The remaining weights vanish, and the sum is the point `p a`.
      have hz := (Finset.sum_eq_zero_iff_of_nonneg h₀.2).1 hW.symm
      rw [← hW, add_zero] at h₁
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_smul], h₁, one_smul, add_zero]
      exact hp.1
    -- Otherwise normalize the remaining weights by their sum `W`.
    set W := ∑ i ∈ t, w i
    have hmem := ih (w := fun i ↦ W⁻¹ * w i)
      (fun i hi ↦ mul_nonneg (inv_nonneg.2 hW.le) (h₀.2 i hi))
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne']) hp.2
    have hsum : ∑ i ∈ t, w i • p i = W • ∑ i ∈ t, (W⁻¹ * w i) • p i := by
      simp only [Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hW.ne']
    rw [hsum]
    exact hs hp.1 hmem h₀.1 hW.le h₁

/-- **Jensen's inequality** for finite sums over a linearly ordered semifield. Over a field this is
Mathlib's `ConvexOn.map_sum_le`. -/
theorem ConvexOn.map_sum_le_of_semifield [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {f : E → β} (hf : ConvexOn 𝕜 s f) (h₀ : ∀ i ∈ t, 0 ≤ w i)
    (h₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i • f (p i) := by
  have h := (hf.convex_epigraph.sum_mem_of_semifield h₀ h₁
    (p := fun i ↦ (p i, f (p i))) fun i hi ↦ ⟨hp i hi, le_rfl⟩).2
  simpa only [Prod.smul_mk, Prod.fst_sum, Prod.snd_sum] using h
