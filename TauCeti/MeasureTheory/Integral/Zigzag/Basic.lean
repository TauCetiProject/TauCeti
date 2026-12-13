/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc

/-!
# Jensen's inequality for zigzag-concave functions of simple increments

For a mean-zero simple random vector `d` on a finite measure space, zigzag concavity gives
`∫ U (x + d) (y + c • d) ≤ μ.real univ * U x y` whenever `‖c‖ = 1`. For a probability measure,
the right-hand side is `U x y`. The increment can have arbitrary atom masses.
No continuity or measurability of `U` is assumed: its composition with a simple
increment is itself simple. This is the one-step integral inequality used to telescope
Burkholder certificates along simple martingales and their sign transforms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 329–332.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped BigOperators

variable {𝕂 E Ω : Type*} [NormedField 𝕂] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕂 E] [CompleteSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {U : E → E → ℝ}

/-- The integral of a zigzag-concave function after a simple mean-zero increment and its scalar
sign transform is bounded by the total mass times its initial value. No regularity of `U` is
required, and the finite measure may be zero. -/
theorem ZigzagConcave.integral_simpleFunc_le (hU : ZigzagConcave 𝕂 U) (d : SimpleFunc Ω E)
    (hd : ∫ ω, d ω ∂μ = 0) (x y : E) {c : 𝕂} (hc : ‖c‖ = 1) :
    ∫ ω, U (x + d ω) (y + c • d ω) ∂μ ≤ μ.real univ * U x y := by
  classical
  by_cases hμ : μ = 0
  · simp [hμ]
  have : NeZero μ := ⟨hμ⟩
  let w : E → ℝ := fun z ↦ μ.real (d ⁻¹' {z})
  have hw₁ : ∑ z ∈ d.range, w z = μ.real univ := by
    simpa only [w, SimpleFunc.coe_range, preimage_range] using
      sum_measureReal_preimage_singleton (μ := μ) d.range (fun z _ ↦ d.measurableSet_fiber z)
  have hz : ∑ z ∈ d.range, w z • z = 0 := by
    rwa [d.integral_eq_sum d.integrable_of_isFiniteMeasure] at hd
  have hsum : (μ.real univ)⁻¹ * (∑ z ∈ d.range, w z * U (x + z) (y + c • z)) ≤ U x y := by
    simpa only [Finset.centerMass, id_eq, Function.comp_apply, hw₁, hz, smul_zero,
      add_zero, smul_eq_mul] using
      (hU.concaveOn x y hc).le_map_centerMass (t := d.range) (w := w) (p := id)
        (fun _ _ ↦ measureReal_nonneg) (hw₁.symm ▸ measureReal_univ_pos) (fun _ _ ↦ mem_univ _)
  rw [d.integral_comp_eq_sum (fun z ↦ U (x + z) (y + c • z))]
  simpa only [smul_eq_mul] using (inv_mul_le_iff₀ (measureReal_univ_pos (μ := μ))).mp hsum

end TauCeti
