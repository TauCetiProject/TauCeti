/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-time endpoint coordinates for the reduced Euler equation

In square-root backward time the initial velocity is `2Z`. The endpoint in a spatial chart
collapses at time zero, but the displacement divided by the square-root time extends smoothly.
Together with the time variable, the normalized endpoint has a local inverse at time zero.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averaged velocity of a reduced phase curve on the square-root time interval from `0` to
`s`. For a phase solution this is its normalized coordinate endpoint displacement. -/
def reducedEndpointDisplacement (β : E → ℝ → E × E) (Z : E) (s : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, (β Z (t * s)).2

/-- Evaluate the normalized displacement as the average of the phase velocity. -/
theorem reducedEndpointDisplacement_def (β : E → ℝ → E × E) (Z : E) (s : ℝ) :
    reducedEndpointDisplacement β Z s = ∫ t in (0 : ℝ)..1, (β Z (t * s)).2 := by
  unfold reducedEndpointDisplacement
  rfl

/-- At zero time the normalized displacement is the initial phase velocity. -/
@[simp] theorem reducedEndpointDisplacement_zero [CompleteSpace E] (β : E → ℝ → E × E) (Z : E) :
    reducedEndpointDisplacement β Z 0 = (β Z 0).2 := by
  simp [reducedEndpointDisplacement]

/-- If the velocity is constant, the normalized displacement is that velocity at every time. -/
theorem reducedEndpointDisplacement_eq_of_const_velocity [CompleteSpace E] {β : E → ℝ → E × E}
    {Z v : E} {s : ℝ} (hv : ∀ t ∈ uIcc 0 s, (β Z t).2 = v) :
    reducedEndpointDisplacement β Z s = v := by
  rw [reducedEndpointDisplacement_def, intervalIntegral.integral_congr
    (g := fun _ ↦ v) (fun t ht ↦ hv _ ?_)]
  · simp
  · exact (convex_uIcc (𝕜 := ℝ) 0 s).smul_mem_of_zero_mem
      left_mem_uIcc right_mem_uIcc (uIcc_of_le (α := ℝ) zero_le_one ▸ ht)

/-- The normalized displacement is as smooth as the phase family, including at zero time. -/
theorem contDiffOn_reducedEndpointDisplacement {β : E → ℝ → E × E} {W : Set E}
    {a b : ℝ} {n : ℕ∞} (hW : IsOpen W) (h0 : 0 ∈ Ioo a b)
    (hβ : ContDiffOn ℝ n (fun p : E × ℝ ↦ (β p.1 p.2).2) (W ×ˢ Ioo a b)) :
    ContDiffOn ℝ n (fun p : E × ℝ ↦ reducedEndpointDisplacement β p.1 p.2) (W ×ˢ Ioo a b) := by
  apply ContDiffOn.parametric_intervalIntegral (hW.prod isOpen_Ioo)
  refine hβ.comp
    (by fun_prop : ContDiff ℝ n (fun q : (E × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2))).contDiffOn ?_
  intro q hq
  have hr : q.2 ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hq.2
  exact ⟨hq.1.1, by simpa only [smul_eq_mul] using
    (convex_Ioo a b).smul_mem_of_zero_mem h0 hq.1.2 hr⟩

/-- Along a phase whose first derivative is its velocity, the actual displacement is the
square-root time times the normalized displacement. The identity includes zero time. -/
theorem smul_reducedEndpointDisplacement [CompleteSpace E] {β : E → ℝ → E × E} {Z : E}
    {s : ℝ} (hint : IntervalIntegrable (fun r ↦ (β Z r).2) volume 0 s)
    (hpos : ∀ r ∈ uIcc 0 s, HasDerivAt (fun t ↦ (β Z t).1) (β Z r).2 r) :
    s • reducedEndpointDisplacement β Z s = (β Z s).1 - (β Z 0).1 := by
  rw [reducedEndpointDisplacement_def,
    intervalIntegral.smul_integral_comp_mul_right (fun r ↦ (β Z r).2) s, zero_mul, one_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hpos hint

/-- At nonzero time the normalized displacement is the coordinate difference divided by time. -/
theorem reducedEndpointDisplacement_eq_inv_smul_sub [CompleteSpace E]
    {β : E → ℝ → E × E} {Z : E} {s : ℝ} (hne : s ≠ 0)
    (hint : IntervalIntegrable (fun r ↦ (β Z r).2) volume 0 s)
    (hpos : ∀ r ∈ uIcc 0 s, HasDerivAt (fun t ↦ (β Z t).1) (β Z r).2 r) :
    reducedEndpointDisplacement β Z s = s⁻¹ • ((β Z s).1 - (β Z 0).1) := by
  rw [← smul_reducedEndpointDisplacement hint hpos, inv_smul_smul₀ hne]

end TauCeti.Manifold
