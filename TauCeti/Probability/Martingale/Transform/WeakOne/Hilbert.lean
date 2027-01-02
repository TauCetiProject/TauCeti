/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Martingale.SecondMoment

/-!
# The weak `(2, 2)` bound for transforms of Hilbert-valued martingales

Let `M` be a martingale with values in a Hilbert space, `B` a continuous bilinear map into an inner
product space and `v` heights known at the start of each step of a grid `τ` and bounded by `c`. This
file bounds the transform of `M` in the weak `L²` space by the terminal value:

`‖∑_{i < n} B (v i) (M (τ (i + 1)) - M (τ i))‖_{2, ∞} ≤ ‖B‖ c ‖M (τ n)‖₂`.

This is the form of the `L²` estimate `MeasureTheory.Martingale.eLpNorm_sum_bilin_sub_le` which the
weak `(1, 1)` bound `MeasureTheory.Martingale.eLorentzNorm_transform_le` takes as its hypothesis.

## Main result

* `MeasureTheory.Martingale.eLorentzNorm_sum_bilin_sub_le`: the weak `(2, 2)` bound.

## References

* D. L. Burkholder, *Martingale transforms*, Ann. Math. Statist. 37 (1966), 1494–1504.
-/

public section

open Finset MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Martingale

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {M : ι → Ω → F} {τ : ℕ → ι} {n : ℕ}

/-- The weak-type `(2, 2)` bound for the transform of a Hilbert-valued martingale along a grid, by
heights known at the start of each step and bounded by `c`, in terms of the terminal value. -/
theorem eLorentzNorm_sum_bilin_sub_le (hM : Martingale M ℱ P) (B : E →L[ℝ] F →L[ℝ] G)
    {v : ℕ → Ω → E} (hτ : MonotoneOn τ (Set.Iic n)) (hn : MemLp (M (τ n)) 2 P)
    (hv : ∀ i < n, AEStronglyMeasurable[ℱ (τ i)] (v i) P) {c : ℝ≥0}
    (hc : ∀ i < n, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ c) :
    eLorentzNorm (fun ω ↦ ∑ i ∈ range n, B (v i ω) (M (τ (i + 1)) ω - M (τ i) ω)) 2 ∞ P ≤
      ‖B‖ₑ * c * eLpNorm (M (τ n)) 2 P := by
  have h0n : τ 0 ≤ τ n := hτ (Set.mem_Iic.2 n.zero_le) Set.self_mem_Iic n.zero_le
  have h0 : MemLp (M (τ 0)) 2 P := hM.memLp_of_le h0n one_le_two hn
  -- the increment from the start of the grid has a smaller `L²` norm than the terminal value
  have hle : eLpNorm (M (τ n) - M (τ 0)) 2 P ≤ eLpNorm (M (τ n)) 2 P := by
    rw [(hn.sub h0).eLpNorm_two_eq_ofReal_sqrt_integral, hn.eLpNorm_two_eq_ofReal_sqrt_integral,
      hM.integral_norm_sq_eq_add h0n hn]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)))
  exact eLorentzNorm_top_le_eLpNorm.trans
    ((hM.eLpNorm_sum_bilin_sub_le B hτ (hn.sub h0) hv hc).trans (mul_le_mul_right hle _))

end MeasureTheory.Martingale
