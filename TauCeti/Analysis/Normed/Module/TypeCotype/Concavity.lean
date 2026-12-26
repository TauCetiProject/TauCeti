/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Lattice
public import TauCeti.Analysis.Normed.Order.Lattice.Power.SimpleFunc
import TauCeti.Analysis.Normed.Order.Lattice.Basic

/-!
# Lattice concavity for simple functions

If a real Banach lattice has cotype `q` with constant `C`, then for `r > q` the Bochner norm of
an `L^r` simple function is controlled by the norm of its lattice power mean. On disjoint
finite-measure cells use the values weighted by the `r`-th roots of the cell masses. For a
simple function given as an `L^r` class, it suffices to bound the integrals against the scalar
`L^{r'}` unit ball in the lattice order.

For `r ≥ 2q`, the multiplier is at most `3C`. This uniform estimate lets one use the lattice
moment of a sign sum at `2q` to bound its Bochner moment, as in the Khintchine–Maurey inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Corollary 7.2.13 and Theorem 7.2.15, pp. 86–88.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal

variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] [PosSMulMono ℝ E]
  [CompleteSpace E] {μ : Measure α} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {q r : ℝ} {C : ℝ≥0} {u : E}

namespace TauCeti.LatticePower

/-- At every exponent at least twice the cotype exponent, the lattice concavity constant
is at most three times the cotype constant. -/
theorem norm_toLp_le_three_mul_of_cot_le {x : ι → E} (h : LatticePower (.ofReal r) x u)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hC : TypeCotype.cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖WithLp.toLp (.ofReal r) x‖ ≤ 3 * C * ‖u‖ := by
  refine (h.norm_toLp_le_of_cot_le hν hq (by linarith) hC).trans ?_
  rw [mul_right_comm _ (C : ℝ)]
  gcongr
  exact rpow_mul_lorentzEmbeddingConstant_le_three hq hr

/-- **Lattice concavity on disjoint cells.** Weighting each value by the `r`-th root of its
cell mass gives the lattice power sum controlling the norm of the simple function. -/
theorem norm_sum_indicatorConstLp_le_of_cot_le {A : ι → Set α} {x : ι → E}
    (h : LatticePower (.ofReal r) (fun i ↦ μ.real (A i) ^ r⁻¹ • x i) u)
    (hA : ∀ i, MeasurableSet (A i)) (hμ : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q)
    (hqr : q < r) (hC : TypeCotype.cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖∑ i, indicatorConstLp (.ofReal r) (hA i) (hμ i) (x i)‖ ≤
      q ^ (1 / q) * C * lorentzEmbeddingConstant q r * ‖u‖ := by
  have hr := zero_lt_one.trans (hq.trans_lt hqr)
  rw [← norm_toLp_smul_eq_norm_sum_indicatorConstLp (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hA hμ hd (c := fun i ↦ μ.real (A i) ^ r⁻¹)
    (fun i ↦ by rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal hr.le])]
  exact h.norm_toLp_le_of_cot_le hν hq hqr hC

end TauCeti.LatticePower

namespace MeasureTheory.Lp.simpleFunc

/-- **Lattice concavity for simple functions.** Any order upper bound `u` for the integrals of
`f` against the conjugate unit ball controls the Bochner norm. One can take the least such
bound from `MeasureTheory.Lp.simpleFunc.exists_isLUB_integral_smul`. -/
theorem norm_le_of_integral_smul_le_of_cot_le (f : Lp.simpleFunc E (.ofReal r) μ)
    (hu : ∀ g : Lp ℝ (ENNReal.ofReal r).conjExponent μ, ‖g‖ ≤ 1 →
      ∫ a, g a • (f : Lp E (.ofReal r) μ) a ∂μ ≤ u)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : TypeCotype.cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖(f : Lp E (.ofReal r) μ)‖ ≤ q ^ (1 / q) * C * lorentzEmbeddingConstant q r * ‖u‖ := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr (hq.trans hqr.le)⟩
  obtain ⟨v, hv⟩ := exists_isLUB_integral_smul f ENNReal.ofReal_ne_top
  have hvu : v ≤ u := hv.2 (Set.forall_mem_image.mpr hu)
  obtain ⟨hμ, hd, hf⟩ := exists_eq_sum_indicatorConstLp_fiber ENNReal.ofReal_ne_top
    (toSimpleFunc_eq_toFun f).symm
  rw [hf, ← latticePower_iff_isLUB_integral_smul_sum_indicatorConstLp
    ENNReal.ofReal_ne_top _ hμ hd, ENNReal.toReal_ofReal (by linarith)] at hv
  rw [hf]
  refine (hv.norm_sum_indicatorConstLp_le_of_cot_le _ hμ hd hν hq hqr hC).trans ?_
  have hL := lorentzEmbeddingConstant_pos (zero_lt_one.trans_le hq) hqr (hq.trans_lt hqr)
  exact mul_le_mul_of_nonneg_left (norm_le_norm_of_le_of_nonneg hvu hv.nonneg) (by positivity)

end MeasureTheory.Lp.simpleFunc
