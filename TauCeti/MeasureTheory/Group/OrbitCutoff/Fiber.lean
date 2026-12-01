/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Topology.Algebra.InfiniteSum.Fiber
public import Mathlib.Analysis.Complex.Basic

/-!
# Change of cutoff in fiber sums

Translating a fiber changes the cutoff in each integral. When its pullback is still an
orbit cutoff on the kernel times the integration space, the change disappears after summing.
This is the cutoff change used in `New.Filling.amplitudeSum_mul_mul_inv` in
`New/Spanning/Unfolding/AmplitudeSums.lean` of lsernau/grh-lean at revision `72fead1`.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

/-- Suppose translating the kernel by `a` and changing variables by `e` multiplies the kernel
function `k` by `r`. If the original and pulled-back weights are orbit cutoffs on `f.ker × X`
and `k` is invariant there, the sum of weighted integrals on the fiber through `a` is `r`
times the sum on the kernel. This does not require the two cutoffs to agree pointwise. -/
theorem MonoidHom.tsum_fiber_integral_eq_mul_tsum_ker {G R X H : Type*} [Group G] [MulOneClass R]
    (f : G →* R) {a : G} {s : R} (ha : f a = s)
    [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    [MeasurableSpace f.ker] [Countable f.ker]
    [Group H] [MeasurableSpace H] [MeasurableInv H] {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
    [MulAction H (f.ker × X)] [MeasurableSMul₂ H (f.ker × X)]
    [SMulInvariantMeasure H (f.ker × X) ((count : Measure f.ker).prod μ)]
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) (β : G × X → ℝ≥0∞) (k : G × X → ℂ) (r : ℂ)
    (hβ : IsOrbitCutoff ν (fun p : f.ker × X ↦ β (p.1, p.2)))
    (hβ' : IsOrbitCutoff ν (fun p : f.ker × X ↦ β (a * p.1, e p.2)))
    (hk : Measurable (fun p : f.ker × X ↦ k (p.1, p.2)))
    (hinv : ∀ (h : H) (p : f.ker × X), k ((h • p).1, (h • p).2) = k (p.1, p.2))
    (hint : Integrable (fun p : f.ker × X ↦ (β (p.1, p.2)).toReal • k (p.1, p.2))
      ((count : Measure f.ker).prod μ))
    (hmove : ∀ (t : f.ker) x, k (a * t, e x) = r * k (t, x)) :
    ∑' t : {t // f t = s}, ∫ x, (β (t, x)).toReal • k (t, x) ∂μ =
      r * ∑' t : f.ker, ∫ x, (β (t, x)).toReal • k (t, x) ∂μ := by
  have hint' := (hβ'.integrable_cutoffMeasure_iff hk hinv).mp
    ((hβ.integrable_cutoffMeasure_iff hk hinv).mpr hint)
  have hcut : (∑' t : f.ker, ∫ x, (β (a * t, e x)).toReal • k (t, x) ∂μ) =
      ∑' t : f.ker, ∫ x, (β (t, x)).toReal • k (t, x) ∂μ := by
    rw [← integral_count_eq_tsum hint'.integral_prod_left, ← integral_prod _ hint',
      ← integral_count_eq_tsum hint.integral_prod_left, ← integral_prod _ hint,
      ← hβ'.integral_cutoffMeasure hk hinv, hβ.integral_cutoffMeasure hk hinv]
  calc
    _ = r * ∑' t : f.ker, ∫ x, (β (a * t, e x)).toReal • k (t, x) ∂μ := by
      refine f.tsum_fiber_eq_mul_tsum_ker ha (fun t ↦ ∫ x, (β (t, x)).toReal • k (t, x) ∂μ)
        (fun t ↦ ∫ x, (β (a * t, e x)).toReal • k (t, x) ∂μ) r fun t ↦ ?_
      rw [← he.integral_comp e.measurableEmbedding]
      simp only [hmove, ← smul_eq_mul r, smul_comm (M := ℝ), integral_smul]
    _ = _ := congrArg (r * ·) hcut
