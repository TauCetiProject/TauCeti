/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pythagoras
import TauCeti.Probability.Martingale.Difference.Parseval

/-!
# Hilbert-space differential subordination in `L²`

For two Hilbert-valued martingales, possibly in different spaces, domination of the initial
`L²` seminorm and almost everywhere domination of each jump norm imply domination of the
terminal `L²` seminorm, with constant one. Square integrability is required only for the
terminal value of the dominating path. Relative conditional expectations allow infinite
ambient measures and levels outside `L¹`.

For integer time, the initial comparison concerns the backward values. The two-sided estimate
uses the `L²` limits and Parseval's identity. Real and complex Hilbert spaces are covered by
their underlying real inner products.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.5, pp. 344–347.
* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), pp. 75–94.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti.MartingaleOnCover

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **Differential subordination in `L²`.** If the initial `L²` seminorm of `g` is at most that
of `f` and every jump of `g` through time `n` is almost everywhere no longer than the
corresponding jump of `f`, then `‖g n‖₂ ≤ ‖f n‖₂`. Only `f n` is assumed square integrable. -/
theorem eLpNorm_two_le_of_differential_subordination
    {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → H} {g : ℕ → Ω → K}
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ) {n : ℕ}
    (hf₂ : MemLp (f n) 2 μ) (h₀ : eLpNorm (g 0) 2 μ ≤ eLpNorm (f 0) 2 μ)
    (hsub : ∀ j < n, ∀ᵐ ω ∂μ, ‖g (j + 1) ω - g j ω‖ ≤ ‖f (j + 1) ω - f j ω‖) :
    eLpNorm (g n) 2 μ ≤ eLpNorm (f n) 2 μ := by
  have hfm (k : ℕ) (hk : k ≤ n) := hf.memLp_of_le hk one_le_two hf₂
  have hgm (k : ℕ) (hk : k ≤ n) : MemLp (g k) 2 μ := by
    induction k with
    | zero => exact memLp_iff.2 (h₀.trans_lt (hfm 0 (Nat.zero_le n)).eLpNorm_lt_top)
    | succ k ih =>
      have hd := ((hfm (k + 1) hk).sub (hfm k (by omega))).of_le
        (((hg.stronglyAdapted (k + 1)).mono (ℱ.le _)).aestronglyMeasurable.sub
          ((hg.stronglyAdapted k).mono (ℱ.le _)).aestronglyMeasurable) (hsub k (by omega))
      simpa only [add_sub_cancel] using (ih (by omega)).add hd
  have hle (k : ℕ) (hk : k ≤ n) : eLpNorm (g k) 2 μ ≤ eLpNorm (f k) 2 μ := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      apply (ENNReal.pow_le_pow_left_iff two_ne_zero).1
      rw [(hg.isRelativeCondExp k.le_succ).eLpNorm_sq_eq_add_eLpNorm_sub_sq ℝ (hgm _ hk),
        (hf.isRelativeCondExp k.le_succ).eLpNorm_sq_eq_add_eLpNorm_sub_sq ℝ (hfm _ hk)]
      exact add_le_add (pow_le_pow_left' (ih (by omega)) 2)
        (pow_le_pow_left' (eLpNorm_mono_ae
          (((hg.stronglyAdapted (k + 1)).mono (ℱ.le _)).aestronglyMeasurable.sub
            ((hg.stronglyAdapted k).mono (ℱ.le _)).aestronglyMeasurable)
          (hsub k (by omega))) 2)
  exact hle n le_rfl

/-- **Integer-time differential subordination in `L²`.** For a square-integrable dominating
terminal value and backward `L²` limits, comparison of the backward seminorms and almost everywhere
comparison of all jump norms up to `n` imply comparison of the terminal seminorms. There is no
finite lower cutoff, and the two Hilbert spaces may differ. -/
theorem eLpNorm_two_le_of_differential_subordination_int
    {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → H} {g : ℤ → Ω → K}
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ) {n : ℤ}
    (hf₂ : MemLp (f n) 2 μ) {l : Ω → H} {k : Ω → K}
    (hl : Tendsto (fun j ↦ eLpNorm (f j - l) 2 μ) atBot (𝓝 0))
    (hk : Tendsto (fun j ↦ eLpNorm (g j - k) 2 μ) atBot (𝓝 0))
    (h₀ : eLpNorm k 2 μ ≤ eLpNorm l 2 μ)
    (hsub : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ ≤ ‖f j ω - f (j - 1) ω‖) :
    eLpNorm (g n) 2 μ ≤ eLpNorm (f n) 2 μ := by
  have hfm (j : ℤ) (hj : j ≤ n) := hf.memLp_of_le hj one_le_two hf₂
  obtain ⟨a, han, ha⟩ := ((eventually_le_atBot n).and
    (hl.eventually (eventually_lt_nhds ENNReal.zero_lt_top))).exists
  have hl₂ : MemLp l 2 μ := by
    simpa only [sub_sub_cancel] using (hfm a han).sub (memLp_iff.2 ha)
  have hk₂ : MemLp k 2 μ := memLp_iff.2 (h₀.trans_lt hl₂.eLpNorm_lt_top)
  obtain ⟨a, han, ha⟩ := ((eventually_le_atBot n).and
    (hk.eventually (eventually_lt_nhds ENNReal.zero_lt_top))).exists
  have hga : MemLp (g a) 2 μ := by
    simpa only [sub_add_cancel] using (memLp_iff.2 ha).add hk₂
  have hgm (b : ℤ) (hab : a ≤ b) (hbn : b ≤ n) : MemLp (g b) 2 μ := by
    induction b, hab using Int.leInduction with
    | base => exact hga
    | succ b _ ih =>
      have hd := ((hfm (b + 1) hbn).sub (hfm b (by omega))).of_le
        (((hg.stronglyAdapted (b + 1)).mono (ℱ.le _)).aestronglyMeasurable.sub
          ((hg.stronglyAdapted b).mono (ℱ.le _)).aestronglyMeasurable)
        (by simpa only [add_sub_cancel_right, Pi.sub_apply] using hsub (b + 1) hbn)
      simpa only [add_sub_cancel] using (ih (by omega)).add hd
  apply (ENNReal.pow_le_pow_left_iff two_ne_zero).1
  rw [hg.eLpNorm_sq_eq_add_tsum (hgm n han le_rfl) hk, hf.eLpNorm_sq_eq_add_tsum hf₂ hl]
  refine add_le_add (pow_le_pow_left' h₀ 2) (tsum_le_tsum fun j ↦ ?_)
  split_ifs with hj
  · exact pow_le_pow_left' (eLpNorm_mono_ae
      (((hg.stronglyAdapted j).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hg.stronglyAdapted (j - 1)).mono (ℱ.le _)).aestronglyMeasurable) (hsub j hj)) 2
  · exact le_rfl

end TauCeti.MartingaleOnCover
