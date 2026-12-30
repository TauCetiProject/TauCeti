/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Cdf

/-!
# Jumps of the distribution functions of lattice laws

Let `ν` be a law on `ℝ` carried by a lattice `a + d ℤ`. Its distribution function moves by jumps
only, so an interval `(u, v]` contains a point whose mass is at least the mass of the interval
divided by `(v - u) / d + 1`
(`MeasureTheory.Measure.exists_measureReal_Ioc_le_mul_measureReal_singleton`).

If laws `νᵢ`, carried by lattices of spans `dᵢ > 0`, have distribution functions converging to a
function with derivative `p` at `x₀`, it follows that near `x₀` there are atoms of mass at least
`(p - ε) dᵢ`. A function `H` which is continuous from the left misses the distribution function by
half of each jump. Hence no choice of left-continuous functions `Hᵢ` approximates the distribution
functions of the `νᵢ` uniformly with an error below `(p / 2 - ε) dᵢ`
(`ProbabilityTheory.eventually_exists_mul_le_abs_cdf_sub`).

## Main results

* `MeasureTheory.Measure.exists_measureReal_Ioc_le_mul_measureReal_singleton`: a large atom of
  a lattice law in an interval.
* `ProbabilityTheory.exists_lt_abs_cdf_sub_of_lt_measureReal_singleton_div_two`: a function that is
  continuous from the left at an atom misses the distribution function by half of the jump.
* `ProbabilityTheory.eventually_span_lt_of_tendsto_cdf`: the spans of lattice laws are small if the
  limit of their distribution functions has a positive right derivative.
* `ProbabilityTheory.eventually_exists_mul_le_measureReal_singleton`: atoms of lattice laws near a
  point where the limit of the distribution functions has a derivative.
* `ProbabilityTheory.eventually_exists_mul_le_abs_cdf_sub`: the lower bound for the approximation of
  the distribution functions of lattice laws by left-continuous functions.

## References

* C.-G. Esseen, *Fourier analysis of distribution functions. A mathematical study of the
  Laplace–Gaussian law*, Acta Mathematica 77 (1945), 1–125.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

/-- **A large atom of a lattice law.** If a measure on `ℝ` is carried by `a + d ℤ`, with `d > 0`,
then every interval `(u, v]` with `u < v` contains a point such that the mass of the interval is at
most `(v - u) / d + 1` times the mass of the point. Infinite masses count as `0`. -/
theorem MeasureTheory.Measure.exists_measureReal_Ioc_le_mul_measureReal_singleton
    {ν : Measure ℝ} {a d u v : ℝ} (hd : 0 < d) (hν : ν {x | ¬ ∃ j : ℤ, x = a + d * j} = 0)
    (huv : u < v) : ∃ x ∈ Ioc u v, ν.real (Ioc u v) ≤ ((v - u) / d + 1) * ν.real {x} := by
  rcases (measureReal_nonneg (μ := ν) (s := Ioc u v)).eq_or_lt with h0 | h0
  · refine ⟨v, right_mem_Ioc.2 huv, ?_⟩
    rw [← h0]
    have := sub_pos.2 huv
    positivity
  -- The lattice points of the interval are the `a + d j` with `j` in the finite set `s`.
  set s := Finset.Ioc ⌊(u - a) / d⌋ ⌊(v - a) / d⌋
  have hs {j : ℤ} : j ∈ s ↔ a + d * j ∈ Ioc u v := by
    rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hd, le_div_iff₀ hd, mem_Ioc,
      sub_lt_iff_lt_add', le_sub_iff_add_le', mul_comm]
  have hle : ν.real (Ioc u v) ≤ ∑ j ∈ s, ν.real {a + d * (j : ℝ)} := by
    refine le_trans ?_ (measureReal_biUnion_finset_le s fun j : ℤ ↦ {a + d * (j : ℝ)})
    have hsub : ⋃ j ∈ s, {a + d * (j : ℝ)} ⊆ Ioc u v :=
      iUnion₂_subset fun j hj ↦ singleton_subset_iff.2 (hs.1 hj)
    refine ENNReal.toReal_mono
      ((measure_mono hsub).trans_lt (ENNReal.toReal_pos_iff.1 h0).2).ne (measure_mono_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 hν] with x hx hxuv
    obtain ⟨j, rfl⟩ := not_not.1 hx
    exact mem_biUnion (hs.2 hxuv) rfl
  have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (h0.trans_le hle).ne'
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j : ℤ ↦ ν.real {a + d * (j : ℝ)}) hne
  refine ⟨a + d * j, hs.1 hj, ?_⟩
  have hcard : (s.card : ℝ) ≤ (v - u) / d + 1 := by
    obtain ⟨i, hi⟩ := hne
    have hfl := ((Finset.mem_Ioc.1 hi).1.trans_le (Finset.mem_Ioc.1 hi).2).le
    have h1 : (s.card : ℝ) = ⌊(v - a) / d⌋ - ⌊(u - a) / d⌋ := by
      exact_mod_cast Int.card_Ioc_of_le _ _ hfl
    have h2 : (v - u) / d = (v - a) / d - (u - a) / d := by ring
    linarith [Int.floor_le ((v - a) / d), Int.lt_floor_add_one ((u - a) / d)]
  exact hle.trans ((Finset.sum_le_card_nsmul s _ _ hmax).trans (by rw [nsmul_eq_mul]; gcongr))

namespace ProbabilityTheory

/-- **Half of a jump.** If a probability measure `ν` on `ℝ` has an atom at `x` and `H` is continuous
from the left at `x`, then the distance between `H` and the distribution function of `ν` exceeds
every number below half of the mass of the atom. -/
theorem exists_lt_abs_cdf_sub_of_lt_measureReal_singleton_div_two {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {H : ℝ → ℝ} {x c : ℝ} (hH : ContinuousWithinAt H (Iio x) x)
    (hc : c < ν.real {x} / 2) : ∃ y, c < |cdf ν y - H y| := by
  by_contra! h
  have hl : |leftLim (cdf ν) x - H x| ≤ c :=
    le_of_tendsto (((cdf ν).mono.tendsto_leftLim x).sub hH).abs (Eventually.of_forall h)
  rw [Measure.measureReal_singleton_eq_cdf_sub_leftLim] at hc
  linarith [(abs_le.1 hl).1, (abs_le.1 (h x)).2]

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
  {a d : ι → ℝ} {F : ℝ → ℝ} {p x₀ : ℝ}

/-- If laws carried by the lattices `a i + d i ℤ` have distribution functions converging, at `x₀`
and close to it on the right, to a function with a positive right derivative at `x₀`, then the spans
`d i` are eventually smaller than every positive number: the limit increases on arbitrarily short
intervals next to `x₀`. -/
theorem eventually_span_lt_of_tendsto_cdf
    (hν : ∀ᶠ i in l, ν i {x | ¬ ∃ j : ℤ, x = a i + d i * j} = 0)
    (hF : ∀ᶠ x in 𝓝[≥] x₀, Tendsto (fun i ↦ cdf (ν i) x) l (𝓝 (F x)))
    (hp : HasDerivWithinAt F p (Ioi x₀) x₀) (hp0 : 0 < p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, d i < η := by
  -- Close to `x₀` on the right, the values of `F` exceed `F x₀`, and they tend to `F x₀`.
  have hgood : ∀ᶠ z in 𝓝[>] x₀, F x₀ < F z ∧ Tendsto (fun i ↦ cdf (ν i) z) l (𝓝 (F z)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hp
    filter_upwards [h1.eventually_const_lt hp0, self_mem_nhdsWithin,
      hF.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with z hz hxz hzF
    exact ⟨(slope_pos_iff_of_le hxz.le).1 hz, hzF⟩
  obtain ⟨z₂, ⟨hF2, hlim2⟩, hz2⟩ :=
    (hgood.and (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hη))).exists
  obtain ⟨z₁, ⟨⟨hF1, hlim1⟩, hz1⟩, hF12⟩ := ((hgood.and (Ioo_mem_nhdsGT hz2.1)).and
    (hp.continuousWithinAt.tendsto.eventually_lt_const hF2)).exists
  -- So eventually `ν i` has lattice points in both `(x₀, z₁]` and `(z₁, z₂]`.
  filter_upwards [hν, (hF.self_of_nhdsWithin self_mem_Ici).eventually_lt hlim1 hF1,
    hlim1.eventually_lt hlim2 hF12] with i hνi h01 h12
  have hpt {u v : ℝ} (huv : u ≤ v) (h : cdf (ν i) u < cdf (ν i) v) :
      ∃ j : ℤ, a i + d i * j ∈ Ioc u v := by
    by_contra! hno
    have h0 : ν i (Ioc u v) = 0 := by
      refine measure_mono_null ?_ hνi
      rintro _ hx ⟨j, rfl⟩
      exact hno j hx
    have := Measure.measureReal_Ioc_eq_cdf_sub (ν i) huv
    rw [measureReal_def, h0, ENNReal.toReal_zero] at this
    linarith
  obtain ⟨j, hj⟩ := hpt hz1.1.le h01
  obtain ⟨k, hk⟩ := hpt hz1.2.le h12
  have hjk : 0 < d i * ((k - j : ℤ) : ℝ) := by
    push_cast
    linarith [hj.2, hk.1]
  have hlt : d i * ((k - j : ℤ) : ℝ) < η := by
    push_cast
    linarith [hj.1, hk.2, hz2.2]
  rcases le_or_gt (d i) 0 with hd | hd
  · exact hd.trans_lt hη
  · have hone : (1 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by
      exact_mod_cast Int.cast_pos.1 (pos_of_mul_pos_right hjk hd.le)
    exact (le_mul_of_one_le_right hd.le hone).trans_lt hlt

/-- **Atoms of lattice laws near a point.** Let the laws `ν i` be carried by the lattices
`a i + d i ℤ` with `d i > 0`, and let their distribution functions converge, at `x₀` and close to it
on the right, to a function with right derivative `p` at `x₀`. Then for every `ε > 0` the law `ν i`
eventually has an atom of mass at least `(p - ε) d i` in a given right neighbourhood of `x₀`. -/
theorem eventually_exists_mul_le_measureReal_singleton (hd : ∀ᶠ i in l, 0 < d i)
    (hν : ∀ᶠ i in l, ν i {x | ¬ ∃ j : ℤ, x = a i + d i * j} = 0)
    (hF : ∀ᶠ x in 𝓝[≥] x₀, Tendsto (fun i ↦ cdf (ν i) x) l (𝓝 (F x)))
    (hp : HasDerivWithinAt F p (Ioi x₀) x₀) {ε : ℝ} (hε : 0 < ε) {U : Set ℝ} (hU : U ∈ 𝓝[>] x₀) :
    ∀ᶠ i in l, ∃ x ∈ U, (p - ε) * d i ≤ (ν i).real {x} := by
  -- For `p ≤ ε` every point will do.
  rcases le_or_gt p ε with hpε | hpε
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hU
    exact hd.mono fun i hi ↦ ⟨x, hx,
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hpε) hi.le).trans measureReal_nonneg⟩
  -- An interval `(x₀, y]` in `U` on which the increment of `F` exceeds `(p - ε) (y - x₀)`.
  obtain ⟨y, hy, hslope, hyF, hyU⟩ : ∃ y, x₀ < y ∧ p - ε < slope F x₀ y ∧
      Tendsto (fun i ↦ cdf (ν i) y) l (𝓝 (F y)) ∧ Ioc x₀ y ⊆ U := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hp
    obtain ⟨z, hz, hzU⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hU
    have h2 : ∀ᶠ y in 𝓝[>] x₀, y ∈ Ioc x₀ z := Ioc_mem_nhdsGT hz
    obtain ⟨y, h3, h4, h5⟩ := ((h1.eventually_const_lt (sub_lt_self p hε)).and
      ((hF.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and h2)).exists
    exact ⟨y, h5.1, h3, h4, fun w hw ↦ hzU ⟨hw.1, hw.2.trans h5.2⟩⟩
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hy)] at hslope
  -- The gap leaves room for a term `(p - ε) η`, and the spans are eventually smaller than `η`.
  obtain ⟨q, hq1, hq2⟩ := exists_between hslope
  have hη : 0 < (q - (p - ε) * (y - x₀)) / (p - ε) := div_pos (sub_pos.2 hq1) (sub_pos.2 hpε)
  filter_upwards [hν, hd, eventually_span_lt_of_tendsto_cdf hν hF hp (hε.trans hpε) hη,
    (hyF.sub (hF.self_of_nhdsWithin self_mem_Ici)).eventually_const_lt hq2] with i hνi hdi hdη hi
  obtain ⟨x, hx, hle⟩ :=
    Measure.exists_measureReal_Ioc_le_mul_measureReal_singleton hdi hνi hy
  refine ⟨x, hyU hx, ?_⟩
  rw [Measure.measureReal_Ioc_eq_cdf_sub _ hy.le] at hle
  rw [lt_div_iff₀ (sub_pos.2 hpε)] at hdη
  have hpos : 0 < (y - x₀) / d i + 1 := add_pos (div_pos (sub_pos.2 hy) hdi) one_pos
  refine le_of_mul_le_mul_left (le_trans ?_ hle) hpos
  calc ((y - x₀) / d i + 1) * ((p - ε) * d i) = (p - ε) * (y - x₀) + d i * (p - ε) := by
        field_simp
    _ ≤ cdf (ν i) y - cdf (ν i) x₀ := by linarith

/-- **Lattice laws have no good left-continuous approximation.** Let the laws `ν i` be carried by
the lattices `a i + d i ℤ` with `d i > 0`, and let their distribution functions converge, at `x₀`
and close to it on the right, to a function with right derivative `p` at `x₀`. For every choice of
left-continuous functions `H i`, which may depend on `i`, and every `ε > 0`, the uniform distance
between `H i` and the distribution function of `ν i` is eventually at least `(p / 2 - ε) d i`. -/
theorem eventually_exists_mul_le_abs_cdf_sub (hd : ∀ᶠ i in l, 0 < d i)
    (hν : ∀ᶠ i in l, ν i {x | ¬ ∃ j : ℤ, x = a i + d i * j} = 0)
    (hF : ∀ᶠ x in 𝓝[≥] x₀, Tendsto (fun i ↦ cdf (ν i) x) l (𝓝 (F x)))
    (hp : HasDerivWithinAt F p (Ioi x₀) x₀) {H : ι → ℝ → ℝ}
    (hH : ∀ᶠ i in l, ∀ x, ContinuousWithinAt (H i) (Iio x) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ x, (p / 2 - ε) * d i ≤ |cdf (ν i) x - H i x| := by
  filter_upwards [eventually_exists_mul_le_measureReal_singleton hd hν hF hp hε univ_mem, hH, hd]
    with i ⟨x, _, hx⟩ hHi hdi
  obtain ⟨y, hy⟩ := exists_lt_abs_cdf_sub_of_lt_measureReal_singleton_div_two (ν := ν i) (hHi x)
    (c := (p / 2 - ε) * d i) (by nlinarith)
  exact ⟨y, hy.le⟩

end ProbabilityTheory
