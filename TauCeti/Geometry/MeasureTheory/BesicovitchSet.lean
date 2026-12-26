/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.DigitSeries
import TauCeti.Topology.Sequences.LongRuns

/-!
# Besicovitch sets of zero area

There is a compact set in the plane that has zero area and contains a unit segment in every
direction (`TauCeti.exists_isCompact_volume_eq_zero_segment`). This is Besicovitch's theorem: no
lower bound for the area of a set follows from its containing a unit segment in every direction,
so estimates for such sets (Kakeya sets) concern the area of their neighbourhoods or their
dimension instead.

## The construction

Fix a sequence `a : ℕ → ℝ` in `[0, 1]`. A sequence `d` of binary digits determines the affine
function `r ↦ ∑ j, (d j - 1/2) (r - a j) / 2 ^ j`, of slope `∑ j, (d j - 1/2) / 2 ^ j`; every
number in `[-1, 1]` is such a slope. The union `K` of the graphs of these functions over `[0, 1]`
is a continuous image of `[0, 1] × {0, 1}^ℕ`, hence compact. The vertical slice of `K` over `r`
is the set of values of a series with free digits, whose terms are at most `|r - a j| / 2 ^ j`. If
`a` stays close to `r` for a long run of indices starting at `n`, then this slice is covered by
`2 ^ n` intervals of total length much less than `1`. For a sequence with arbitrarily long runs
near every point of `[0, 1]` all slices are therefore null, and `K` has zero area by Fubini's
theorem (`TauCeti.exists_isCompact_volume_eq_zero_graph`). The union of `K` and its reflection in
the diagonal contains a unit segment in every direction.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 9.1.1 and Lemma 9.1.2. The set constructed there is the closure of the union of the
  segments `{(r, f t + r t) : r ∈ [0, 1]}` for a function `f` given by a series of sawtooth
  functions of `t`; summation by parts turns `f t + r t` into the series
  `∑ j, d j (r - a j) / 2 ^ (j + 1)` in the binary digits `d` of `t`, which is the one above up to
  the affine change of slope from `[0, 1]` to `[-1, 1]`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The value at `r` of the affine function given by the digits `d`: the sum of
`(d j - 1/2) (r - a j) / 2 ^ j`. -/
private noncomputable def digitSeries (a : ℕ → ℝ) (r : ℝ) (d : ℕ → Fin 2) : ℝ :=
  ∑' j, ((d j : ℝ) - 1 / 2) * (r - a j) * (1 / 2) ^ j

private theorem digitSeries_def (a : ℕ → ℝ) (r : ℝ) (d : ℕ → Fin 2) :
    digitSeries a r d = ∑' j, ((d j : ℝ) - 1 / 2) * (r - a j) * (1 / 2) ^ j :=
  rfl

private theorem abs_digitSeries_term_le (x : ℝ) (i : Fin 2) (j : ℕ) :
    |((i : ℝ) - 1 / 2) * x * (1 / 2) ^ j| ≤ |x| * (1 / 2) ^ j := by
  have hi : |(i : ℝ) - 1 / 2| ≤ 1 := by fin_cases i <;> norm_num [abs_le]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)]
  gcongr
  exact mul_le_of_le_one_left (abs_nonneg x) hi

private theorem abs_sub_mul_half_pow_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (j : ℕ) : |x - y| * (1 / 2) ^ j ≤ (1 / 2 : ℝ) ^ j :=
  mul_le_of_le_one_left (by positivity) (Real.dist_le_of_mem_Icc_01 hx hy)

private theorem continuousOn_digitSeries {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × (ℕ → Fin 2) ↦ digitSeries a p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  simp only [digitSeries_def]
  refine continuousOn_tsum (fun j ↦ ?_) summable_geometric_two fun j p hp ↦
    (abs_digitSeries_term_le _ _ j).trans (abs_sub_mul_half_pow_le hp.1 (ha j) j)
  have : Continuous fun p : ℝ × (ℕ → Fin 2) ↦ ((p.2 j : ℕ) : ℝ) :=
    (continuous_of_discreteTopology (f := fun i : Fin 2 ↦ ((i : ℕ) : ℝ))).comp
      ((continuous_apply j).comp continuous_snd)
  fun_prop

/-- If `a` has arbitrarily long runs near `r`, the values at `r` of the affine functions given by
all digit sequences form a Lebesgue-null set. -/
private theorem volume_range_digitSeries {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hrun : ∀ ε > 0, ∀ L : ℕ, ∃ n, ∀ j < L, |r - a (n + j)| < ε) :
    volume (range (digitSeries a r)) = 0 := by
  have hu : Summable fun j ↦ |r - a j| * (1 / 2 : ℝ) ^ j :=
    .of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ abs_sub_mul_half_pow_le hr (ha j) j)
      summable_geometric_two
  have hgeom : HasSum (fun j : ℕ ↦ (3 / 4 : ℝ) ^ j) 4 := by
    convert hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  have hε' : (0 : ℝ) < ε / 8 := by positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε' (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨n, hn⟩ := hrun _ hε' L
  -- The first `L` terms of the tail are small by the choice of `n`, the others by that of `L`.
  have hle (j : ℕ) : 2 ^ n * 2 * (|r - a (j + n)| * (1 / 2 : ℝ) ^ (j + n)) ≤
      2 * (ε / 8 * (3 / 4) ^ j) := by
    have h2 : 2 ^ n * 2 * (|r - a (j + n)| * (1 / 2 : ℝ) ^ (j + n)) =
        2 * (|r - a (j + n)| * (1 / 2) ^ j) := by
      simp only [one_div, inv_pow, pow_add]
      field_simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rcases lt_or_ge j L with hj | hj
    · exact mul_le_mul (add_comm n j ▸ hn j hj).le
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity) hε'.le
    · calc |r - a (j + n)| * (1 / 2 : ℝ) ^ j ≤ (2 / 3 * (3 / 4)) ^ j := by
            convert abs_sub_mul_half_pow_le hr (ha (j + n)) j using 2
            norm_num
        _ ≤ ε / 8 * (3 / 4) ^ j := by
            rw [mul_pow]
            gcongr
            exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans hL.le
  have hsum : 2 ^ n * (2 * ∑' j, |r - a (j + n)| * (1 / 2 : ℝ) ^ (j + n)) ≤ ε := by
    rw [← mul_assoc, ← tsum_mul_left]
    refine (((summable_nat_add_iff n).2 hu).mul_left _ |>.tsum_le_tsum hle
      ((hgeom.summable.mul_left _).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_mul_left, hgeom.tsum_eq]
    ring
  rw [funext (digitSeries_def a r)]
  calc volume (range fun d : ℕ → Fin 2 ↦ ∑' j, ((d j : ℝ) - 1 / 2) * (r - a j) * (1 / 2) ^ j)
      ≤ (Nat.card (Fin 2) : ENNReal) ^ n *
          ENNReal.ofReal (2 * ∑' j, |r - a (j + n)| * (1 / 2 : ℝ) ^ (j + n)) :=
        volume_range_tsum_digit_le (g := fun j (i : Fin 2) ↦ ((i : ℝ) - 1 / 2) * (r - a j) *
          (1 / 2) ^ j) hu (fun j i ↦ abs_digitSeries_term_le _ i j) n
    _ = ENNReal.ofReal (2 ^ n * (2 * ∑' j, |r - a (j + n)| * (1 / 2 : ℝ) ^ (j + n))) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ n), ENNReal.ofReal_pow zero_le_two]
        simp
    _ ≤ 0 + ε := by
        rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hsum

/-- There is a compact subset of `ℝ × ℝ` of zero area that contains, for every slope
`t ∈ [-1, 1]`, the graph over `[0, 1]` of an affine function of slope `t`. -/
theorem exists_isCompact_volume_eq_zero_graph :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ volume K = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∃ c, ∀ r ∈ Icc (0 : ℝ) 1, (r, c + t * r) ∈ K := by
  obtain ⟨a, ha⟩ := exists_seq_forall_isOpen_exists_run (Icc (0 : ℝ) 1)
  let b : ℕ → ℝ := fun j ↦ a j
  have hb (j : ℕ) : b j ∈ Icc (0 : ℝ) 1 := (a j).property
  let Φ : ℝ × (ℕ → Fin 2) → ℝ × ℝ := fun p ↦ (p.1, digitSeries b p.1 p.2)
  have hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ univ) := by
    simp only [Φ]
    exact continuousOn_fst.prodMk (continuousOn_digitSeries hb)
  have hK : IsCompact (Φ '' (Icc 0 1 ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn hΦ
  refine ⟨Φ '' (Icc 0 1 ×ˢ univ), hK, ?_, fun t ht ↦ ?_⟩
  · -- Each vertical slice is null, so Fubini's theorem applies.
    refine (Measure.measure_prod_null hK.measurableSet).2 (.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · refine measure_mono_null ?_ (volume_range_digitSeries hb hr fun ε hε L ↦ ?_)
      · rintro _ ⟨⟨r', d⟩, -, h⟩
        simp only [Φ, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact mem_range_self d
      · exact ha {x | |r - x| < ε} (isOpen_lt (by fun_prop) continuous_const)
          ⟨⟨r, hr⟩, by simpa using hε⟩ L
    · refine measure_mono_null ?_ measure_empty
      rintro _ ⟨⟨r', d⟩, hd, h⟩
      simp only [Φ, Prod.mk.injEq] at h
      exact hr (h.1 ▸ hd.1)
  · -- The binary digits `d` of `(t + 1) / 2` give the slope `t`.
    obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn one_lt_two
      (show (t + 1) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hslope : HasSum (fun j ↦ ((d j : ℝ) - 1 / 2) * (1 / 2) ^ j) t := by
      have h1 : HasSum (Real.ofDigitsTerm d) ((t + 1) / 2) :=
        hd ▸ Real.summable_ofDigitsTerm.hasSum
      convert (h1.mul_left 2).sub (hasSum_geometric_two.mul_left (1 / 2)) using 1
      · ext j
        simp only [Real.ofDigitsTerm, one_div, inv_pow, Nat.cast_ofNat]
        ring
      · ring
    refine ⟨digitSeries b 0 d, fun r hr ↦ ⟨(r, d), ⟨hr, mem_univ d⟩, ?_⟩⟩
    have h0 : Summable fun j ↦ ((d j : ℝ) - 1 / 2) * (0 - b j) * (1 / 2) ^ j :=
      .of_norm_bounded summable_geometric_two fun j ↦ (abs_digitSeries_term_le _ (d j) j).trans
        (abs_sub_mul_half_pow_le (left_mem_Icc.2 zero_le_one) (hb j) j)
    simp only [Φ, digitSeries_def, Prod.mk.injEq, true_and]
    rw [← (h0.hasSum.add (hslope.mul_right r)).tsum_eq]
    exact tsum_congr fun j ↦ by ring

/-- If `K` contains the graph over `[0, 1]` of an affine function of every slope in `[-1, 1]`, it
contains a translate of the segment from `0` to `(u, v)` whenever `|v| ≤ |u| ≤ 1`. -/
private theorem exists_forall_add_mul_mem {K : Set (ℝ × ℝ)}
    (hK : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ c, ∀ r ∈ Icc (0 : ℝ) 1, (r, c + t * r) ∈ K) {u v : ℝ}
    (hvu : |v| ≤ |u|) (hu : |u| ≤ 1) :
    ∃ p q, ∀ s ∈ Icc (0 : ℝ) 1, (p + s * u, q + s * v) ∈ K := by
  have ht : v / u ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((abs_div v u).trans_le (div_le_one_of_le₀ hvu (abs_nonneg u)))
  have hv : v / u * u = v := div_mul_cancel_of_imp fun h ↦ by simpa [h] using hvu
  obtain ⟨c, hc⟩ := hK _ ht
  -- Start at the left end of the graph if `u ≥ 0`, and at abscissa `-u` otherwise.
  refine ⟨max 0 (-u), c + v / u * max 0 (-u), fun s hs ↦ ?_⟩
  have hmem : max 0 (-u) + s * u ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    obtain ⟨hs0, hs1⟩ := hs
    rcases le_total 0 u with h | h
    · rw [max_eq_left (by linarith)]
      constructor <;> nlinarith
    · rw [max_eq_right (by linarith)]
      constructor <;> nlinarith
  convert hc _ hmem using 2
  linear_combination -s * hv

/-- **Besicovitch's theorem.** There is a compact set in the plane that has zero area and contains
a unit segment in every direction. More precisely, it contains a translate of the segment from `0`
to `e` for every vector `e` of norm at most `1`. -/
theorem exists_isCompact_volume_eq_zero_segment :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ volume K = 0 ∧
      ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ≤ 1 → ∃ p, segment ℝ p (p + e) ⊆ K := by
  obtain ⟨K, hK, hK0, hslope⟩ := exists_isCompact_volume_eq_zero_graph
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  have hφ_apply (x : EuclideanSpace ℝ (Fin 2)) : φ x = (x 0, x 1) := by simp [φ]
  have hφ : MeasurePreserving φ :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hswap : MeasurePreserving (φ.trans (Homeomorph.prodComm ℝ ℝ)) :=
    Measure.measurePreserving_swap.comp hφ
  -- The coordinates may be read in either order `(i, j)`; the direction `e` needs `|e j| ≤ |e i|`.
  have hseg {ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ} {i j : Fin 2} (hψ : ∀ x, ψ x = (x i, x j))
      {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ ≤ 1) (h : |e j| ≤ |e i|) :
      ∃ p, segment ℝ p (p + e) ⊆ ψ ⁻¹' K := by
    obtain ⟨p, q, hpq⟩ := exists_forall_add_mul_mem hslope h ((PiLp.norm_apply_le e i).trans he)
    have hp := hψ (ψ.symm (p, q))
    rw [ψ.apply_symm_apply, Prod.mk.injEq] at hp
    refine ⟨ψ.symm (p, q), ?_⟩
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    simp only [mem_preimage, hψ, add_sub_cancel_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ← hp.1, ← hp.2]
    exact hpq s hs
  -- `K` itself serves the directions `e` with `|e 1| ≤ |e 0|`, its reflection the others.
  refine ⟨φ ⁻¹' K ∪ φ.trans (Homeomorph.prodComm ℝ ℝ) ⁻¹' K,
    (φ.isCompact_preimage.2 hK).union ((Homeomorph.isCompact_preimage _).2 hK),
    measure_union_null (hφ.quasiMeasurePreserving.preimage_null hK0)
      (hswap.quasiMeasurePreserving.preimage_null hK0), fun e he ↦ ?_⟩
  rcases le_total |e 1| |e 0| with h | h
  · obtain ⟨p, hp⟩ := hseg hφ_apply he h
    exact ⟨p, hp.trans subset_union_left⟩
  · obtain ⟨p, hp⟩ := hseg (ψ := φ.trans (Homeomorph.prodComm ℝ ℝ)) (i := 1) (j := 0)
      (fun x ↦ by simp [hφ_apply]) he h
    exact ⟨p, hp.trans subset_union_right⟩

end TauCeti
