/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Choosing a mesh away from a sequence of observations

For any family of measurable functions with summable margins, almost every common
shift gives the prescribed lower bounds up to a positive factor at almost every
point. The factor can depend on the point. Only countably many margins are nonzero.
The grid estimates apply this result to the distances from grid points.
## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), 347–392,
  Lemma 9.2 and Proposition 9.3, pp. 381–383. [DOI](https://doi.org/10.1007/BF01231565)
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  {g : ι → X → ℝ} {ε : ι → ℝ}

private theorem ae_shift_away_of_finite [IsFiniteMeasure μ]
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| := by
  have := hε.countable_support.to_subtype
  let u (r : ℕ) (k : Function.support ε) :=
    {p : ℝ × X | |g k p.2 + p.1| < (2 : ℝ)⁻¹ ^ r * ε k}
  let s (r : ℕ) := ⋃ k, u r k
  have hsum : (∑' r, (volume.prod μ) (s r)) ≠ ∞ := by
    have hb : (∑' r : ℕ, ∑' k : Function.support ε,
        ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ r * ε k))) ≠ ∞ := by
      have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
        simpa only [one_div] using summable_geometric_two
      have hs : Summable (fun k : Function.support ε ↦ ε k) :=
        (hasSum_subtype_support.2 hε.hasSum).summable
      have hprod := (summable_mul_of_summable_norm hgeom.norm hs.norm).mul_left (2 : ℝ)
      simpa only [tsum_prod'] using hprod.tsum_ofReal_ne_top
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hb (measure_ne_top μ univ))
    simp_rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun r ↦ (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ ?_)
    simpa only [u, sub_zero] using
      (volume_prod_setOf_abs_add_sub_lt (μ := μ) (hg k) 0 ((2 : ℝ)⁻¹ ^ r * ε k)).le
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_eventually_notMem hsum)] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨r, hr⟩ := hx.exists
  refine ⟨2⁻¹ ^ r, by positivity, fun k ↦ ?_⟩
  by_cases hk : ε k = 0
  · simp [hk]
  exact le_of_not_gt fun h ↦ hr (mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩)

variable [SFinite μ]

/-- For almost every shift and almost every point, one positive factor works for
all indices `k` in the lower bound on the absolute value of the shifted observation.
The factor may depend on the point. -/
theorem ae_ae_exists_pos_mul_le_abs_add
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| := by
  simpa only [ae_toFinite] using ae_shift_away_of_finite (μ := μ.toFinite) hg hε

/-- Each nonempty open interval contains a shift for which almost every point admits
a positive factor in the lower bound. The factor works for every index `k` at that point. -/
theorem exists_mem_Ioo_ae_exists_pos_mul_le_abs_add
    (hg : ∀ k, Measurable (g k)) (hε : Summable ε)
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ k, c * ε k ≤ |g k x + t| :=
  Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).2 hlu).ne'
    (ae_restrict_of_ae (ae_ae_exists_pos_mul_le_abs_add (μ := μ) hg hε))

private theorem summable_mesh {q : ℕ} (M : ℕ) {b r : ℝ}
    (hb : 0 ≤ b) (hb1 : b < 1) (hr : 0 ≤ r) (hqr : (q : ℝ) * r < 1) :
    Summable fun p : ℕ × (Σ n : ℕ, Fin (q ^ n * M)) ↦ b ^ p.1 * r ^ p.2.1 := by
  have hs : Summable fun p : Σ n : ℕ, Fin (q ^ n * M) ↦ r ^ p.1 := by
    -- The total weight at level `n` is `M * (q * r) ^ n`.
    rw [TauCeti.summable_sigma_fin_iff (fun n : ℕ ↦ pow_nonneg hr n)]
    have hgeom := summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) hr) hqr
    refine (hgeom.mul_right (M : ℝ)).congr fun n ↦ ?_
    rw [mul_pow, Nat.cast_mul, Nat.cast_pow, mul_right_comm]
  exact (summable_geometric_of_lt_one hb hb1).mul_of_nonneg hs
    (fun j ↦ pow_nonneg hb j) (fun p ↦ pow_nonneg hr p.1)

/-- At level `n` the grid has `q ^ n * M` points. For almost every shift and almost
every base point, one positive factor gives the margin `c * b ^ j * r ^ n` at every
time `j` and level `n`. If `q = 0`, only level zero can have grid points. -/
theorem ae_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow
    {q : ℕ} (M : ℕ) {b r : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hr : 0 ≤ r) (hqr : (q : ℝ) * r < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j)) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ n * M)),
        c * b ^ j * r ^ n ≤ |f j x + t - i.val / (q : ℝ) ^ n| := by
  let g (p : ℕ × (Σ n : ℕ, Fin (q ^ n * M))) (x : X) :=
    f p.1 x - p.2.2.val / (q : ℝ) ^ p.2.1
  have hg (p) : Measurable (g p) := (hf _).sub measurable_const
  have hs := summable_mesh M hb hb1 hr hqr
  filter_upwards [ae_ae_exists_pos_mul_le_abs_add (μ := μ) hg hs] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨c, hc, he⟩ := hx
  refine ⟨c, hc, fun j n i ↦ ?_⟩
  simpa only [g, mul_assoc, sub_add_eq_add_sub] using he (j, ⟨n, i⟩)

/-- Every nonempty open interval contains a shift with a common positive factor
for the grid margins at almost every point. This factor can depend on the point. -/
theorem exists_mem_Ioo_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow
    {q : ℕ} (M : ℕ) {b r : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hr : 0 ≤ r) (hqr : (q : ℝ) * r < 1)
    {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ (j n : ℕ) (i : Fin (q ^ n * M)),
        c * b ^ j * r ^ n ≤ |f j x + t - i.val / (q : ℝ) ^ n| :=
  Measure.exists_mem_of_measure_ne_zero_of_ae ((Measure.measure_Ioo_pos volume).2 hlu).ne'
    (ae_restrict_of_ae
      (ae_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow (μ := μ) M hb hb1 hr hqr hf))

end MeasureTheory
