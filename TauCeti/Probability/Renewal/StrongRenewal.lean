/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Renewal.Lattice.Window
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Basic.NNReal.Interval
import TauCeti.Probability.Distributions.Stable.NegativeMoments
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.Probability.Renewal.MiddleRange
import TauCeti.Probability.Renewal.SmallIndices
import TauCeti.Probability.Renewal.TailSum
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The strong renewal theorem with infinite mean

Let `F` be a probability law on `[0, ∞)` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `0 < α < 1`, and let `U = ∑ n, F^{∗n}` be its renewal measure. The gaps have infinite mean,
and the mass of `U` on a window of fixed length tends to zero. The strong renewal theorem gives the
rate: if `h` is the greatest lattice span of `F`, or any positive number if `F` is nonlattice, then

`x F((x, ∞)) U((x - h, x]) → h sin(πα) / π`      as `x → ∞`.

It holds for every such `F` if `α > 1/2`. For `α ≤ 1/2` it can fail, and it holds exactly when the
indices `n ≤ 1 / F((δx, ∞))` contribute little to `U((x - h, x])` for small `δ`.

## Main results

* `MeasureTheory.Measure.tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc_iff`: for `0 < α < 1`, the
  strong renewal theorem is equivalent to the negligibility of the small indices.
* `MeasureTheory.Measure.tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc`: the strong renewal theorem
  for `1/2 < α < 1`, with the lattice and nonlattice cases stated together.
* `MeasureTheory.Measure.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn`: the arithmetic case,
  `n U({nh}) F((nh, ∞)) → sin(πα) / π` (Garsia and Lamperti).
* `MeasureTheory.Measure.tendsto_mul_renewalMeasure_real_Icc_mul_tailFn`: the nonlattice case,
  `x U([x, x + h]) F((x, ∞)) → h sin(πα) / π` for every `h ≥ 0` (Erickson).

The last two are deduced from the limit for the windows `(x - h, x]` alone, so they also hold for
`α ≤ 1/2` whenever that limit does:

* `MeasureTheory.Measure.IsLatticeSpan.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn`: from
  the windows `(x - h, x]`, `h` a lattice span, to the points `n h`.
* `MeasureTheory.Measure.tendsto_mul_renewalMeasure_real_Icc_mul_tailFn_of_tendsto_Ioc`: from the
  windows `(x - e, x]`, for all `e > 0`, to the windows `[x, x + h]`.

## Proof

Split `U((x - h, x]) = ∑ n, F^{∗n}((x - h, x])` at the indices `1 / F((δx, ∞))` and
`1 / F((x / δ, ∞))`. After multiplication by `x F((x, ∞))` the middle range converges, as `x → ∞`,
to a constant that tends to `h sin(πα) / π` as `δ → 0⁺`
(`MeasureTheory.Measure.tendsto_mul_tailFn_mul_sum_middle_convolutionPower`), and the large indices
contribute at most a multiple of `δ`
(`MeasureTheory.Measure.exists_mul_tsum_convolutionPower_real_Icc_le`). This leaves the small
indices, which are negligible for `α > 1/2`
(`MeasureTheory.Measure.exists_sum_convolutionPower_Icc_le`).

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Theorem 1.4, §4.1 and Remark 4.1.
* K. B. Erickson, *Strong renewal theorems with infinite mean*, Trans. Amer. Math. Soc. 151 (1970),
  263–291.
* A. Garsia and J. Lamperti, *A discrete renewal theorem with infinite mean*, Comment. Math. Helv.
  37 (1962), 221–234.
-/

public section

open Filter Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F] {α : ℝ} {h : ℝ≥0}

/-! ### Windows ending at `x` and windows starting at `x - h` -/

/-- The renewal measure gives the window `(x - h, x]` finite mass. -/
private theorem renewalMeasure_preimage_Ioc_ne_top (hF0 : F {0} < 1) (h : ℝ≥0) (x : ℝ) :
    F.renewalMeasure ((↑) ⁻¹' Ioc (x - h) x) ≠ ∞ :=
  ((measure_mono ((NNReal.preimage_coe_Ioc_sub_subset_Icc x h).trans Icc_subset_Iic_self)).trans_lt
    (F.renewalMeasure_Iic_lt_top hF0 _)).ne

private theorem tendsto_toNNReal_sub (h : ℝ≥0) :
    Tendsto (fun x : ℝ ↦ (x - h).toNNReal) atTop atTop :=
  Real.tendsto_toNNReal_atTop.comp (tendsto_atTop_add_const_right _ (-(h : ℝ)) tendsto_id)

/-- The factor `x F((x, ∞))` at most doubles when `x` is replaced by `x - h ≥ x / 2`. -/
private theorem mul_tailFn_le (F : Measure ℝ≥0) [IsFiniteMeasure F] {x : ℝ} (hx : 2 * h ≤ x) :
    x * tailFn F x ≤ 2 * ((x - h).toNNReal * tailFn F (x - h).toNNReal) := by
  have hh := h.coe_nonneg
  rw [Real.coe_toNNReal _ (by linarith), ← mul_assoc]
  exact mul_le_mul (by linarith) (antitone_tailFn F (by linarith)) (tailFn_nonneg F x) (by linarith)

/-- The integer cutoff `⌊1 / F((y, ∞))⌋` is nondecreasing in `y`. -/
private theorem natFloor_inv_tailFn_mono (hF : IsRegularlyVarying (-α) (tailFn F)) {y z : ℝ}
    (hyz : y ≤ z) : ⌊(tailFn F y)⁻¹⌋₊ ≤ ⌊(tailFn F z)⁻¹⌋₊ :=
  Nat.floor_mono <| inv_anti₀ (hF.pos_of_antitone (antitone_tailFn F) z) (antitone_tailFn F hyz)

/-- Small indices are negligible for `α > 1/2`, for the windows `(x - h, x]`. -/
private theorem exists_sum_convolutionPower_Ioc_le (hα : α ∈ Ioo (1 / 2) 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) ≤ ε := by
  obtain ⟨δ, hδ, hsmall⟩ := F.exists_sum_convolutionPower_Icc_le hα hF h (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [(tendsto_toNNReal_sub h).eventually hsmall, eventually_ge_atTop (2 * h : ℝ),
    eventually_ge_atTop 0] with x hx hhx hx0
  have hsub := NNReal.preimage_coe_Ioc_sub_subset_Icc x h
  rw [Real.toNNReal_coe] at hsub
  set y := (x - h).toNNReal with hy
  have hcut : δ / 2 * x ≤ δ * y := by
    rw [hy, Real.coe_toNNReal _ (by linarith [h.coe_nonneg])]
    nlinarith
  calc
    _ ≤ 2 * (y * tailFn F y) * ∑ n ∈ Finset.range (⌊(tailFn F (δ * y))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc y (y + h)) := by
      refine mul_le_mul (mul_tailFn_le F hhx) ?_ (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        (mul_nonneg zero_le_two (mul_nonneg y.coe_nonneg (tailFn_nonneg F y)))
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (natFloor_inv_tailFn_mono hF hcut)))
        fun _ _ _ ↦ measureReal_nonneg).trans
          (Finset.sum_le_sum fun n _ ↦ measureReal_mono hsub)
    _ ≤ ε := by linarith

/-- Large indices contribute at most a multiple of `δ`, for the windows `(x - h, x]`. -/
private theorem exists_mul_tsum_convolutionPower_Ioc_le (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) :
    ∃ C, ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
      x * tailFn F x * (∑' n : ℕ, (F.convolutionPower (n + (⌊(tailFn F (x / δ))⁻¹⌋₊ + 1))).real
        ((↑) ⁻¹' Ioc (x - h) x)) ≤ C * δ := by
  obtain ⟨C, -, hlarge⟩ := F.exists_mul_tsum_convolutionPower_real_Icc_le hα hF h
  refine ⟨2 * C, fun δ hδ ↦ ?_⟩
  filter_upwards [(tendsto_toNNReal_sub h).eventually (hlarge δ hδ),
    eventually_ge_atTop (2 * h : ℝ)] with x hx hhx
  have hsub := NNReal.preimage_coe_Ioc_sub_subset_Icc x h
  rw [Real.toNNReal_coe] at hsub
  set y := (x - h).toNNReal with hy
  have hsum : Summable fun n ↦ (F.convolutionPower n).real (Icc y (y + h)) :=
    summable_convolutionPower_real ((measure_mono Icc_subset_Iic_self).trans_lt
      (F.renewalMeasure_Iic_lt_top hF.measure_singleton_zero_lt_one _)).ne
  have hsum' := (summable_nat_add_iff (⌊(tailFn F (x / δ))⁻¹⌋₊ + 1)).2 hsum
  have hcut : (y : ℝ) / δ ≤ x / δ := by
    rw [hy, Real.coe_toNNReal _ (by linarith [h.coe_nonneg])]
    gcongr
    linarith [h.coe_nonneg]
  have htail := hsum.antitone_tsum_Ioi (fun _ ↦ measureReal_nonneg)
    (natFloor_inv_tailFn_mono hF hcut)
  simp only [tsum_Ioi_eq_tsum_nat_add fun n ↦ (F.convolutionPower n).real (Icc y (y + h))] at htail
  calc
    _ ≤ 2 * (y * tailFn F y) * ∑' n : ℕ,
        (F.convolutionPower (n + (⌊(tailFn F (y / δ))⁻¹⌋₊ + 1))).real (Icc y (y + h)) := by
      refine mul_le_mul (mul_tailFn_le F hhx) ?_ (tsum_nonneg fun _ ↦ measureReal_nonneg)
        (mul_nonneg zero_le_two (mul_nonneg y.coe_nonneg (tailFn_nonneg F y)))
      exact ((hsum'.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        fun _ ↦ measureReal_mono hsub).tsum_le_tsum (fun _ ↦ measureReal_mono hsub) hsum').trans
          htail
    _ ≤ 2 * C * δ := by linarith

/-! ### The strong renewal theorem -/

/-- The renewal mass of a set of finite mass, split at two cutoff indices. -/
private theorem renewalMeasure_real_eq_sum_add_sum_add_tsum {s : Set ℝ≥0}
    (hs : F.renewalMeasure s ≠ ∞) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    F.renewalMeasure.real s = ∑ n ∈ Finset.range (N₁ + 1), (F.convolutionPower n).real s +
      ∑ n ∈ Finset.Ioc N₁ N₂, (F.convolutionPower n).real s +
      ∑' n, (F.convolutionPower (n + (N₂ + 1))).real s := by
  have htsum : F.renewalMeasure.real s = ∑' n, (F.convolutionPower n).real s := by
    simp only [measureReal_def, renewalMeasure_apply]
    exact ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _
  rw [htsum, ← (summable_convolutionPower_real hs).sum_add_tsum_nat_add (N₂ + 1),
    Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (N₁ + 1)) (Nat.add_le_add_right hN 1),
    Finset.Ico_add_one_add_one_eq_Ioc]

/-- Without its small indices, the normalized renewal mass of the window `(x - h, x]` is eventually
within `ε` of `h sin(πα) / π`, if the cutoff parameter `δ` is small. -/
private theorem eventually_abs_mul_renewalMeasure_sub_small_sub_le (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hh : F.IsRenewalWindow h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ x : ℝ in atTop,
      |x * tailFn F x * F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - h) x) -
        x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
          (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) -
        h * (Real.sin (Real.pi * α) / Real.pi)| ≤ ε := by
  obtain ⟨C, hlarge⟩ := exists_mul_tsum_convolutionPower_Ioc_le hα hF h
  have hC' : Tendsto (fun δ : ℝ ↦ C * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds
  have hconst := (tendsto_mul_setIntegral_Ioc_rpow_neg_positiveStableMeasure_Gamma hα).const_mul
    (h : ℝ)
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos, hC'.eventually_le_const hε3,
    Metric.tendsto_nhds.1 hconst _ hε3] with δ (hδ : 0 < δ) hδ1 hCδ hMδ
  filter_upwards [hlarge δ hδ, eventually_ge_atTop 0,
    Metric.tendsto_nhds.1 (F.tendsto_mul_tailFn_mul_sum_middle_convolutionPower hα hF hh hδ) _ hε3]
    with x hT hx hM
  have hcut : δ * x ≤ x / δ :=
    (mul_le_of_le_one_left hx hδ1.2).trans (le_div_self hx hδ hδ1.2)
  have hT0 : 0 ≤ x * tailFn F x * ∑' n : ℕ, (F.convolutionPower
      (n + (⌊(tailFn F (x / δ))⁻¹⌋₊ + 1))).real ((↑) ⁻¹' Ioc (x - h) x) :=
    mul_nonneg (mul_nonneg hx (tailFn_nonneg F x)) (tsum_nonneg fun _ ↦ measureReal_nonneg)
  rw [Real.dist_eq, abs_lt] at hM hMδ
  rw [renewalMeasure_real_eq_sum_add_sum_add_tsum
    (renewalMeasure_preimage_Ioc_ne_top hF.measure_singleton_zero_lt_one h x)
    (natFloor_inv_tailFn_mono hF hcut), mul_add, mul_add, abs_le]
  constructor <;> linarith [hM.1, hM.2, hMδ.1, hMδ.2]

/-- **The strong renewal theorem and the small indices.** Let the gap law `F` have a tail
`F((x, ∞))` that is regularly varying with index `-α`, `0 < α < 1`, let `U` be its renewal measure,
and let `h` be the greatest lattice span of `F`, or any positive number if `F` is nonlattice. The
strong renewal theorem

`x F((x, ∞)) U((x - h, x]) → h sin(πα) / π`

holds if and only if the indices `n ≤ 1 / F((δx, ∞))` are negligible: for every `ε > 0` there is
`δ > 0` such that they contribute at most `ε` to the left side for all large `x`. -/
theorem tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc_iff (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (hh : F.IsRenewalWindow h) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x * F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - h) x)) atTop
        (𝓝 (h * (Real.sin (Real.pi * α) / Real.pi))) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
          (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) ≤ ε := by
  constructor
  · intro hlim ε hε
    obtain ⟨δ, hδx, hδ⟩ := ((eventually_abs_mul_renewalMeasure_sub_small_sub_le hα hF hh
      (half_pos hε)).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hδx, Metric.tendsto_nhds.1 hlim _ (half_pos hε)] with x hx hx'
    rw [Real.dist_eq] at hx'
    linarith [(abs_le.1 hx).1, (abs_lt.1 hx').2]
  · intro hsmall
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀, hS⟩ := hsmall (ε / 3) (by positivity)
    obtain ⟨δ, hδx, hδ⟩ := ((eventually_abs_mul_renewalMeasure_sub_small_sub_le hα hF hh
      (by positivity : 0 < ε / 3)).and (Ioc_mem_nhdsGT hδ₀)).exists
    filter_upwards [hδx, hS, eventually_ge_atTop 0] with x hx hSx hx0
    have hc : 0 ≤ x * tailFn F x := mul_nonneg hx0 (tailFn_nonneg F x)
    -- The contribution of the small indices is nondecreasing in the cutoff parameter.
    have hle := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ
        (natFloor_inv_tailFn_mono hF (mul_le_mul_of_nonneg_right hδ.2 hx0))))
      fun n _ _ ↦ measureReal_nonneg (μ := F.convolutionPower n)) hc).trans hSx
    have h0 := mul_nonneg hc (Finset.sum_nonneg fun n (_ : n ∈ Finset.range
      (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1)) ↦ measureReal_nonneg (μ := F.convolutionPower n)
        (s := ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (x - h) x))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(abs_le.1 hx).1, (abs_le.1 hx).2]

/-- **The strong renewal theorem.** Let the gap law `F` have a tail `F((x, ∞))` that is regularly
varying with index `-α`, `1/2 < α < 1`, let `U` be its renewal measure, and let `h` be the greatest
lattice span of `F`, or any positive number if `F` is nonlattice. Then

`x F((x, ∞)) U((x - h, x]) → h sin(πα) / π`. -/
theorem tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (hh : F.IsRenewalWindow h) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x * F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - h) x)) atTop
      (𝓝 (h * (Real.sin (Real.pi * α) / Real.pi))) :=
  (F.tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc_iff ⟨one_half_pos.trans hα.1, hα.2⟩ hF hh).2
    fun _ hε ↦ exists_sum_convolutionPower_Ioc_le hα hF h hε

/-! ### The arithmetic and nonlattice forms -/

omit [IsProbabilityMeasure F] in
/-- Let `h` be a lattice span of `F` and let `U` be the renewal measure of `F`. If
`x F((x, ∞)) U((x - h, x]) → h c` as `x → ∞`, then `n U({n h}) F((n h, ∞)) → c`. -/
theorem IsLatticeSpan.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn
    (hh : F.IsLatticeSpan h) {c : ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ x * tailFn F x *
      F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - h) x)) atTop (𝓝 (h * c))) :
    Tendsto (fun n : ℕ ↦ n * F.renewalMeasure.real {(n : ℝ≥0) * h} * tailFn F (n * h)) atTop
      (𝓝 c) := by
  have hpos : (0 : ℝ) < h := NNReal.coe_pos.2 hh.pos
  have hlim := (hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)).div_const (h : ℝ)
  rw [mul_div_cancel_left₀ _ hpos.ne'] at hlim
  refine hlim.congr fun n ↦ ?_
  have hset : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(h * ⌊(n * h : ℝ) / h⌋ : ℝ)} = {(n : ℝ≥0) * h} := by
    ext p
    simp [hpos.ne', ← NNReal.coe_inj, mul_comm]
  rw [Function.comp_apply, measureReal_def, hh.renewalMeasure.measure_preimage_Ioc_sub_eq, hset,
    ← measureReal_def]
  field_simp

/-- **The strong renewal theorem, arithmetic case** (Garsia and Lamperti). If the tail of the gap
law `F` is regularly varying with index `-α`, `1/2 < α < 1`, and `h` is the greatest lattice span of
`F`, then the renewal measure `U` of `F` satisfies `n U({n h}) F((n h, ∞)) → sin(πα) / π`. -/
theorem tendsto_mul_renewalMeasure_real_singleton_mul_tailFn (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (hh : IsGreatest {b | F.IsLatticeSpan b} h) :
    Tendsto (fun n : ℕ ↦ n * F.renewalMeasure.real {(n : ℝ≥0) * h} * tailFn F (n * h)) atTop
      (𝓝 (Real.sin (Real.pi * α) / Real.pi)) :=
  hh.1.tendsto_mul_renewalMeasure_real_singleton_mul_tailFn
    (F.tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc hα hF (isRenewalWindow_def.2 (.inl hh)))

/-- If the renewal masses of the windows `(x - e, x]` are asymptotically proportional to `e` on the
scale of the strong renewal theorem, then the atoms are negligible on that scale. -/
private theorem tendsto_mul_tailFn_mul_renewalMeasure_real_singleton (hF0 : F {0} < 1) {c : ℝ}
    (hwin : ∀ e : ℝ≥0, 0 < e → Tendsto (fun x : ℝ ↦ x * tailFn F x *
      F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - e) x)) atTop (𝓝 (e * c))) :
    Tendsto (fun x : ℝ≥0 ↦ x * tailFn F x * F.renewalMeasure.real {x}) atTop (𝓝 0) := by
  have hc (x : ℝ≥0) : 0 ≤ x * tailFn F x := mul_nonneg x.coe_nonneg (tailFn_nonneg F x)
  have hlim : Tendsto (fun e : ℝ≥0 ↦ (e : ℝ) * c) (𝓝[>] 0) (𝓝 0) := by
    have := (NNReal.continuous_coe.mul continuous_const).tendsto (0 : ℝ≥0)
      (f := fun e : ℝ≥0 ↦ (e : ℝ) * c)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun x ↦
    ha.trans_le (mul_nonneg (hc x) measureReal_nonneg), fun ε hε ↦ ?_⟩
  obtain ⟨e, heε, he⟩ := ((hlim.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [((hwin e he).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_lt_const heε] with x hx
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) (hc x)) hx
  · exact singleton_subset_iff.2 ⟨sub_lt_self _ (NNReal.coe_pos.2 he), le_rfl⟩
  · exact renewalMeasure_preimage_Ioc_ne_top hF0 e x

/-- Let the gap law `F` have a tail `F((x, ∞))` that is regularly varying, with any index, and let
`U` be its renewal measure. If `x F((x, ∞)) U((x - e, x]) → e c` as `x → ∞` for every `e > 0`, then
`x U([x, x + h]) F((x, ∞)) → h c` for every `h ≥ 0`. -/
theorem tendsto_mul_renewalMeasure_real_Icc_mul_tailFn_of_tendsto_Ioc (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {ρ c : ℝ} (hF : IsRegularlyVarying ρ (tailFn F))
    (hlim : ∀ e : ℝ≥0, 0 < e → Tendsto (fun x : ℝ ↦ x * tailFn F x *
      F.renewalMeasure.real ((↑) ⁻¹' Ioc (x - e) x)) atTop (𝓝 (e * c))) (h : ℝ≥0) :
    Tendsto (fun x : ℝ≥0 ↦ x * F.renewalMeasure.real (Icc x (x + h)) * tailFn F x) atTop
      (𝓝 (h * c)) := by
  have := F.isLocallyFiniteMeasure_renewalMeasure hF.measure_singleton_zero_lt_one
  have hwin : Tendsto (fun x : ℝ≥0 ↦ (x + h) * tailFn F (x + h) *
      F.renewalMeasure.real (Ioc x (x + h))) atTop (𝓝 (h * c)) := by
    rcases eq_zero_or_pos h with rfl | hh
    · simp
    refine ((hlim h hh).comp (tendsto_atTop_add_const_right atTop (h : ℝ)
      (NNReal.tendsto_coe_atTop.2 tendsto_id))).congr fun x ↦ ?_
    have hset : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (x + h - h : ℝ) (x + h) = Ioc x (x + h) := by
      ext p
      simp [← NNReal.coe_le_coe]
    simp only [Function.comp_apply, id, hset]
  -- A bounded shift of the argument does not change `x F((x, ∞))` asymptotically.
  have hshift := (((isRegularlyVarying_rpow 1).mul hF).tendsto_comp_add_div
    ⟨0, by fun_prop⟩ h).inv₀ one_ne_zero
  simp only [Real.rpow_one, inv_div] at hshift
  have hsum := (tendsto_mul_tailFn_mul_renewalMeasure_real_singleton
    hF.measure_singleton_zero_lt_one hlim).add
      ((hshift.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).mul hwin)
  rw [zero_add, inv_one, one_mul] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hmass : F.renewalMeasure.real (Icc x (x + h)) =
      F.renewalMeasure.real {x} + F.renewalMeasure.real (Ioc x (x + h)) := by
    rw [← insert_left_Ioc le_self_add, insert_eq, measureReal_union (by simp) measurableSet_Ioc
      (measure_singleton_lt_top (a := x)).ne measure_Ioc_lt_top.ne]
  have hpos : 0 < (x + h) * tailFn F (x + h) :=
    mul_pos (by positivity) (hF.pos_of_antitone (antitone_tailFn F) _)
  rw [hmass, Function.comp_apply, id, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  ring

/-- **The strong renewal theorem, nonlattice case** (Erickson). If the tail of the gap law `F` is
regularly varying with index `-α`, `1/2 < α < 1`, and `F` is nonlattice, then the renewal measure
`U` of `F` satisfies `x U([x, x + h]) F((x, ∞)) → h sin(πα) / π` for every `h ≥ 0`. -/
theorem tendsto_mul_renewalMeasure_real_Icc_mul_tailFn (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (hNL : ¬ F.IsLattice) (h : ℝ≥0) :
    Tendsto (fun x : ℝ≥0 ↦ x * F.renewalMeasure.real (Icc x (x + h)) * tailFn F x) atTop
      (𝓝 (h * (Real.sin (Real.pi * α) / Real.pi))) :=
  F.tendsto_mul_renewalMeasure_real_Icc_mul_tailFn_of_tendsto_Ioc hF (fun _ he ↦
    F.tendsto_mul_tailFn_mul_renewalMeasure_real_Ioc hα hF ((isRenewalWindow_iff_pos hNL).2 he)) h

end MeasureTheory.Measure
