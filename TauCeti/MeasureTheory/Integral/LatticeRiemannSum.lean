/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Riemann sums over dilated integer lattices

For a mesh `ε > 0`, the points `ε n`, `n ∈ ℤᵈ`, of the dilated integer lattice in
`EuclideanSpace ℝ d` are the lower corners of the cells `∏ᵢ [ε nᵢ, ε (nᵢ + 1))`, which tile the
space and have volume `εᵈ` each. Hence the Riemann sum `εᵈ ∑ₙ G (ε n)` is the integral of the step
function equal to `G (ε n)` on the cell with corner `ε n`. If `G` is continuous almost everywhere
and decays like `(1 + ‖ξ‖) ^ (-r)` for some `r > d`, these step functions converge to `G` almost
everywhere as `ε → 0⁺`, under a common integrable bound, so the Riemann sums converge to `∫ G`
(`TauCeti.tendsto_pow_smul_tsum_comp_smul_latticePoint`). The same comparison with the step
functions shows that the samples `G (ε n)` are absolutely summable for every mesh
(`TauCeti.summable_norm_comp_smul_latticePoint`).

These sums arise when an integral over frequency space is sampled at the dual lattice of a torus
of large period, for instance in the transference of Fourier multipliers from tori to Euclidean
space.

## Main results

* `TauCeti.norm_smul_latticePoint_floor_sub_le`: the corner `ε ⌊ξ / ε⌋` of the cell containing
  `ξ` lies within `√d ε` of `ξ`.
* `TauCeti.summable_norm_comp_smul_latticePoint`: absolute summability of the samples.
* `TauCeti.tendsto_pow_smul_tsum_comp_smul_latticePoint`: convergence of the Riemann sums.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {d : Type*} [Fintype d]

/-- The corner `ε ⌊ε⁻¹ ξ⌋` of the lattice cell containing `ξ` at mesh `ε > 0` lies within `√d ε` of
`ξ`, where `d` is the number of coordinates. -/
theorem norm_smul_latticePoint_floor_sub_le {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ d) :
    ‖ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ‖ ≤ √(Fintype.card d) * ε := by
  have hcoord (i : d) : ‖(ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ) i‖ ^ 2 ≤ ε ^ 2 := by
    have hξ : ε * (ε⁻¹ * ξ i) = ξ i := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (ε⁻¹ * ξ i)) hε.le
    have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (ε⁻¹ * ξ i)) hε
    rw [hξ] at h₁
    rw [mul_add, hξ, mul_one] at h₂
    simp only [PiLp.sub_apply, PiLp.smul_apply, latticePoint_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ‖ε • latticePoint (fun i ↦ ⌊ε⁻¹ * ξ i⌋) - ξ‖
      ≤ √(Fintype.card d * ε ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_)
        simp
    _ = √(Fintype.card d) * ε := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε.le]

/-- The index of the lattice cell `∏ᵢ [ε nᵢ, ε (nᵢ + 1))` containing `ξ`. -/
private noncomputable def cellIndex (ε : ℝ) (ξ : EuclideanSpace ℝ d) : d → ℤ := fun i ↦ ⌊ε⁻¹ * ξ i⌋

omit [Fintype d] in
private theorem measurable_cellIndex [Finite d] (ε : ℝ) : Measurable (cellIndex (d := d) ε) := by
  have := Fintype.ofFinite d
  exact Measurable.of_eval fun i ↦ Int.measurable_floor.comp (measurable_const.mul
    ((EuclideanSpace.proj i : EuclideanSpace ℝ d →L[ℝ] ℝ).continuous.measurable))

/-- Each lattice cell of mesh `ε` has volume `εᵈ`. -/
private theorem volume_cellIndex_preimage {ε : ℝ} (hε : 0 < ε) (n : d → ℤ) :
    volume (cellIndex (d := d) ε ⁻¹' {n}) = ENNReal.ofReal ε ^ Fintype.card d := by
  have hset : cellIndex (d := d) ε ⁻¹' {n} =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ico (ε * n i) (ε * (n i + 1)) := by
    ext ξ
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, mem_Ico, cellIndex, funext_iff,
      Int.floor_eq_iff]
    refine forall_congr' fun i ↦ ?_
    rw [le_inv_mul_iff₀ hε, inv_mul_lt_iff₀ hε]
  rw [hset, (PiLp.volume_preserving_ofLp d).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [mul_add]

/-- The integral of a function of the cell index is the sum of its values times `εᵈ`. -/
private theorem lintegral_comp_cellIndex {ε : ℝ} (hε : 0 < ε) (F : (d → ℤ) → ℝ≥0∞) :
    ∫⁻ ξ, F (cellIndex ε ξ) = ∑' n, F n * ENNReal.ofReal ε ^ Fintype.card d := by
  rw [← lintegral_map (measurable_of_countable F) (measurable_cellIndex ε), lintegral_countable']
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_cellIndex ε) (measurableSet_singleton n),
    volume_cellIndex_preimage hε]

variable {E : Type*} [NormedAddCommGroup E]

/-- A function bounded by `A (1 + ‖ξ‖) ^ (-r)`, `r ≥ 0`, sampled at the corner of the lattice cell
of mesh `ε ≤ ε₀` containing `ξ`, is bounded by `A (1 + √d ε₀) ^ r (1 + ‖ξ‖) ^ (-r)`. -/
private theorem norm_comp_smul_latticePoint_cellIndex_le {G : EuclideanSpace ℝ d → E} {A r : ℝ}
    (hr : 0 ≤ r) (hA : ∀ ξ, ‖G ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-r)) {ε ε₀ : ℝ} (hε : 0 < ε)
    (hεε₀ : ε ≤ ε₀) (ξ : EuclideanSpace ℝ d) :
    ‖G (ε • latticePoint (cellIndex ε ξ))‖ ≤
      A * (1 + √(Fintype.card d) * ε₀) ^ r * (1 + ‖ξ‖) ^ (-r) := by
  set q := ε • latticePoint (cellIndex ε ξ)
  set c := √(Fintype.card d) * ε₀
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (hε.le.trans hεε₀)
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hdist : ‖q - ξ‖ ≤ c := (norm_smul_latticePoint_floor_sub_le hε ξ).trans
    (mul_le_mul_of_nonneg_left hεε₀ (Real.sqrt_nonneg _))
  -- `1 + ‖ξ‖ ≤ (1 + c) (1 + ‖q‖)`, so the decay at `q` is controlled by the decay at `ξ`.
  have hle : (1 + ‖ξ‖) / (1 + c) ≤ 1 + ‖q‖ := by
    rw [div_le_iff₀ (by positivity)]
    have := norm_le_norm_add_norm_sub' ξ q
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg q]
  calc ‖G q‖ ≤ A * (1 + ‖q‖) ^ (-r) := hA q
    _ ≤ A * ((1 + ‖ξ‖) / (1 + c)) ^ (-r) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.2 hr)) hA0
    _ = A * (1 + c) ^ r * (1 + ‖ξ‖) ^ (-r) := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
          Real.rpow_neg (x := 1 + c) (by positivity), inv_inv]
        ring

/-- The samples `G (ε n)` at the points of a dilated integer lattice are absolutely summable when
`‖G ξ‖ ≤ A (1 + ‖ξ‖) ^ (-r)` for some `r` larger than the dimension. -/
theorem summable_norm_comp_smul_latticePoint {G : EuclideanSpace ℝ d → E} {A r : ℝ}
    (hr : (Fintype.card d : ℝ) < r) (hA : ∀ ξ, ‖G ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-r)) {ε : ℝ}
    (hε : 0 < ε) : Summable fun n : d → ℤ ↦ ‖G (ε • latticePoint n)‖ := by
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  have hint : Integrable fun ξ : EuclideanSpace ℝ d ↦
      A * (1 + √(Fintype.card d) * ε) ^ r * (1 + ‖ξ‖) ^ (-r) :=
    (integrable_one_add_norm (by rwa [finrank_euclideanSpace])).const_mul _
  -- The lower integral of the step function is the sum of the samples times `εᵈ`.
  have hlint := lintegral_comp_cellIndex hε fun n ↦ ‖G (ε • latticePoint n)‖ₑ
  rw [ENNReal.tsum_mul_right] at hlint
  have hfin : ∫⁻ ξ, ‖G (ε • latticePoint (cellIndex ε ξ))‖ₑ < ∞ := by
    refine (lintegral_mono fun ξ ↦ ?_).trans_lt hint.lintegral_lt_top
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_comp_smul_latticePoint_cellIndex_le hr0 hA hε le_rfl ξ)
  rw [hlint] at hfin
  have hne : ∑' n : d → ℤ, ‖G (ε • latticePoint n)‖ₑ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_mul (pow_ne_zero _ (ENNReal.ofReal_pos.2 hε).ne')] at hfin
    exact lt_irrefl _ hfin
  have hnn : Summable fun n : d → ℤ ↦ ‖G (ε • latticePoint n)‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using hne)
  simpa only [coe_nnNorm] using NNReal.summable_coe.2 hnn

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of the step function sampling `G` at the cell corners is the Riemann sum. -/
private theorem integral_comp_smul_latticePoint_cellIndex {G : EuclideanSpace ℝ d → E} {A r : ℝ}
    (hr : (Fintype.card d : ℝ) < r) (hA : ∀ ξ, ‖G ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-r)) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ ξ, G (ε • latticePoint (cellIndex ε ξ)) =
      ε ^ Fintype.card d • ∑' n : d → ℤ, G (ε • latticePoint n) := by
  set g : (d → ℤ) → E := fun n ↦ G (ε • latticePoint n)
  have hsum := summable_norm_comp_smul_latticePoint hr hA hε
  have hmap : Integrable g (volume.map (cellIndex (d := d) ε)) := by
    refine ⟨.of_discrete, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    simp only [Measure.map_apply (measurable_cellIndex ε) (measurableSet_singleton _),
      volume_cellIndex_preimage hε, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    simp only [g, ← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  rw [← integral_map (measurable_cellIndex ε).aemeasurable hmap.aestronglyMeasurable,
    integral_countable hmap, ← tsum_const_smul'' (ε ^ Fintype.card d)]
  refine tsum_congr fun n ↦ ?_
  rw [measureReal_def, Measure.map_apply (measurable_cellIndex ε) (measurableSet_singleton _),
    volume_cellIndex_preimage hε, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le]

/-- **Convergence of lattice Riemann sums.** Let `G` be continuous almost everywhere on
`EuclideanSpace ℝ d`, with `‖G ξ‖ ≤ A (1 + ‖ξ‖) ^ (-r)` for some `r` larger than the dimension.
Then the Riemann sums `εᵈ ∑ₙ G (ε n)` over the dilated integer lattice converge to `∫ G` as the
mesh `ε` tends to `0`. -/
theorem tendsto_pow_smul_tsum_comp_smul_latticePoint {G : EuclideanSpace ℝ d → E} {A r : ℝ}
    (hG : ∀ᵐ ξ, ContinuousAt G ξ) (hr : (Fintype.card d : ℝ) < r)
    (hA : ∀ ξ, ‖G ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-r)) :
    Tendsto (fun ε : ℝ ↦ ε ^ Fintype.card d • ∑' n : d → ℤ, G (ε • latticePoint n)) (𝓝[>] 0)
      (𝓝 (∫ ξ, G ξ)) := by
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hone : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  -- The step functions converge to `G` at its points of continuity, under a common bound.
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ A * (1 + √(Fintype.card d) * 1) ^ r * (1 + ‖ξ‖) ^ (-r))
    (F := fun ε ξ ↦ G (ε • latticePoint (cellIndex ε ξ))) (f := G) (l := 𝓝[>] (0 : ℝ))
    (.of_forall fun ε ↦ ((StronglyMeasurable.of_discrete
      (f := fun n ↦ G (ε • latticePoint n))).comp_measurable
        (measurable_cellIndex ε)).aestronglyMeasurable)
    ((hpos.and hone).mono fun ε hε ↦ .of_forall fun ξ ↦
      norm_comp_smul_latticePoint_cellIndex_le hr0 hA hε.1 hε.2 ξ)
    ((integrable_one_add_norm (by rwa [finrank_euclideanSpace])).const_mul _)
    (hG.mono fun ξ hξ ↦ hξ.tendsto.comp ?_)
  · refine hlim.congr' (hpos.mono fun ε hε ↦ ?_)
    exact integral_comp_smul_latticePoint_cellIndex hr hA hε
  · have h := tendsto_inv_smul_latticePoint_floor (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)) ξ
    simp only [inv_inv] at h
    exact h

end TauCeti
