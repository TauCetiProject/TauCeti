/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
public import TauCeti.Analysis.Fourier.Haar.PointwiseShift
public import TauCeti.Analysis.Fourier.Haar.Petermichl
public import TauCeti.Analysis.Fourier.Haar.Grid.Decay
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine

/-!
# Pointwise Petermichl shifts on the line

Petermichl shifts on a translated dyadic grid converge almost everywhere with independent
fine and coarse scale cutoffs. The local martingale limit on the unit interval transfers to
every top cell, and the countable partition of the line gives a common exceptional null set.
The coarse tail converges absolutely at every point. The resulting measurable limit belongs
to the same Bochner `Lᵖ` space with the product bound of the finite shifts.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl shifts on translated dyadic grids).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti

open _root_.TauCeti.unitInterval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem sum_petermichl_generations (f : I → X) (N : ℕ) (t : I) :
    (∑ ℓ ∈ Finset.range N, ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)),
      haarBlockGenerator 1 (fun j ↦ (-1 : ℝ) ^ j) (J - 1) t • haarCoeff f J) =
      petermichlPartialSum (fun n ↦ haarCoeff f (n + 1)) (2 ^ N - 1) t := by
  have hsum : (∑ ℓ ∈ Finset.range N, ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)),
      haarBlockGenerator 1 (fun j ↦ (-1 : ℝ) ^ j) (J - 1) t • haarCoeff f J) =
      ∑ J ∈ Finset.Ico 1 (2 ^ N),
        haarBlockGenerator 1 (fun j ↦ (-1 : ℝ) ^ j) (J - 1) t • haarCoeff f J := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) (by omega))]
  rw [hsum, Finset.sum_Ico_eq_sum_range, petermichlPartialSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [haarBlockGenerator_one_neg_one_pow, add_comm 1 n, Nat.add_sub_cancel]

variable [CompleteSpace X] {p : ℝ≥0∞}

private theorem ae_exists_tendsto_petermichl_on_cell
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) :
    ∀ᵐ x ∂volume.restrict (Ico (a + q • L) (a + q • L + L)), ∃ y : X,
      Tendsto (fun N ↦ ∑ ℓ ∈ Finset.range N,
        haarShiftGeneration petermichlGenerator (fun u ↦ f (L / 2 ^ ℓ * u))
          (a / (L / 2 ^ ℓ)) (x / (L / 2 ^ ℓ))) atTop (𝓝 y) := by
  let b := a + q • L
  let φ : I → ℝ := fun s ↦ b + L * (s : ℝ)
  have hφ := measurableEmbedding_unitInterval_add_mul b hL
  have hmap := map_volume_unitInterval_add_mul (b := b) hL
  have hg : MemLp (f ∘ φ) p volume := by
    rw [← hφ.memLp_map_measure_iff, hmap]
    exact (hf.restrict _).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨g, -, -, hlim⟩ := exists_ae_tendsto_petermichlPartialSum_haarCoeff hA hB hp hp_top hg
  have hindex : Tendsto (fun N : ℕ ↦ 2 ^ N - 1) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by
      simpa only [id_eq] using Nat.le_sub_one_of_lt (Nat.lt_two_pow_self (n := N))) tendsto_id
  apply (Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal L⁻¹ ≠ 0)).mp
  rw [← hmap, hφ.ae_map_iff]
  filter_upwards [hlim, unitInterval.ae_coe_lt_one] with t ht ht1
  refine ⟨g t, (ht.comp hindex).congr (fun N ↦ ?_)⟩
  dsimp only [Function.comp_apply]
  rw [← sum_petermichl_generations]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hoff : a / (L / 2 ^ ℓ) = b / (L / 2 ^ ℓ) + ((-(2 ^ ℓ * q) : ℤ) : ℝ) := by
    simp only [b, zsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hoff, haarShiftGeneration_add_intCast]
  simpa only [pow_one, ← neg_one_pow_eq_pow_mod_two, Function.comp_def, φ] using
    (haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff
      petermichlGenerator_eq_sum hL ℓ ht1 (hg.integrable hp)).symm

/-- On every translated dyadic grid of the line, the fine-scale Petermichl sums converge
almost everywhere for every Bochner `Lᵖ` input with finite real-sign randomized martingale
bounds. The offset and positive top-cell length are arbitrary. -/
theorem ae_exists_tendsto_sum_haarShiftGeneration_petermichl
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {L : ℝ} (hL : 0 < L) (a : ℝ) :
    ∀ᵐ x ∂volume, ∃ y : X, Tendsto (fun N ↦ ∑ ℓ ∈ Finset.range N,
      haarShiftGeneration petermichlGenerator (fun u ↦ f (L / 2 ^ ℓ * u))
        (a / (L / 2 ^ ℓ)) (x / (L / 2 ^ ℓ))) atTop (𝓝 y) := by
  rw [volume_eq_sum_restrict_Ico_add_zsmul a hL, Measure.ae_sum_iff]
  exact fun q ↦ ae_exists_tendsto_petermichl_on_cell hA hB hp hp_top hf hL a q

private theorem ae_exists_tendsto_sum_randomPetermichl_fine
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) :
    ∀ᵐ x ∂volume, ∃ y : X, Tendsto (fun N ↦ ∑ ℓ ∈ Finset.range N,
      randomHaarShiftGeneration petermichlGenerator f r (-1 - ℓ) ω x) atTop (𝓝 y) := by
  have h := ae_exists_tendsto_sum_haarShiftGeneration_petermichl hA hB hp hp_top hf
    (L := (2 : ℝ) ^ (-1 : ℤ) * r) (by positivity)
    (r * randomDyadicOffset ω (-1))
  simpa only [randomHaarShiftGeneration_eq_haarShiftGeneration petermichlGenerator f hr ω (-1)]
    using h

private theorem ae_exists_tendsto_sum_randomPetermichl
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) :
    ∀ᵐ x ∂volume, ∃ y : X, Tendsto (fun q : ℕ × ℕ ↦
      ∑ j ∈ Finset.Ico (-(q.1 : ℤ)) (q.2 : ℤ),
        randomHaarShiftGeneration petermichlGenerator f r j ω x)
      (atTop ×ˢ atTop) (𝓝 y) := by
  filter_upwards [ae_exists_tendsto_sum_randomPetermichl_fine hA hB hp hp_top hf hr ω]
    with x hx
  obtain ⟨y, hy⟩ := hx
  have hs := (summable_norm_randomHaarShiftGeneration_nat norm_petermichlGenerator_le
    support_petermichlGenerator_subset hp hp_top hf hr ω x).of_norm
  refine ⟨y + ∑' n : ℕ, randomHaarShiftGeneration petermichlGenerator f r n ω x,
    ((hy.comp tendsto_fst).add (hs.hasSum.tendsto_sum_nat.comp tendsto_snd)).congr
      (fun q ↦ ?_)⟩
  have hu : Finset.Ico (-(q.1 : ℤ)) (q.2 : ℤ) =
      Finset.Ico (-(q.1 : ℤ)) 0 ∪ Finset.Ico 0 (q.2 : ℤ) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hu, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.sum_Ico_neg_zero_eq_sum_range,
    ← zero_add (q.2 : ℤ), Finset.sum_Ico_int_add_eq_sum_range]
  simp only [zero_add, sub_eq_add_neg, add_comm (-1 : ℤ), Function.comp_apply]

/-- On every realization of a random dyadic line grid, Petermichl sums converge almost
everywhere to a Bochner `Lᵖ` function with the product martingale bound. Both integer scale
cutoffs vary independently. Real Banach fibres, including underlying real spaces of complex
targets, are allowed, and all randomized constants use real signs. -/
theorem exists_memLp_ae_tendsto_sum_randomHaarShiftGeneration_petermichl
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X} (hf : MemLp f p volume)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) :
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration petermichlGenerator f r j ω x)
        (atBot ×ˢ atTop) (𝓝 (g x)) := by
  let S : ℕ → ℝ → X := fun N x ↦ ∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    randomHaarShiftGeneration petermichlGenerator f r j ω x
  have hSm (N : ℕ) : AEStronglyMeasurable (S N) volume :=
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (stronglyMeasurable_randomHaarShiftGeneration measurable_petermichlGenerator
        hf.aestronglyMeasurable r j).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hlim := ae_exists_tendsto_sum_randomPetermichl hA hB hp hp_top hf hr ω
  have hd : Tendsto (fun n : ℕ ↦ (n, n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have hdiag : ∀ᵐ x ∂volume, ∃ y : X, Tendsto (fun N ↦ S N x) atTop (𝓝 y) := by
    filter_upwards [hlim] with x hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    simpa only [S, Function.comp_def] using hy.comp hd
  obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hSm hdiag
  have hb : eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume :=
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun N : ℕ ↦
      eLpNorm_sum_randomHaarShiftGeneration_le petermichlGenerator_eq_sum
        (by intro i _; simp [abs_pow]) hA hB hp hp_top hf hr ω (-(N : ℤ)) (N : ℤ))
      hSm hgm.aestronglyMeasurable hg
  refine ⟨g, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hb.trans_lt (by finiteness)), hb, ?_⟩
  have hto : Tendsto (fun z : ℤ ↦ z.toNat) atTop atTop :=
    tendsto_atTop.2 fun n ↦ eventually_atTop.2 ⟨n, fun z hz ↦ by omega⟩
  have hcut : Tendsto (fun q : ℤ × ℤ ↦ ((-q.1).toNat, q.2.toNat))
      (atBot ×ˢ atTop) (atTop ×ˢ atTop) :=
    ((hto.comp tendsto_neg_atBot_atTop).comp tendsto_fst).prodMk (hto.comp tendsto_snd)
  filter_upwards [hlim, hg] with x hx hgx
  obtain ⟨y, hy⟩ := hx
  have heq : y = g x := tendsto_nhds_unique
    (hy.comp hd) hgx
  rw [heq] at hy
  apply (hy.comp hcut).congr'
  filter_upwards [prod_mem_prod (eventually_le_atBot (0 : ℤ))
    (eventually_ge_atTop (0 : ℤ))] with q hq
  simp only [Function.comp_apply, Int.toNat_of_nonneg (neg_nonneg.mpr hq.1),
    Int.toNat_of_nonneg hq.2, neg_neg]

end TauCeti
