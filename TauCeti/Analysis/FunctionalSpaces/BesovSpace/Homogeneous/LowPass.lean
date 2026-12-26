/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Low-frequency parts in homogeneous Besov spaces

Let `n` be the dimension of `E`, and let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks
of a bump function `φ`. Let `s < n / p`, or `s = n / p` and `q = 1`
(`TauCeti.HomogeneousBesovSpace.RealizationCondition`, with `1 ≤ q`). This file shows that the
**low-frequency part** `∑_{j < m} Pⱼ u` of `u ∈ \dot B^s_{p,q}` converges in `L^∞`, with norm at
most `C 2^{m (n/p - s)} ‖u‖`.

By the Bernstein embedding (`TauCeti.HomogeneousBesovSpace.inclusionOfExponentLE`) the blocks of `u`
are the blocks of an element of `\dot B^{s - n/p}_{∞,q}`. Their norms in `L^∞` are summable over
`j < m`: geometrically when `s < n / p`, and by the definition of the seminorm when `s = n / p` and
`q = 1`. The convention `j < m` is that of `TauCeti.BesovSpace.lowPass`.

If `u` lies in the space `𝓢'_h` of `φ` (`TemperedDistribution.vanishingAtLowFrequencies`), then
`∑_{j ≤ a} Pⱼ u` is the low-pass truncation `Sₐ u` of `u` at frequency `2^a`. For `s < n / p` the
bound shows that `Sₐ u → 0` uniformly as `a → -∞`, and hence that `u` lies in the space `𝓢'_h` of
every bump function.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.lowPass`: the low-frequency part `∑_{j < m} Pⱼ u` in `L^∞`, and
  `TauCeti.HomogeneousBesovSpace.lowPassL`, the same as a bounded linear map.
* `TauCeti.HomogeneousBesovSpace.hasSum_block_inclusionOfExponentLE_lowPass` and
  `TauCeti.HomogeneousBesovSpace.hasSum_lowPass`: the convergence of the series, in `L^∞` and in
  the tempered distributions.
* `TauCeti.HomogeneousBesovSpace.exists_norm_lowPass_le`: the bound `C 2^{m (n/p - s)} ‖u‖`.
* `TauCeti.HomogeneousBesovSpace.coe_lowPass_add_one`: the recursion in the cut-off `m`.
* `TauCeti.HomogeneousBesovSpace.coe_lowPass_of_mem_vanishingAtLowFrequencies`: the low-frequency
  part is the Fourier truncation if `u` vanishes at low frequencies.
* `TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le`: for
  `s < n / p` the low-pass truncations of `u ∈ 𝓢'_h` are bounded, by `C 2^{a (n/p - s)} ‖u‖`, with
  `C` independent of `q`.
* `TemperedDistribution.MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_lt`: `u` vanishes at
  low frequencies for every bump function once it does for one.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory TemperedDistribution Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (F φ p) in
/-- For `s < 0`, or `s = 0` and `q = 1`, the norms `‖Pⱼ u‖_p` are summable over `j < m`, with sum at
most `K 2^{-ms} ‖u‖`: geometrically when `s < 0`, and when `s = 0`, `q = 1` because the block norms
sum to `‖u‖`. -/
private theorem exists_summable_norm_block_and_tsum_le (hs : s < 0 ∨ (s = 0 ∧ q ≤ 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : HomogeneousBesovSpace F φ s p q) (m : ℤ),
      Summable (fun k : ℕ ↦ ‖u.block (m - 1 - k)‖) ∧
        ∑' k : ℕ, ‖u.block (m - 1 - k)‖ ≤ K * 2 ^ (-s * m) * ‖u‖ := by
  rcases hs with hs | ⟨rfl, hq⟩
  · -- `‖P_{m-1-k} u‖_p ≤ 2^{-(m-1-k)s} ‖u‖`, and `2^s < 1`.
    set r : ℝ := 2 ^ s
    have hr0 : 0 ≤ r := by positivity
    have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
    have hle (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) (k : ℕ) :
        ‖u.block (m - 1 - k)‖ ≤ r * 2 ^ (-s * m) * ‖u‖ * r ^ k := by
      have hw : r * 2 ^ (-s * m) * r ^ k * 2 ^ (s * (m - 1 - k : ℤ)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        convert Real.rpow_zero (2 : ℝ) using 2
        push_cast
        ring
      calc ‖u.block (m - 1 - k)‖
          = r * 2 ^ (-s * m) * r ^ k * (2 ^ (s * (m - 1 - k : ℤ)) * ‖u.block (m - 1 - k)‖) := by
            rw [← mul_assoc, hw, one_mul]
        _ ≤ r * 2 ^ (-s * m) * r ^ k * ‖u‖ := by
            gcongr
            exact rpow_mul_norm_block_le u _
        _ = _ := by ring
    have hgeom := hasSum_geometric_of_lt_one hr0 hr
    refine ⟨r * (1 - r)⁻¹, mul_nonneg hr0 (inv_nonneg.2 (by linarith)), fun u m ↦ ?_⟩
    have hb := hgeom.mul_left (r * 2 ^ (-s * m) * ‖u‖)
    have hsum := hb.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle u m)
    exact ⟨hsum, (hsum.tsum_le_tsum (hle u m) hb.summable).trans_eq (by rw [hb.tsum_eq]; ring)⟩
  · -- For `s = 0` and `q = 1` the block norms sum to `‖u‖`.
    obtain rfl : q = 1 := le_antisymm hq Fact.out
    have hinj (m : ℤ) : Function.Injective fun k : ℕ ↦ m - 1 - (k : ℤ) := fun a b hab ↦ by
      dsimp at hab
      omega
    refine ⟨1, zero_le_one, fun u m ↦ ?_⟩
    have hsum : Summable fun j : ℤ ↦ ‖u.block j‖ := by
      simpa [norm_weightedBlocks_apply] using (memℓp_gen_iff (by simp)).1 u.weightedBlocks.memℓp
    refine ⟨hsum.comp_injective (hinj m), ?_⟩
    simpa [norm_eq_tsum_rpow ENNReal.one_ne_top u] using
      (hsum.comp_injective (hinj m)).tsum_le_tsum_of_inj _ (hinj m) (fun _ _ ↦ norm_nonneg _)
        (fun _ ↦ le_rfl) hsum

/-- **The low-frequency part `∑_{j < m} Pⱼ u`** of an element of `\dot B^s_{p,q}`, as a bounded
function. The blocks of `u` are bounded functions by the Bernstein embedding. For `s < n / p`, or
`s = n / p` and `q = 1`, the series converges in `L^∞`
(`TauCeti.HomogeneousBesovSpace.hasSum_block_inclusionOfExponentLE_lowPass`). -/
def lowPass (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) : Lp F ∞ (volume : Measure E) :=
  ∑' k : ℕ, (inclusionOfExponentLE F φ q le_top u).block (m - 1 - k)

/-- Unfolding `TauCeti.HomogeneousBesovSpace.lowPass`. -/
theorem lowPass_eq_tsum (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    u.lowPass m = ∑' k : ℕ, (inclusionOfExponentLE F φ q le_top u).block (m - 1 - k) := (rfl)

@[simp]
theorem lowPass_zero (m : ℤ) : (0 : HomogeneousBesovSpace F φ s p q).lowPass m = 0 := by
  simp only [lowPass_eq_tsum, map_zero, block_zero, tsum_zero]

@[simp]
theorem lowPass_neg (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (-u).lowPass m = -u.lowPass m := by
  simp only [lowPass_eq_tsum, map_neg, block_neg, tsum_neg]

@[simp]
theorem lowPass_smul (c : ℂ) (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (c • u).lowPass m = c • u.lowPass m := by
  simp only [lowPass_eq_tsum, map_smul, block_smul, tsum_const_smul'']

variable (F φ) in
private theorem exists_hasSum_and_norm_lowPass_le (hs : RealizationCondition E s p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousBesovSpace F φ s p q) (m : ℤ),
      HasSum (fun k : ℕ ↦ (inclusionOfExponentLE F φ q le_top u).block (m - 1 - k))
        (u.lowPass m) ∧
      ‖u.lowPass m‖ ≤ C * 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * m) * ‖u‖ := by
  obtain ⟨C, hC, hB⟩ := exists_norm_inclusionOfExponentLE_le F φ (le_top : p ≤ ∞)
  have hs' : s - Module.finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) < 0 ∨
      (s - Module.finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 0 ∧ q ≤ 1) := by
    simpa only [ENNReal.toReal_top, inv_zero, sub_zero, sub_neg, sub_eq_zero] using hs
  obtain ⟨K, hK, h⟩ := exists_summable_norm_block_and_tsum_le F φ ∞ hs'
  simp only [ENNReal.toReal_top, inv_zero, sub_zero, neg_sub] at h
  refine ⟨K * C, mul_nonneg hK hC, fun u m ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := h (inclusionOfExponentLE F φ q le_top u) m
  refine ⟨hsum.of_norm.hasSum, (norm_tsum_le_tsum_norm hsum).trans (hle.trans ?_)⟩
  calc _ ≤ K * 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * m) * (C * ‖u‖) := by
        gcongr
        exact hB u
    _ = _ := by ring

/-- **The low-frequency part converges in `L^∞`** below the critical regularity: it is the sum
`∑_{k ≥ 0} P_{m - 1 - k} u`, whose terms are the blocks of the image of `u` under the Bernstein
embedding into `\dot B^{s - n/p}_{∞,q}`. -/
theorem hasSum_block_inclusionOfExponentLE_lowPass (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    HasSum (fun k : ℕ ↦ (inclusionOfExponentLE F φ q le_top u).block (m - 1 - k))
      (u.lowPass m) := by
  obtain ⟨_, -, h⟩ := exists_hasSum_and_norm_lowPass_le F φ hs
  exact (h u m).1

/-- Below the critical regularity the low-frequency part is the sum `∑_{k ≥ 0} P_{m - 1 - k} u`,
in the tempered distributions. -/
theorem hasSum_lowPass (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    HasSum (fun k : ℕ ↦ (u.block (m - 1 - k) : 𝓢'(E, F))) (u.lowPass m : 𝓢'(E, F)) := by
  simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply, coe_block,
    toDistr_inclusionOfExponentLE] using
    (hasSum_block_inclusionOfExponentLE_lowPass hs u m).map
      (Lp.toTemperedDistributionCLM F volume ∞) (Lp.toTemperedDistributionCLM F volume ∞).continuous

variable (F φ) in
/-- **Bernstein's bound for the low-frequency part.** For `s < n / p`, or `s = n / p` and `q = 1`,
there is `C` with `‖∑_{j < m} Pⱼ u‖_∞ ≤ C 2^{m (n/p - s)} ‖u‖` for all `u ∈ \dot B^s_{p,q}` and
`m ∈ ℤ`. -/
theorem exists_norm_lowPass_le (hs : RealizationCondition E s p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HomogeneousBesovSpace F φ s p q) (m : ℤ),
      ‖u.lowPass m‖ ≤ C * 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * m) * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_hasSum_and_norm_lowPass_le F φ hs
  exact ⟨C, hC, fun u m ↦ (h u m).2⟩

/-- The low-frequency part is additive below the critical regularity. -/
theorem lowPass_add (hs : RealizationCondition E s p q)
    (u v : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (u + v).lowPass m = u.lowPass m + v.lowPass m :=
  (hasSum_block_inclusionOfExponentLE_lowPass hs (u + v) m).unique <| by
    simpa only [map_add, block_add] using (hasSum_block_inclusionOfExponentLE_lowPass hs u m).add
      (hasSum_block_inclusionOfExponentLE_lowPass hs v m)

/-- The low-frequency part of a difference, below the critical regularity. -/
theorem lowPass_sub (hs : RealizationCondition E s p q)
    (u v : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (u - v).lowPass m = u.lowPass m - v.lowPass m := by
  rw [sub_eq_add_neg, lowPass_add hs, lowPass_neg, ← sub_eq_add_neg]

/-- **The recursion in the cut-off**: `∑_{j < m + 1} Pⱼ u = ∑_{j < m} Pⱼ u + Pₘ u`. -/
theorem coe_lowPass_add_one (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) (m : ℤ) :
    (u.lowPass (m + 1) : 𝓢'(E, F)) = u.lowPass m + u.block m := by
  refine (hasSum_lowPass hs u (m + 1)).unique ((hasSum_nat_add_iff' 1).1 ?_)
  simpa [sub_sub, add_comm] using hasSum_lowPass hs u m

variable (F φ s p q) in
/-- **The low-frequency part `u ↦ ∑_{j < m} Pⱼ u`** as a bounded linear map
`\dot B^s_{p,q} → L^∞`, below the critical regularity. -/
def lowPassL (hs : RealizationCondition E s p q) (m : ℤ) :
    HomogeneousBesovSpace F φ s p q →L[ℂ] Lp F ∞ (volume : Measure E) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := u.lowPass m
      map_add' u v := lowPass_add hs u v m
      map_smul' c u := lowPass_smul c u m } <| by
    obtain ⟨_, -, h⟩ := exists_norm_lowPass_le F φ hs
    exact ⟨_, fun u ↦ h u m⟩

@[simp]
theorem lowPassL_apply (hs : RealizationCondition E s p q) (m : ℤ)
    (u : HomogeneousBesovSpace F φ s p q) : lowPassL F φ s p q hs m u = u.lowPass m := (rfl)

/-- **The low-frequency part is the Fourier truncation** `𝓕⁻ (φ (2^{-(m-1)} ·) 𝓕 u)` when the
distribution of `u` vanishes at low frequencies, as it does for the realisation of a class in
`\dot B^s_{p,q}`. -/
theorem coe_lowPass_of_mem_vanishingAtLowFrequencies (hs : RealizationCondition E s p q)
    {u : HomogeneousBesovSpace F φ s p q} (hu : u.toDistr ∈ vanishingAtLowFrequencies F φ)
    (m : ℤ) : (u.lowPass m : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) : ℂ)) u.toDistr := by
  have h := (hasSum_lowPass hs u m).tendsto_sum_Ioc_atBot (f := fun j ↦ (u.block j : 𝓢'(E, F)))
  have h' := (tendsto_const_nhds (x := fourierMultiplierCLM F
    (fun ξ ↦ (φ (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) : ℂ)) u.toDistr)).sub
      ((mem_vanishingAtLowFrequencies_iff φ).1 hu)
  rw [sub_zero] at h'
  refine tendsto_nhds_unique h (h'.congr' ?_)
  filter_upwards [eventually_le_atBot (m - 1)] with a ha
  have hsum := congr($(sum_homogeneousLittlewoodPaleyBlock_Ioc (F := F) φ ha) u.toDistr)
  simp only [coe_block]
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply] using hsum.symm

end TauCeti.HomogeneousBesovSpace

open Module

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Low-pass truncations below the critical order.** Let `s < n/p`, where `n` is the dimension
of `E` and `n/∞ = 0`. There is `C` such that for every `q`, every `u ∈ \dot B^s_{p,q}` in `𝓢'_h` and
every `a ∈ ℤ` the low-pass truncation of `u` at frequency `2^a` is a bounded function, of `L^∞` norm
at most `C 2^{a (n/p - s)} ‖u‖`. In particular the truncations tend to `0` uniformly as
`a → -∞`. -/
theorem TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) (hs : s < finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : HomogeneousBesovSpace F φ s p q),
      u.toDistr ∈ vanishingAtLowFrequencies F φ → ∀ a : ℤ,
        ∃ w : Lp F ∞ (volume : Measure E),
          fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u.toDistr = w ∧
            ‖w‖ ≤ C * 2 ^ ((finrank ℝ E * p.toReal⁻¹ - s) * a) * ‖u‖ := by
  have hs' : RealizationCondition E s p ∞ := .inl hs
  -- `C` is independent of `q` because `\dot B^s_{p,q} ⊆ \dot B^s_{p,∞}` has norm at most one.
  obtain ⟨C, hC0, hC⟩ := exists_norm_lowPass_le F φ hs'
  refine ⟨C * 2 ^ (finrank ℝ E * p.toReal⁻¹ - s), by positivity, fun {q} _ u hu a ↦
    ⟨(inclusion F φ s p le_top u).lowPass (a + 1), ?_, (hC _ _).trans ?_⟩⟩
  · simpa using (coe_lowPass_of_mem_vanishingAtLowFrequencies hs'
      (u := inclusion F φ s p le_top u) (by simpa using hu) (a + 1)).symm
  · calc _ ≤ C * 2 ^ ((finrank ℝ E * p.toReal⁻¹ - s) * (a + 1 : ℤ)) * ‖u‖ := by
          gcongr
          exact norm_inclusion_le le_top u
      _ = _ := by
          rw [Int.cast_add, Int.cast_one, mul_add, mul_one, Real.rpow_add two_pos]
          ring

/-- **Below the critical order, membership of a Besov distribution in `𝓢'_h` does not depend on the
bump function.** Let `s < n/p`, where `n` is the dimension of `E` and `n/∞ = 0`. If
`u ∈ \dot B^s_{p,q}` lies in the space `𝓢'_h` of the bump function `φ`, then it lies in the space
`𝓢'_h` of every bump function `φ'`. -/
theorem TemperedDistribution.MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_lt
    {φ : ContDiffBump (0 : E)} {q : ℝ≥0∞} {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < finrank ℝ E * p.toReal⁻¹) (hφ : u ∈ vanishingAtLowFrequencies F φ)
    (φ' : ContDiffBump (0 : E)) : u ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨C, -, hC⟩ :=
    TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (F := F) φ hs
  have hv := (hu.mono (le_top : q ≤ ∞)).toDistr_toHomogeneousBesovSpace
  choose w hw hwn using hC (hu.mono (le_top : q ≤ ∞)).toHomogeneousBesovSpace (hv.symm ▸ hφ)
  rw [hv] at hw
  refine mem_vanishingAtLowFrequencies_of_tendsto_Lp hw (squeeze_zero_norm hwn ?_) φ'
  have h : Tendsto (fun a : ℤ ↦ (2 : ℝ) ^ ((finrank ℝ E * p.toReal⁻¹ - s) * a)) atBot (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (Tendsto.const_mul_atBot (sub_pos.2 hs)
        (tendsto_intCast_atBot_iff.2 tendsto_id))
  simpa using (h.const_mul C).mul_const _
