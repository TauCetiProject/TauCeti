/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.HaarMeasure
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.DyadicWeight
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Embeddings of inhomogeneous Besov spaces

This file establishes the fundamental continuous embeddings of the inhomogeneous Besov scale
`B^s_{p,q}` (`TauCeti.BesovSpace`): monotonicity in the smoothness and fine indices, the Bernstein
embedding in the integrability exponent, and the comparisons with the Lebesgue spaces `Lᵖ`.

## Main declarations

* `TemperedDistribution.MemBesov.mono` and `TauCeti.BesovSpace.inclusion`:
  `B^s_{p,q} ⊆ B^{s'}_{p,q'}` with norm at most `1` for `s' ≤ s` and `q ≤ q'`.
* `TemperedDistribution.MemBesov.of_lt` and `TauCeti.BesovSpace.inclusionOfLT`:
  `B^s_{p,q} ⊆ B^{s'}_{p,q'}` for `s' < s` and arbitrary `q, q'` (`q' ≠ 0` at the predicate level,
  `1 ≤ q, q'` for the bundled map), with norm at most `(1 - 2^{s' - s})⁻¹`.
* `TemperedDistribution.MemBesov.mono_exponent` and `TauCeti.BesovSpace.inclusionOfExponentLE`:
  the Bernstein embedding `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}` for `p ≤ r` in dimension `n`,
  bounded uniformly in `s` and `q` (`TauCeti.BesovSpace.exists_norm_inclusionOfExponentLE_le`).
  The Fourier transform of each block `Δⱼ u` is carried by the ball of radius `2^j φ.rOut`, so
  Bernstein's inequality bounds its `Lʳ` norm by `C 2^{j n (1/p - 1/r)}` times its `Lᵖ` norm, with
  `C` independent of `j` and `u` (`TauCeti.BesovSpace.exists_eLpNorm_block_le`).
* `MeasureTheory.Lp.memBesov` and `TauCeti.BesovSpace.ofLpCLM`: the continuous inclusion
  `Lᵖ ⊆ B^0_{p,∞}` for `1 ≤ p ≤ ∞`, bounded uniformly in `p`
  (`TauCeti.BesovSpace.exists_norm_ofLpCLM_le`).
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_zero_one`: the endpoint embedding
  `B^0_{p,1} ⊆ Lᵖ` with `‖f‖_p ≤ ‖u‖`.
* `TauCeti.BesovSpace.toLpCLM`: the continuous inclusion `B^s_{p,q} ⊆ Lᵖ` for `s > 0`, with norm
  at most `(1 - 2^{-s})⁻¹`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Proposition 2.71.
* H. Triebel, *Theory of Function Spaces*, Sections 2.3 and 2.7.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

section MemBesov

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Monotonicity of the Besov scale.** `B^s_{p,q} ⊆ B^{s'}_{p,q'}` for `s' ≤ s` and `q ≤ q'`. -/
theorem MemBesov.mono {u : 𝓢'(E, F)} {s' : ℝ} {q' : ℝ≥0∞} (hu : u.MemBesov φ s p q)
    (hs : s' ≤ s) (hq : q ≤ q') : u.MemBesov φ s' p q' := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  exact memBesov_iff.2 ⟨f, hf, hmem.two_rpow_mul_mono hs hq⟩

/-- **Strict monotonicity of the Besov scale.** `B^s_{p,q} ⊆ B^{s'}_{p,q'}` for `s' < s`, every
`q` and every `q' ≠ 0`: the weighted blocks for `s'` decay geometrically. -/
theorem MemBesov.of_lt {u : 𝓢'(E, F)} {s' : ℝ} {q' : ℝ≥0∞} (hu : u.MemBesov φ s p q)
    (hs : s' < s) (hq' : q' ≠ 0) : u.MemBesov φ s' p q' := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  exact memBesov_iff.2 ⟨f, hf, hmem.two_rpow_mul_of_lt hs hq'⟩

/-- **The Bernstein embedding.** For `p ≤ r`, `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}`, where `n`
is the dimension of `E` and `1/∞ = 0`: raising the integrability exponent of the blocks from `p`
to `r` costs `n (1/p - 1/r)` orders of smoothness. -/
theorem MemBesov.mono_exponent {u : 𝓢'(E, F)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hu : u.MemBesov φ s p q) (hpr : p ≤ r) :
    u.MemBesov φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q := by
  obtain ⟨C, _, hB⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_le φ hpr
  set a : ℝ := Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  choose g hg hgf using fun j ↦ hB j u (f j) (hf j)
  refine memBesov_iff.2 ⟨g, hg, (hmem.const_mul C).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_sub_mul_mul_rpow_mul two_pos s a j]
  exact (mul_le_mul_of_nonneg_left (hgf j) (by positivity)).trans_eq (by ring)

end MemBesov

end TemperedDistribution

/-- **Inclusion of `Lᵖ` in `B^0_{p,∞}`.** Every `f ∈ Lᵖ` has Littlewood–Paley blocks bounded in
`Lᵖ` uniformly in `j`, so `(f : 𝓢'(E, F))` lies in `B^0_{p,∞}`. -/
theorem MeasureTheory.Lp.memBesov {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure E)) (φ : ContDiffBump (0 : E)) :
    (f : 𝓢'(E, F)).MemBesov φ 0 p ∞ := by
  obtain ⟨C, hC⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  choose g hg hgC using fun j ↦ hC j f
  refine TemperedDistribution.memBesov_iff.2 ⟨g, hg, memℓp_infty ⟨C * ‖f‖, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  simpa using hgC j

namespace TauCeti.BesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

section Inclusion

variable {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]

/-- For `s' ≤ s` and `q ≤ q'`, the `B^{s'}_{p,q'}` norm of a distribution is at most its
`B^s_{p,q}` norm. -/
private theorem norm_le_of_toDistr_eq_of_le (hs : s' ≤ s) (hq : q ≤ q')
    {u : BesovSpace F φ s p q} {v : BesovSpace F φ s' p q'} (h : u.toDistr = v.toDistr) :
    ‖v‖ ≤ ‖u‖ := by
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  refine lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hq fun j ↦ ?_
  rw [norm_weightedBlocks_apply, norm_weightedBlocks_apply, block_eq_of_toDistr_eq h j]
  gcongr
  exact one_le_two

/-- For `s' < s`, the `B^{s'}_{p,q'}` norm of a distribution is at most `(1 - 2^{s' - s})⁻¹` times
its `B^s_{p,q}` norm: the weighted blocks for `s'` decay geometrically. -/
private theorem norm_le_of_toDistr_eq_of_lt (hs : s' < s) {u : BesovSpace F φ s p q}
    {v : BesovSpace F φ s' p q'} (h : u.toDistr = v.toDistr) :
    ‖v‖ ≤ (1 - 2 ^ (s' - s))⁻¹ * ‖u‖ := by
  rw [← norm_weightedBlocks, mul_comm]
  refine lp.norm_le_of_norm_le_geometric
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)) fun j ↦ ?_
  rw [norm_weightedBlocks_apply, ← block_eq_of_toDistr_eq h,
    ← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s j, mul_assoc, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left (rpow_mul_norm_block_le u j) (by positivity)

variable (F φ p) in
/-- **Monotonicity of the Besov scale.** For `s' ≤ s` and `q ≤ q'`, `B^s_{p,q} ⊆ B^{s'}_{p,q'}`
with `‖u‖_{B^{s'}_{p,q'}} ≤ ‖u‖_{B^s_{p,q}}`. -/
def inclusion (hs : s' ≤ s) (hq : q ≤ q') : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s' p q' :=
  LinearMap.mkContinuous
    { toFun u := (u.memBesov_toDistr.mono hs hq).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) }
    1 fun _ ↦ (norm_le_of_toDistr_eq_of_le hs hq (by simp)).trans_eq (one_mul _).symm

@[simp]
theorem toDistr_inclusion (hs : s' ≤ s) (hq : q ≤ q') (u : BesovSpace F φ s p q) :
    (inclusion F φ p hs hq u).toDistr = u.toDistr := by simp [inclusion]

@[simp]
theorem block_inclusion (hs : s' ≤ s) (hq : q ≤ q') (u : BesovSpace F φ s p q) (j : ℕ) :
    (inclusion F φ p hs hq u).block j = u.block j :=
  block_eq_of_toDistr_eq (toDistr_inclusion hs hq u) j

theorem norm_inclusion_le (hs : s' ≤ s) (hq : q ≤ q') (u : BesovSpace F φ s p q) :
    ‖inclusion F φ p hs hq u‖ ≤ ‖u‖ :=
  norm_le_of_toDistr_eq_of_le hs hq (toDistr_inclusion hs hq u).symm

variable (F φ p q q') in
/-- **Strict monotonicity of the Besov scale.** For `s' < s` and arbitrary fine indices `q, q'`,
`B^s_{p,q} ⊆ B^{s'}_{p,q'}` with `‖u‖_{B^{s'}_{p,q'}} ≤ (1 - 2^{s' - s})⁻¹ ‖u‖_{B^s_{p,q}}`: a
loss of smoothness absorbs every change of the fine index. -/
def inclusionOfLT (hs : s' < s) : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s' p q' :=
  LinearMap.mkContinuous
    { toFun u := (u.memBesov_toDistr.of_lt hs (zero_lt_one.trans_le Fact.out).ne').toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) }
    (1 - 2 ^ (s' - s))⁻¹ fun _ ↦ norm_le_of_toDistr_eq_of_lt hs (by simp)

@[simp]
theorem toDistr_inclusionOfLT (hs : s' < s) (u : BesovSpace F φ s p q) :
    (inclusionOfLT F φ p q q' hs u).toDistr = u.toDistr := by simp [inclusionOfLT]

@[simp]
theorem block_inclusionOfLT (hs : s' < s) (u : BesovSpace F φ s p q) (j : ℕ) :
    (inclusionOfLT F φ p q q' hs u).block j = u.block j :=
  block_eq_of_toDistr_eq (toDistr_inclusionOfLT hs u) j

theorem norm_inclusionOfLT_le (hs : s' < s) (u : BesovSpace F φ s p q) :
    ‖inclusionOfLT F φ p q q' hs u‖ ≤ (1 - 2 ^ (s' - s))⁻¹ * ‖u‖ :=
  norm_le_of_toDistr_eq_of_lt hs (toDistr_inclusionOfLT hs u).symm

end Inclusion

section PositiveSmoothness

open Filter

/-- **The endpoint embedding `B^0_{p,1} ⊆ Lᵖ`.** Every `u ∈ B^0_{p,1}` is the tempered distribution
of an `Lᵖ` function `f` with `‖f‖_p ≤ ‖u‖`. -/
theorem exists_toDistr_eq_and_norm_le_of_zero_one (u : BesovSpace F φ 0 p 1) :
    ∃ f : Lp F p (volume : Measure E), u.toDistr = f ∧ ‖f‖ ≤ ‖u‖ := by
  -- The `B^0_{p,1}` norm is `∑ⱼ ‖Δⱼ u‖_p`, so the series `f = ∑ⱼ Δⱼ u` converges absolutely in
  -- `Lᵖ`, and it represents `u` by the Littlewood–Paley reconstruction `u = ∑ⱼ Δⱼ u` in `𝓢'(E, F)`.
  have hnorm : HasSum (fun j ↦ ‖u.block j‖) ‖u‖ := by
    simpa using hasSum_norm ENNReal.one_ne_top u
  have hsum := hnorm.summable.of_norm
  refine ⟨∑' j, u.block j, tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ u.toDistr) ?_,
    tsum_of_norm_bounded hnorm fun _ ↦ le_rfl⟩
  simpa [Function.comp_def] using (hsum.hasSum.map (Lp.toTemperedDistributionCLM F volume p)
    (ContinuousLinearMap.continuous _)).tendsto_sum_nat

variable [Fact (1 ≤ q)]

/-- For `0 < s`, the Littlewood–Paley blocks of `u ∈ B^s_{p,q}` sum in `Lᵖ` to a function of norm
at most `(1 - 2^{-s})⁻¹ ‖u‖` representing `u.toDistr`. -/
private theorem exists_hasSum_block_and_norm_le (hs : 0 < s) (u : BesovSpace F φ s p q) :
    ∃ f : Lp F p (volume : Measure E), HasSum u.block f ∧ (f : 𝓢'(E, F)) = u.toDistr ∧
      ‖f‖ ≤ (1 - 2 ^ (-s))⁻¹ * ‖u‖ := by
  have hr : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have hbound (j : ℕ) : ‖u.block j‖ ≤ ‖u‖ * (2 ^ (-s)) ^ j :=
    (u.norm_block_le j).trans_eq (mul_comm _ _)
  have hgeom := (summable_geometric_of_lt_one (by positivity) hr).mul_left ‖u‖
  have hsum : Summable u.block :=
    (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound).of_norm
  refine ⟨∑' j, u.block j, hsum.hasSum, ?_, ?_⟩
  · refine tendsto_nhds_unique ?_ (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)
    have hlim := (hsum.hasSum.map (Lp.toTemperedDistributionCLM F volume p)
      (Lp.toTemperedDistributionCLM F volume p).continuous).tendsto_sum_nat
    simpa [Function.comp_def, coe_block] using hlim
  · calc ‖∑' j, u.block j‖ ≤ ∑' j, ‖u‖ * (2 ^ (-s)) ^ j :=
          tsum_of_norm_bounded hgeom.hasSum hbound
      _ = (1 - 2 ^ (-s))⁻¹ * ‖u‖ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr, mul_comm]

variable (F φ p q) in
/-- **The inclusion `B^s_{p,q} ⊆ Lᵖ` for `s > 0`.** For positive smoothness `s > 0`, the blocks
`Δⱼ u` of `u ∈ B^s_{p,q}` sum absolutely in `Lᵖ` to a function representing `u.toDistr`, of `Lᵖ`
norm at most `(1 - 2^{-s})⁻¹ ‖u‖`. -/
def toLpCLM (hs : 0 < s) : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := (exists_hasSum_block_and_norm_le hs u).choose
      map_add' u v := Lp.toTemperedDistribution_injective <| by
        simp [(exists_hasSum_block_and_norm_le hs _).choose_spec.2.1]
      map_smul' c u := Lp.toTemperedDistribution_injective <| by
        simp [(exists_hasSum_block_and_norm_le hs _).choose_spec.2.1] }
    (1 - 2 ^ (-s))⁻¹ fun u ↦ (exists_hasSum_block_and_norm_le hs u).choose_spec.2.2

/-- The `Lᵖ` representative `toLpCLM F φ p q hs u` realises `u.toDistr`. -/
@[simp] theorem coe_toLpCLM (hs : 0 < s) (u : BesovSpace F φ s p q) :
    (toLpCLM F φ p q hs u : 𝓢'(E, F)) = u.toDistr :=
  (exists_hasSum_block_and_norm_le hs u).choose_spec.2.1

/-- For any additive Haar measure `μ`, each element of `B^s_{p,q}` with `s > 0` is represented
by a function in `Lᵖ(μ; F)`. -/
theorem exists_toTemperedDistribution_eq_toDistr (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : 0 < s) (w : BesovSpace F φ s p q) :
    ∃ f : Lp F p μ, (f : 𝓢'(E, F)) = w.toDistr := by
  obtain ⟨_, hC⟩ := Lp.exists_toTemperedDistribution_eq_and_norm_le (F := F) (p := p) volume μ
  obtain ⟨f, hf, -⟩ := hC (toLpCLM F φ p q hs w)
  exact ⟨f, hf.trans (coe_toLpCLM hs w)⟩

/-- For `s > 0`, the blocks `Δⱼ u` sum in `Lᵖ` to `toLpCLM F φ p q hs u`. -/
theorem hasSum_block (hs : 0 < s) (u : BesovSpace F φ s p q) :
    HasSum u.block (toLpCLM F φ p q hs u) :=
  (exists_hasSum_block_and_norm_le hs u).choose_spec.1

/-- For `s > 0`, the sequence of blocks `Δⱼ u` is summable in `Lᵖ`. -/
theorem summable_block (hs : 0 < s) (u : BesovSpace F φ s p q) : Summable u.block :=
  (hasSum_block hs u).summable

/-- Pointwise `Lᵖ` norm bound `‖toLpCLM u‖_p ≤ (1 - 2^{-s})⁻¹ ‖u‖` for `s > 0`. -/
theorem norm_toLpCLM_apply_le (hs : 0 < s) (u : BesovSpace F φ s p q) :
    ‖toLpCLM F φ p q hs u‖ ≤ (1 - 2 ^ (-s))⁻¹ * ‖u‖ :=
  (exists_hasSum_block_and_norm_le hs u).choose_spec.2.2

/-- Operator norm bound `‖toLpCLM‖ ≤ (1 - 2^{-s})⁻¹` for `s > 0`, independent of `p` and `q`. -/
theorem norm_toLpCLM_le (hs : 0 < s) : ‖toLpCLM F φ p q hs‖ ≤ (1 - 2 ^ (-s))⁻¹ :=
  LinearMap.mkContinuous_norm_le _
    (inv_nonneg.2 (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos_of_nonneg hs.le)))) _

end PositiveSmoothness

section Bernstein

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- For `p ≤ r` there is `C`, independent of `s` and `q`, such that the
`B^{s - n (1/p - 1/r)}_{r,q}` norm of a distribution is at most `C` times its `B^s_{p,q}` norm. -/
private theorem exists_norm_le_of_toDistr_eq_of_exponent_le (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : BesovSpace F φ s p q}
      {v : BesovSpace F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q},
      u.toDistr = v.toDistr → ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hB⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_le φ hpr
  refine ⟨C, hC, ?_⟩
  intro s q _ u v h
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  calc ‖v.weightedBlocks‖ ≤ ‖(C : ℂ) • u.weightedBlocks‖ :=
        lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ ?_
    _ = C * ‖u.weightedBlocks‖ := by
        rw [lp.norm_const_smul (zero_lt_one.trans_le Fact.out).ne', Complex.norm_of_nonneg hC]
  -- The block `Δⱼ v = Δⱼ u` is the `Lʳ` function given by Bernstein's inequality.
  obtain ⟨g, hg, hgf⟩ := hB j u.toDistr (u.block j) (coe_block u j).symm
  have hvg : v.block j = g := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, coe_block, ← h, hg]
  rw [norm_weightedBlocks_apply, hvg, FunLike.coe_smul, Pi.smul_apply, norm_smul,
    Complex.norm_of_nonneg hC, norm_weightedBlocks_apply,
    ← Real.rpow_sub_mul_mul_rpow_mul two_pos s (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) j]
  exact (mul_le_mul_of_nonneg_left hgf (by positivity)).trans_eq (by ring)

variable (F φ) in
/-- **Bernstein's inequality for the blocks.** For `p ≤ r` there is `C`, depending only on `E`, `F`,
`p`, `r` and `φ`, such that the `Lʳ` norm of the block `Δⱼ u` of `u ∈ B^s_{p,q}` is at most
`C 2^{j n (1/p - 1/r)}` times its `Lᵖ` norm, where `n` is the dimension of `E` and `1/∞ = 0`. -/
theorem exists_eLpNorm_block_le (hpr : p ≤ r) :
    ∃ C : ℝ≥0, ∀ {s : ℝ} {q : ℝ≥0∞} (u : BesovSpace F φ s p q) (j : ℕ),
      eLpNorm (u.block j) r volume ≤ ENNReal.ofReal
        (C * 2 ^ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) * j) * ‖u.block j‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_le φ hpr
  lift C to ℝ≥0 using hC
  refine ⟨C, fun {s q} u j ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := h j u.toDistr (u.block j) (coe_block u j).symm
  have hae : u.block j =ᵐ[volume] g :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ((coe_block u j).trans hg)
  rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hgn

variable [Fact (1 ≤ q)]

variable (F φ q) in
/-- **The Bernstein embedding.** For `p ≤ r`, `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}`
continuously, where `n` is the dimension of `E` and `1/∞ = 0`. The norm of the inclusion is
bounded independently of `s` and `q` (`TauCeti.BesovSpace.exists_norm_inclusionOfExponentLE_le`).
At the level of the predicate this is `TemperedDistribution.MemBesov.mono_exponent`. -/
def inclusionOfExponentLE (hpr : p ≤ r) :
    BesovSpace F φ s p q →L[ℂ]
      BesovSpace F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memBesov_toDistr.mono_exponent hpr).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_toDistr_eq_of_exponent_le (F := F) (φ := φ) hpr
    exact ⟨C, fun _ ↦ hC (by simp)⟩

@[simp]
theorem toDistr_inclusionOfExponentLE (hpr : p ≤ r) (u : BesovSpace F φ s p q) :
    (inclusionOfExponentLE F φ q hpr u).toDistr = u.toDistr := by simp [inclusionOfExponentLE]

variable (F φ) in
/-- **The Bernstein embedding is bounded uniformly in `s` and `q`.** For `p ≤ r` there is `C`,
depending only on `E`, `F`, `p`, `r` and `φ`, with
`‖u‖_{B^{s - n (1/p - 1/r)}_{r,q}} ≤ C ‖u‖_{B^s_{p,q}}` for every `s`, every `q ≥ 1` and every
`u ∈ B^s_{p,q}`. -/
theorem exists_norm_inclusionOfExponentLE_le (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : BesovSpace F φ s p q),
      ‖inclusionOfExponentLE F φ q hpr u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_toDistr_eq_of_exponent_le (F := F) (φ := φ) hpr
  exact ⟨C, hC, fun u ↦ h (toDistr_inclusionOfExponentLE hpr u).symm⟩

end Bernstein

section OfLp

/-- There is `C`, depending only on `E`, `F` and `φ`, such that `‖f‖_{B^0_{p,∞}} ≤ C ‖f‖_p` for
every `1 ≤ p ≤ ∞` and every `f ∈ Lᵖ`. -/
private theorem exists_norm_ofLp_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)),
      ‖(Lp.memBesov f φ).toBesovSpace‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max C 0, le_max_right _ _, fun {p} _ f ↦ ?_⟩
  rw [← norm_weightedBlocks]
  refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
  obtain ⟨g, hg, hgC⟩ := hC j f
  have hj : (Lp.memBesov f φ).toBesovSpace.block j = g :=
    Lp.toTemperedDistribution_injective <| by simp [coe_block, hg]
  simpa [norm_weightedBlocks_apply, hj] using
    hgC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))

variable (F φ p) in
/-- **The inclusion `Lᵖ ⊆ B^0_{p,∞}`.** Every `Lᵖ` function defines an element of `B^0_{p,∞}`,
with norm bounded uniformly in `p` (`TauCeti.BesovSpace.exists_norm_ofLpCLM_le`). -/
def ofLpCLM : Lp F p (volume : Measure E) →L[ℂ] BesovSpace F φ 0 p ∞ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun f := (Lp.memBesov f φ).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_ofLp_le (F := F) (φ := φ)
    exact ⟨C, fun f ↦ hC f⟩

/-- Unfolding `TauCeti.BesovSpace.ofLpCLM`. -/
theorem ofLpCLM_apply (f : Lp F p (volume : Measure E)) :
    ofLpCLM F φ p f = (Lp.memBesov f φ).toBesovSpace := by simp [ofLpCLM]

@[simp] theorem toDistr_ofLpCLM (f : Lp F p (volume : Measure E)) :
    (ofLpCLM F φ p f).toDistr = f := by simp [ofLpCLM]

variable (F φ) in
/-- **The inclusion `Lᵖ ⊆ B^0_{p,∞}` is bounded uniformly in `p`.** There is `C`, depending only on
`E`, `F` and `φ`, such that `‖ofLpCLM F φ p f‖ ≤ C ‖f‖_p` for every `1 ≤ p ≤ ∞` and `f ∈ Lᵖ`. -/
theorem exists_norm_ofLpCLM_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)),
      ‖ofLpCLM F φ p f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ofLp_le (F := F) (φ := φ)
  exact ⟨C, hC0, fun {p} _ f ↦ by rw [ofLpCLM_apply]; exact hC f⟩

end OfLp

end TauCeti.BesovSpace
