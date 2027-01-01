/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded

/-!
# Riesz potentials of Besov functions at the endpoint

Let `n` be the dimension of `E`, let `1 ≤ p` and `0 < α < n / p`. The Riesz potential

`I_α |u| (x) = ∫ ‖x - y‖ ^ (α - n) ‖u y‖ dy`

of a function in `W^{s,p}` with `s = n / p - α` need not be bounded, by the failure of the Sobolev
embedding into `L^∞` at the critical exponent. For `u ∈ B^s_{p,1}` it is bounded, by a multiple of
the norm of `u`. Moreover the part of the integral over the ball `B(x, r)` tends to `0` with `r`,
uniformly in `x`.

For a single Littlewood–Paley block `b` of frequency `2ʲ`, Hedberg's inequality bounds `I_α |b|` by
`‖b‖_∞ ^ (1 - θ) ‖b‖_p ^ θ` with `θ = α p / n`, and Bernstein's inequality turns this into
`2 ^ (j (n / p - α)) ‖b‖_p`. These numbers are summable over `j` for `u ∈ B^s_{p,1}`. The integral
over `B(x, r)` is also at most a multiple of `r ^ α ‖b‖_∞`, so the second statement follows by
dominated convergence of the sum over the blocks.

## Main declarations

* `TauCeti.BesovSpace.exists_rieszPotential_block_le`: the bound for a block.
* `TauCeti.BesovSpace.exists_rieszPotential_toLpCLM_le`: the Riesz potential is bounded.
* `TauCeti.BesovSpace.tendsto_iSup_rieszPotential_restrict_ball`: the part over `B(x, r)` tends to
  `0` uniformly in `x`.

## References

* L. I. Hedberg, *On certain convolution inequalities*, Proc. Amer. Math. Soc. **36** (1972),
  505–510.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module TemperedDistribution
open scoped ENNReal NNReal SchwartzMap Topology

namespace TauCeti.BesovSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
variable (F φ p) in
/-- Bernstein's inequality for the blocks, with the supremum norm of the `Lᵖ` function. -/
private theorem exists_eLpNorm_top_block_le :
    ∃ C : ℝ≥0, ∀ {s : ℝ} {q : ℝ≥0∞} (u : BesovSpace F φ s p q) (j : ℕ),
      eLpNorm (u.block j) ∞ volume ≤
        ENNReal.ofReal (C * 2 ^ (finrank ℝ E * p.toReal⁻¹ * j) * ‖u.block j‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_le φ (le_top : p ≤ ∞)
  lift C to ℝ≥0 using hC
  refine ⟨C, fun {s q} u j ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := h j u.toDistr (u.block j) (coe_block u j).symm
  have hae : u.block j =ᵐ[volume] g :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ((coe_block u j).trans hg)
  rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa using hgn)

/-- The powers in the interpolation between the bound `C 2ᵃ N` for the supremum norm of a block and
its `Lᵖ` norm `N`. -/
private theorem mul_two_rpow_mul_rpow_mul_rpow {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (a θ : ℝ) :
    (C * 2 ^ a * N) ^ (1 - θ) * N ^ θ = C ^ (1 - θ) * (2 ^ (a * (1 - θ)) * N) := by
  have h : N ^ (1 - θ) * N ^ θ = N := by
    rw [← Real.rpow_add' hN (by simp), sub_add_cancel, Real.rpow_one]
  rw [Real.mul_rpow (by positivity) hN, Real.mul_rpow hC (by positivity),
    ← Real.rpow_mul zero_le_two]
  linear_combination C ^ (1 - θ) * 2 ^ (a * (1 - θ)) * h

omit [Fact (1 ≤ q)] in
variable (F φ s p q) in
/-- **The Riesz potential of a block.** For `0 < α < n / p`, the Riesz potential of order `α` of the
block `Δⱼ u` is at most `C 2^{j (n / p - α)} ‖Δⱼ u‖_p` at every point. -/
theorem exists_rieszPotential_block_le (hα : 0 < α) (hαp : α < finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ≥0, ∀ (u : BesovSpace F φ s p q) (j : ℕ) (x : E),
      rieszPotential volume α (u.block j) x ≤
        C * ENNReal.ofReal (2 ^ ((finrank ℝ E * p.toReal⁻¹ - α) * j) * ‖u.block j‖) := by
  obtain ⟨P, rfl⟩ : ∃ P : ℝ≥0, p = P := by
    refine ⟨p.toNNReal, (ENNReal.coe_toNNReal ?_).symm⟩
    rintro rfl
    simp only [ENNReal.toReal_top, inv_zero, mul_zero] at hαp
    exact hα.not_gt hαp
  have hP : 1 ≤ P := mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ P)
  have hP0 : (0 : ℝ) < P := mod_cast zero_lt_one.trans_le hP
  rw [ENNReal.coe_toReal] at hαp
  have hn : (0 : ℝ) < finrank ℝ E := by
    by_contra h
    exact (hα.trans hαp).not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity))
  have hαP : α * P < finrank ℝ E := by rwa [← div_eq_mul_inv, lt_div_iff₀ hP0] at hαp
  obtain ⟨C, hC⟩ := exists_eLpNorm_top_block_le (E := E) F φ (P : ℝ≥0∞)
  obtain ⟨K, hK⟩ := exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow
    (F := F) (volume : Measure E) hα hP hαP
  set θ : ℝ := α * P / finrank ℝ E with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hn).2 hαP
  refine ⟨K * C ^ (1 - θ), fun u j x ↦ (hK _ x).trans ?_⟩
  have hM : maximalFunction volume (u.block j) x ≤
      ENNReal.ofReal (C * 2 ^ (finrank ℝ E * (P : ℝ)⁻¹ * j) * ‖u.block j‖) := by
    refine le_trans (maximalFunction_le fun r _ ↦ (laverage_le_essSup _).trans ?_) (hC u j)
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact essSup_mono_measure Measure.restrict_le_self.absolutelyContinuous
  have hN : eLpNorm (u.block j) P volume = ENNReal.ofReal ‖u.block j‖ := by
    rw [← Lp.eNorm_def, ofReal_norm]
  have hexp : finrank ℝ E * (P : ℝ)⁻¹ * j * (1 - θ) = (finrank ℝ E * (P : ℝ)⁻¹ - α) * j := by
    rw [hθ]; field_simp
  rw [hN]
  calc _ ≤ K * ENNReal.ofReal (C * 2 ^ (finrank ℝ E * (P : ℝ)⁻¹ * j) * ‖u.block j‖) ^ (1 - θ) *
        ENNReal.ofReal ‖u.block j‖ ^ θ := by gcongr
    _ = K * ENNReal.ofReal (C ^ (1 - θ) *
          (2 ^ ((finrank ℝ E * (P : ℝ)⁻¹ - α) * j) * ‖u.block j‖)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ0.le, mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        mul_two_rpow_mul_rpow_mul_rpow C.coe_nonneg (norm_nonneg _), hexp]
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.coe_mul,
        ← ENNReal.ofReal_coe_nnreal (p := C ^ (1 - θ)), NNReal.coe_rpow, ENNReal.coe_toReal]

/-- The Riesz potential over `S` of an element of positive smoothness is at most the sum of the
potentials of its blocks. -/
private theorem rieszPotential_restrict_toLpCLM_le_tsum (hs : 0 < s) (u : BesovSpace F φ s p q)
    (S : Set E) (x : E) :
    rieszPotential (volume.restrict S) α (toLpCLM F φ p q hs u) x ≤
      ∑' j, rieszPotential (volume.restrict S) α (u.block j) x := by
  simp only [rieszPotential_def]
  have hk : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  calc ∫⁻ y in S, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖toLpCLM F φ p q hs u y‖ₑ
      ≤ ∫⁻ y in S, ∑' j, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖u.block j y‖ₑ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.ae_enorm_le_tsum_enorm_of_hasSum (hasSum_block hs u)] with y hy
        rw [ENNReal.tsum_mul_left]
        gcongr
    _ = ∑' j, ∫⁻ y in S, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖u.block j y‖ₑ :=
        lintegral_tsum fun j ↦ hk.aemeasurable.mul (Lp.aestronglyMeasurable _).eNorm.restrict

/-- For `n / p ≤ s + α`, the weights in the bound for the blocks are at most `2^{js}`, so they sum
to at most the norm of `B^s_{p,1}`. -/
private theorem tsum_ofReal_rpow_mul_norm_block_le (hsα : finrank ℝ E * p.toReal⁻¹ ≤ s + α)
    (u : BesovSpace F φ s p 1) :
    ∑' j : ℕ, ENNReal.ofReal (2 ^ ((finrank ℝ E * p.toReal⁻¹ - α) * j) * ‖u.block j‖) ≤ ‖u‖ₑ := by
  have h : HasSum (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) ‖u‖ := by
    simpa using hasSum_norm ENNReal.one_ne_top u
  rw [← ofReal_norm, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) h.summable]
  refine tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
  gcongr
  · exact one_le_two
  · linarith

variable (F φ p) in
/-- **The Riesz potential at the Besov endpoint is bounded.** If `0 < α < n / p` and
`n / p ≤ s + α`, then `I_α |u| ≤ C ‖u‖` everywhere for every `u ∈ B^s_{p,1}`. -/
theorem exists_rieszPotential_toLpCLM_le (hα : 0 < α) (hαp : α < finrank ℝ E * p.toReal⁻¹)
    (hsα : finrank ℝ E * p.toReal⁻¹ ≤ s + α) (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ (u : BesovSpace F φ s p 1) (x : E),
      rieszPotential volume α (toLpCLM F φ p 1 hs u) x ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := exists_rieszPotential_block_le (q := 1) F φ s p hα hαp
  refine ⟨C, fun u x ↦ ?_⟩
  have h := rieszPotential_restrict_toLpCLM_le_tsum (α := α) hs u Set.univ x
  rw [Measure.restrict_univ] at h
  calc _ ≤ _ := h
    _ ≤ ∑' j : ℕ, C *
          ENNReal.ofReal (2 ^ ((finrank ℝ E * p.toReal⁻¹ - α) * j) * ‖u.block j‖) :=
      tsum_le_tsum fun j ↦ hC u j x
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact tsum_ofReal_rpow_mul_norm_block_le hsα u

/-- **The Riesz potential at the Besov endpoint is uniformly small on small balls.** If
`0 < α < n / p` and `n / p ≤ s + α`, then for `u ∈ B^s_{p,1}` the integral of
`‖x - y‖ ^ (α - n) ‖u y‖` over `y ∈ B(x, r)` tends to `0` as `r → 0⁺`, uniformly in `x`. -/
theorem tendsto_iSup_rieszPotential_restrict_ball (hα : 0 < α)
    (hαp : α < finrank ℝ E * p.toReal⁻¹) (hsα : finrank ℝ E * p.toReal⁻¹ ≤ s + α) (hs : 0 < s)
    (u : BesovSpace F φ s p 1) :
    Tendsto (fun r : ℝ ↦ ⨆ x : E,
      rieszPotential (volume.restrict (ball x r)) α (toLpCLM F φ p 1 hs u) x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_rieszPotential_block_le (q := 1) F φ s p hα hαp
  obtain ⟨B, hB⟩ := exists_eLpNorm_top_block_le (E := E) F φ p
  let f (r : ℝ) (j : ℕ) : ℝ≥0∞ :=
    ⨆ x : E, rieszPotential (volume.restrict (ball x r)) α (u.block j) x
  have hsup (r : ℝ) : ⨆ x : E,
      rieszPotential (volume.restrict (ball x r)) α (toLpCLM F φ p 1 hs u) x ≤ ∑' j, f r j :=
    iSup_le fun x ↦ (rieszPotential_restrict_toLpCLM_le_tsum hs u _ x).trans <|
      tsum_le_tsum fun j ↦ le_iSup
        (fun x ↦ rieszPotential (volume.restrict (ball x r)) α (u.block j) x) x
  -- Each block contributes at most a multiple of `r ^ α`.
  have hlim (j : ℕ) : Tendsto (fun r ↦ f r j) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (rieszDiamConst (volume : Measure E) α ∞ ∞ *
        r ^ α) * eLpNorm (u.block j) ∞ volume) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ rieszDiamConst (volume : Measure E) α ∞ ∞ * r ^ α)
          (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul
          (rieszDiamConst (volume : Measure E) α ∞ ∞)
        simpa [Real.zero_rpow hα.ne'] using this
      have h2 := ENNReal.Tendsto.mul_const (b := eLpNorm (u.block j) ∞ volume)
        (ENNReal.tendsto_ofReal h1) (.inr ((hB u j).trans_lt ENNReal.ofReal_lt_top).ne)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      fun r ↦ iSup_le fun x ↦ ?_
    refine (rieszPotential_restrict_le_of_subset_closedBall (p := ∞) ball_subset_closedBall le_top
      (.inl (by simpa using hα)) _).trans ?_
    simp only [ENNReal.toReal_top, inv_zero, mul_zero, sub_zero]
    gcongr
    exact Measure.restrict_le_self
  -- The blocks are dominated by a summable sequence.
  have hdom (r : ℝ) (j : ℕ) : f r j ≤
      C * ENNReal.ofReal (2 ^ ((finrank ℝ E * p.toReal⁻¹ - α) * j) * ‖u.block j‖) :=
    iSup_le fun x ↦ le_trans (by
      simp only [rieszPotential_def]; exact setLIntegral_le_lintegral _ _) (hC u j x)
  have hfin : ∑' j : ℕ, C * ENNReal.ofReal
      (2 ^ ((finrank ℝ E * p.toReal⁻¹ - α) * j) * ‖u.block j‖) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      ((tsum_ofReal_rpow_mul_norm_block_le hsα u).trans_lt eNorm_lt_top).ne
  have hsum : Tendsto (fun r ↦ ∑' j, f r j) (𝓝[>] 0) (𝓝 0) := by
    simp only [← lintegral_count] at hfin ⊢
    simpa using tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
      (F := f) (f := fun _ ↦ 0) _ (.of_forall fun r ↦ .of_discrete)
      (.of_forall fun r ↦ .of_forall (hdom r)) hfin (.of_forall hlim)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) hsup

end TauCeti.BesovSpace
