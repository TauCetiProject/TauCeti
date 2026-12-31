/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Estimate
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.BesselCommutator
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass

/-!
# The commutator of a Bessel potential with a paraproduct

Let `f` be a bounded Lipschitz function and `T_f v = ∑ⱼ S_{j-N} f · Δⱼ v` the paraproduct with `f`
at low frequency. The commutator of `T_f` with the Bessel potential `J^t` is of order `t - 1`: for
every real `s` and all `1 ≤ p, q ≤ ∞` it maps `B^s_{p,q}` to `B^{s-t+1}_{p,q}`, with norm at most a
multiple of the Lipschitz constant of `f`
(`TauCeti.BesovSpace.exists_toDistr_eq_besselPotential_paraproductLpCLM_sub_and_norm_le`). Neither
`‖f‖_∞` nor any higher regularity of `f` enters the bound.

The truncations `S_{j-N} f` are Lipschitz with a constant independent of `j`
(`TauCeti.BesovSpace.exists_lipschitzWith_lowPass_ofLpCLM`). Each term of the commutator has
frequencies of size `2^j` and is bounded by
`TemperedDistribution.exists_norm_besselPotential_smul_sub_smul_le`. The terms are summed by
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus`.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.10.
-/

public section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

/-- The inner radius of the annulus containing the frequencies of a paraproduct is positive. -/
private theorem sub_div_two_pow_div_two_pos {r R : ℝ} {N : ℕ} (hN : R < 2 ^ N * r) :
    0 < (r - R / 2 ^ N) / 2 := by
  have : R / 2 ^ N < r := (div_lt_iff₀ (by positivity)).2 (by linarith)
  linarith

/-- For `j ≥ 1` the frequencies of the block `Δⱼ v` lie in the annulus containing those of the
`j`-th term of a paraproduct with gap `N`. -/
private theorem isVanishingOn_fourier_block_paraproduct_annulus {φ : ContDiffBump (0 : E)}
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) {j : ℕ} (hj : j ≠ 0) (v : BesovSpace F φ s p q) :
    IsVanishingOn (𝓕 (v.block j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * (2 * φ.rOut)) \
      ball 0 (2 ^ j * ((φ.rIn - φ.rOut / 2 ^ N) / 2)))ᶜ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
  have hrOut := φ.rOut_pos
  rw [coe_block]
  refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ i v.toDistr).mono
    (Set.compl_subset_compl.2 (Set.sdiff_subset_sdiff
      (closedBall_subset_closedBall ?_) (ball_subset_ball ?_)))
  · gcongr
    linarith
  · have : 0 ≤ φ.rOut / 2 ^ N := by positivity
    calc 2 ^ (i + 1) * ((φ.rIn - φ.rOut / 2 ^ N) / 2) = 2 ^ i * (φ.rIn - φ.rOut / 2 ^ N) := by
          ring
      _ ≤ 2 ^ i * φ.rIn := by
          gcongr
          linarith

/-- The terms of the commutator of `J^t` with the paraproduct `T_f`. With the gap `N`, the function
`c j` is `J^t (S_{j-N} f · Δⱼ v) - S_{j-N} f · Δⱼ J^t v`; its frequencies have size `2^j`, and it
is bounded by `C 2^{j(t-1)} K ‖Δⱼ v‖`. -/
private theorem exists_besselPotential_lowPass_smul_block_sub_eq (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : φ.rOut < 2 ^ N * φ.rIn) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s s' : ℝ} (hs' : s' = s - t) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      {f : Lp ℂ ∞ (volume : Measure E)} {a : E → ℂ} {K : ℝ≥0}, LipschitzWith K a →
      f =ᵐ[volume] a → ∀ (v : BesovSpace F φ s p q) (j : ℕ), ∃ c : Lp F p (volume : Measure E),
        (c : 𝓢'(E, F)) = besselPotential E F t (((ofLpCLM ℂ φ ∞ f).lowPass (j - N) • v.block j :
          Lp F p (volume : Measure E)) : 𝓢'(E, F)) - (((ofLpCLM ℂ φ ∞ f).lowPass (j - N) •
            (besselPotentialEquiv F φ p q t hs' v).block j : Lp F p (volume : Measure E)) :
              𝓢'(E, F)) ∧
        IsVanishingOn (𝓕 (c : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * (2 * φ.rOut)) \
          ball 0 (2 ^ j * ((φ.rIn - φ.rOut / 2 ^ N) / 2)))ᶜ ∧
        ‖c‖ ≤ C * 2 ^ ((t - 1) * j) * K * ‖v.block j‖ := by
  obtain ⟨A, hA⟩ := exists_lipschitzWith_lowPass_ofLpCLM (F := ℂ) φ
  set α : ℝ := (φ.rIn - φ.rOut / 2 ^ N) / 2
  set β : ℝ := 2 * φ.rOut
  have hα : 0 < α := sub_div_two_pow_div_two_pos hN
  obtain ⟨C, hC, hCc⟩ := exists_norm_besselPotential_smul_sub_smul_le (E := E) (F := F) t hα β
  obtain ⟨_, -, hJ⟩ :=
    exists_besselPotential_eq_and_norm_le_of_isVanishingOn (E := E) (F := F) t hα β
  refine ⟨C * A, by positivity, fun {s s'} hs' {p q} _ _ {f a K} ha hfa v j ↦ ?_⟩
  set S := (ofLpCLM ℂ φ ∞ f).lowPass (j - N)
  set w := (besselPotentialEquiv F φ p q t hs' v).block j
  have hw : besselPotential E F t (v.block j : 𝓢'(E, F)) = w := by
    rw [coe_block, coe_block, toDistr_besselPotentialEquiv,
      littlewoodPaleyBlock_besselPotential_comm]
  rcases le_or_gt j N with hjN | hjN
  · -- For `j ≤ N` the cut-off `S_{j-N} = S_0` vanishes.
    have hS : S = 0 := by simp only [S, Nat.sub_eq_zero_of_le hjN, lowPass_zero_right]
    refine ⟨0, by simp [hS], fun ψ _ ↦ by simp, ?_⟩
    rw [norm_zero]
    positivity
  have hSu : IsVanishingOn (𝓕 ((S • v.block j : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :
      𝓢'(E, F)) (closedBall 0 (2 ^ j * β) \ ball 0 (2 ^ j * α))ᶜ :=
    isVanishingOn_fourier_lowPass_smul_block N j _ v
  have hSw : IsVanishingOn (𝓕 ((S • w : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :
      𝓢'(E, F)) (closedBall 0 (2 ^ j * β) \ ball 0 (2 ^ j * α))ᶜ :=
    isVanishingOn_fourier_lowPass_smul_block N j _ _
  have hu := isVanishingOn_fourier_block_paraproduct_annulus N (by omega : j ≠ 0) v
  obtain ⟨w', hw', -⟩ := hJ j (S • v.block j)
    (hSu.mono (Set.compl_subset_compl.2 Set.sdiff_subset))
    fun _ ↦ hSu.mono fun _ hξ ↦ by rintro ⟨-, h⟩; exact h hξ
  obtain ⟨b, hb, hSb⟩ := hA ha hfa (j - N)
  refine ⟨w' - S • w, ?_, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_sub, hw']
  · rw [Lp.toTemperedDistribution_sub, ← hw', fourier_sub]
    refine IsVanishingOn.sub ?_ hSw
    rw [besselPotential, fourierMultiplierCLM_apply, fourier_fourierInv_eq]
    exact Distribution.TemperedDistribution.IsVanishingOn.smulLeftCLM hSu (by fun_prop)
  · refine (hCc j hb S hSb _ w w' hu hSu hw hw').trans_eq ?_
    push_cast
    ring

/-- **The commutator of a Bessel potential with a paraproduct.** Let `T_f` be the paraproduct
with a gap `N` such that `φ.rOut < 2 ^ N * φ.rIn`, and let `s` and `t` be real. There is `C ≥ 0`
with the following property. Let `1 ≤ p, q ≤ ∞`, let `f` be a bounded function almost everywhere
equal to a `K`-Lipschitz function `a`, and let `v ∈ B^s_{p,q}`. Then `J^t T_f v - T_f J^t v` is the
tempered distribution of an element `z` of `B^{s-t+1}_{p,q}` with

`‖z‖ ≤ C K ‖v‖`.

The constant `C` depends neither on `p` and `q` nor on `f` and `‖f‖_∞`. The regularities `s - t` of
`J^t v` and `s - t + 1` of `z` enter as variables `s'` and `s''`, with equations for them. -/
theorem exists_toDistr_eq_besselPotential_paraproductLpCLM_sub_and_norm_le
    (φ : ContDiffBump (0 : E)) {N : ℕ} (hN : φ.rOut < 2 ^ N * φ.rIn) (t : ℝ) {s s' s'' : ℝ}
    (hs' : s' = s - t) (hs'' : s'' = s - t + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      {f : Lp ℂ ∞ (volume : Measure E)} {a : E → ℂ} {K : ℝ≥0}, LipschitzWith K a →
      f =ᵐ[volume] a → ∀ v : BesovSpace F φ s p q, ∃ z : BesovSpace F φ s'' p q,
        z.toDistr = besselPotential E F t (paraproductLpCLM p hN.le f v).toDistr -
          (paraproductLpCLM p hN.le f (besselPotentialEquiv F φ p q t hs' v)).toDistr ∧
        ‖z‖ ≤ C * K * ‖v‖ := by
  have hα := sub_div_two_pow_div_two_pos hN
  obtain ⟨C, hC, hCc⟩ := exists_besselPotential_lowPass_smul_block_sub_eq (F := F) φ hN t
  obtain ⟨C₀, hann⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_annulus (F := F) φ s'' hα (2 * φ.rOut)
  refine ⟨max C₀ 0 * C, by positivity, fun {p q} _ _ {f a K} ha hfa v ↦ ?_⟩
  choose c hc hcs hcn using hCc hs' ha hfa v
  obtain ⟨z, hz, hzn⟩ := hann c ((C * K) • lp.toNorm v.weightedBlocks)
    (fun j ↦ (hcs j).mono (Set.compl_subset_compl.2 Set.sdiff_subset))
    (fun j _ ↦ (hcs j).mono fun _ hξ ↦ by rintro ⟨-, h⟩; exact h hξ) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, lp.coe_toNorm, v.norm_weightedBlocks_apply, smul_eq_mul]
      calc 2 ^ (s'' * j) * ‖c j‖
          ≤ 2 ^ (s'' * j) * (C * 2 ^ ((t - 1) * j) * K * ‖v.block j‖) := by
            gcongr
            exact hcn j
        _ = C * K * (2 ^ (s'' * j + (t - 1) * j) * ‖v.block j‖) := by
            rw [Real.rpow_add two_pos]
            ring
        _ = C * K * (2 ^ (s * j) * ‖v.block j‖) := by
            rw [hs'']
            ring_nf
  refine ⟨z, hz.unique ?_, hzn.trans ?_⟩
  · simp only [hc]
    exact ((hasSum_paraproductLpCLM (r := p) hN.le f v).map (besselPotential E F t)
      (besselPotential E F t).continuous).sub (hasSum_paraproductLpCLM (r := p) hN.le f _)
  · rw [norm_smul, lp.norm_toNorm, v.norm_weightedBlocks, Real.norm_of_nonneg (by positivity)]
    calc C₀ * (C * K * ‖v‖) ≤ max C₀ 0 * (C * K * ‖v‖) := by
          gcongr
          exact le_max_left _ _
      _ = max C₀ 0 * C * K * ‖v‖ := by ring

end TauCeti.BesovSpace
