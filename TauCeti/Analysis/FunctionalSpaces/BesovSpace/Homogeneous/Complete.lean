/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Annulus
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LowPass
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.OfTendsto
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Completeness of homogeneous Besov spaces

The homogeneous Besov space `\dot B^s_{p,q}`, whose elements are tempered distributions with the
seminorm `‖(2^{js} ‖Pⱼ u‖_p)_{j ∈ ℤ}‖_{ℓ^q}`, is complete for every `s : ℝ` and `1 ≤ p, q ≤ ∞`. The
null space of the seminorm is formed by the distributions with spectrum at the origin, that is the
polynomials, so the normed space of distributions in `\dot B^s_{p,q}` modulo polynomials, its
separation quotient, is a Banach space by `SeparationQuotient.instCompleteSpace`.

No upper bound on `s` is needed for this. Such a bound,
`TauCeti.HomogeneousBesovSpace.RealizationCondition`, is the condition under which the
Littlewood–Paley series `∑_{j ∈ ℤ} Pⱼ u` itself converges in the tempered distributions, which
selects a distribution from each class. In that range this file also proves that the realisation
`u ↦ ∑_{j ∈ ℤ} Pⱼ u` (`TauCeti.HomogeneousBesovSpace.realization`) is continuous
(`TauCeti.HomogeneousBesovSpace.continuous_realization`).

## Completeness

The weighted blocks embed `\dot B^s_{p,q}` isometrically in the Banach space `ℓ^q(ℤ, Lᵖ)`, so it
suffices that their range is closed. Let `w` be a limit of weighted blocks of elements `uₙ`. Then
`gⱼ = 2^{-js} wⱼ` is the limit of the blocks `Pⱼ uₙ`, so it has spectrum in the `j`-th dyadic
annulus. The series `∑ⱼ gⱼ` converges, after subtracting distributions with spectrum at the origin
from its terms, to an element `v` of `\dot B^s_{p,q}`
(`TauCeti.HomogeneousBesovSpace.exists_hasSum_sub_toDistr_and_norm_le_of_annulus`). These
corrections are not seen by the blocks, and the relations `Pₖ Pⱼ = Pⱼ Pₖ` and
`∑_{|j - k| < L} Pⱼ Pₖ = Pₖ` pass to the limit, so `Pₖ v = ∑ⱼ Pₖ gⱼ = gₖ`.

## Continuity of the realisation

Let `n` be the dimension of `E` and let `s < n / p`, or `s = n / p` and `q = 1`. The realisation is
split at frequency `1` into two parts that converge in Banach spaces.

* **Low frequencies.** The sum of the blocks `Pⱼ u`, `j ≤ 0`, converges in `L^∞` with norm
  `O(‖u‖)`, by Bernstein's inequality (`TauCeti.HomogeneousBesovSpace.lowPassL`).
* **High frequencies.** For `j ≥ 1` the block `Pⱼ` is the inhomogeneous block `Δⱼ`, and the Bessel
  potential `J^{s-1}` maps `Δⱼ u` to an `Lᵖ` function of norm `O(2^{j(s-1)} ‖Δⱼ u‖_p)`
  (`TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`), that is
  `O(2^{-j} ‖u‖)`. So `∑_{j ≥ 1} J^{s-1} Pⱼ u` converges in `Lᵖ` with norm `O(‖u‖)`, and the
  high-frequency part of the realisation is `J^{1-s}` of this sum.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.continuous_realization`: below the critical regularity, the
  realisation is continuous from `\dot B^s_{p,q}` to the tempered distributions.
* An instance of `CompleteSpace` on `TauCeti.HomogeneousBesovSpace F φ s p q`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Theorem 2.25 (the
  case below the critical regularity).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 5.1 (homogeneous spaces modulo
  polynomials).
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution FourierTransform Distribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

variable (F φ s p q) in
/-- The partial sum `∑_{a < j ≤ b} Pⱼ u` of the homogeneous blocks, as a linear map of `u`. -/
private def blockSum (a b : ℤ) : HomogeneousBesovSpace F φ s p q →ₗ[ℂ] 𝓢'(E, F) where
  toFun u := ∑ j ∈ Finset.Ioc a b, homogeneousLittlewoodPaleyBlock F φ j u.toDistr
  map_add' u v := by simp only [toDistr_add, map_add, Finset.sum_add_distrib]
  map_smul' c u := by simp only [toDistr_smul, map_smul, Finset.smul_sum, RingHom.id_apply]

private theorem blockSum_apply (a b : ℤ) (u : HomogeneousBesovSpace F φ s p q) :
    blockSum F φ s p q a b u =
      ∑ j ∈ Finset.Ioc a b, homogeneousLittlewoodPaleyBlock F φ j u.toDistr := (rfl)

variable [Fact (1 ≤ q)]

/-- **The high-frequency blocks sum after a Bessel potential.** There is `C` such that for every
`u ∈ \dot B^s_{p,q}` the series `∑_{j ≥ 1} J^{s-1} Pⱼ u` converges in `Lᵖ` to some `h` with
`‖h‖_p ≤ C ‖u‖`, and the partial sums `∑_{0 < j ≤ b} Pⱼ u` converge to `J^{1-s} h` as `b → ∞`. -/
private theorem exists_tendsto_blockSum_atTop_and_norm_le :
    ∃ C : ℝ, ∀ u : HomogeneousBesovSpace F φ s p q, ∃ h : Lp F p (volume : Measure E),
      Tendsto (fun b ↦ blockSum F φ s p q 0 b u) atTop
        (𝓝 ((besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p) h)) ∧
        ‖h‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ (s - 1)
  refine ⟨2 * C, fun u ↦ ?_⟩
  -- For `j ≥ 1` the homogeneous block `Pⱼ u` is the inhomogeneous block `Δⱼ u`.
  have hΔ (k : ℕ) : littlewoodPaleyBlock F φ (k + 1) u.toDistr = u.block ((k : ℤ) + 1) := by
    rw [coe_block, ← homogeneousLittlewoodPaleyBlock_natCast φ k.add_one_ne_zero, Nat.cast_add_one]
  choose g hg hgn using fun k : ℕ ↦ hJ (k + 1) u.toDistr _ (hΔ k)
  -- Since `2^{(k+1)s} ‖P_{k+1} u‖_p ≤ ‖u‖`, the `k`-th term is `O(2^{-k} ‖u‖)`.
  obtain ⟨w, hw, hwn⟩ := exists_hasSum_and_norm_le_of_two_rpow_mul_le
    (t := fun k ↦ ((k + 1 : ℕ) : ℝ)) hC0 (fun k ↦ by simp)
    (fun k ↦ by simpa using rpow_mul_norm_block_le u ((k : ℤ) + 1)) hgn
  refine ⟨w, ?_, hwn⟩
  · -- `J^{1-s} J^{s-1} P_{k+1} u = P_{k+1} u`.
    have hcancel : s - 1 + (1 - s) = 0 := by ring
    have hhigh : HasSum
        (fun k : ℕ ↦ homogeneousLittlewoodPaleyBlock F φ (0 + (k : ℤ) + 1) u.toDistr)
        ((besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p) w) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        Lp.toTemperedDistributionCLM_apply, ← hg, besselPotential_besselPotential_apply,
        hcancel, besselPotential_zero, ContinuousLinearMap.id_apply, hΔ, coe_block, zero_add] using
        hw.map (besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p)
          (besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p).continuous
    simpa only [blockSum_apply] using hhigh.tendsto_sum_Ioc_atTop
      (f := fun j ↦ homogeneousLittlewoodPaleyBlock F φ j u.toDistr) (c := 0)

variable (F φ s p q) in
/-- The high-frequency part `∑_{j ≥ 1} J^{s-1} Pⱼ u` of the realisation, after the Bessel
potential `J^{s-1}`, as a bounded linear map into `Lᵖ`. -/
private def highFrequencyLp : HomogeneousBesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  .ofTendstoOfInjective (besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (besselPotential_injective _).comp Lp.toTemperedDistribution_injective)
    (fun b ↦ blockSum F φ s p q 0 b) exists_tendsto_blockSum_atTop_and_norm_le.choose_spec

/-- The realisation is the sum of its low-frequency part `∑_{j ≤ 0} Pⱼ u` and of `J^{1-s}` of its
high-frequency part. -/
private theorem realization_eq_add (hs : RealizationCondition E s p q)
    (u : HomogeneousBesovSpace F φ s p q) :
    realization hs u = Lp.toTemperedDistributionCLM F volume ∞ (lowPassL F φ s p q hs 1 u) +
      (besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p)
        (highFrequencyLp F φ s p q u) := by
  have hlow : Tendsto (fun a ↦ blockSum F φ s p q a 0 u) atBot
      (𝓝 (Lp.toTemperedDistributionCLM F volume ∞ (lowPassL F φ s p q hs 1 u))) := by
    simpa only [blockSum_apply, coe_block, sub_self, lowPassL_apply,
      Lp.toTemperedDistributionCLM_apply] using
      (hasSum_lowPass hs u 1).tendsto_sum_Ioc_atBot (f := fun j ↦ (u.block j : 𝓢'(E, F)))
  have hhigh : Tendsto (fun b ↦ blockSum F φ s p q 0 b u) atTop
      (𝓝 ((besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p)
        (highFrequencyLp F φ s p q u))) :=
    ContinuousLinearMap.tendsto_ofTendstoOfInjective _ _ _ _ u
  simp only [blockSum_apply] at hlow hhigh
  exact tendsto_nhds_unique (tendsto_sum_realization hs u) (hlow.sum_Ioc_prod_atBot_atTop hhigh)

/-- **The realisation is continuous.** Below the critical regularity, the realisation
`u ↦ ∑_{j ∈ ℤ} Pⱼ u` is continuous from `\dot B^s_{p,q}` to the tempered distributions. -/
@[fun_prop]
theorem continuous_realization (hs : RealizationCondition E s p q) :
    Continuous (realization hs : HomogeneousBesovSpace F φ s p q → 𝓢'(E, F)) :=
  Continuous.congr (by fun_prop) fun u ↦ (realization_eq_add hs u).symm

omit [CompleteSpace F] in
/-- **Limits of blocks reproduce themselves.** If `Pⱼ uₙ → gⱼ` in the tempered distributions for
every `j`, then `∑ⱼ Pₖ gⱼ = gₖ`, a sum with finitely many nonzero terms. -/
private theorem hasSum_homogeneousLittlewoodPaleyBlock_of_tendsto {u : ℕ → 𝓢'(E, F)}
    {g : ℤ → 𝓢'(E, F)}
    (hg : ∀ j, Tendsto (fun n ↦ homogeneousLittlewoodPaleyBlock F φ j (u n)) atTop (𝓝 (g j)))
    (k : ℤ) : HasSum (fun j ↦ homogeneousLittlewoodPaleyBlock F φ k (g j)) (g k) := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  have hlim (i j : ℤ) := ((homogeneousLittlewoodPaleyBlock F φ i).continuous.tendsto _).comp (hg j)
  -- `Pₖ gⱼ = Pⱼ gₖ`, since this holds for the blocks of `uₙ`.
  have hcomm (j : ℤ) : homogeneousLittlewoodPaleyBlock F φ k (g j) =
      homogeneousLittlewoodPaleyBlock F φ j (g k) :=
    tendsto_nhds_unique (hlim k j) ((hlim j k).congr fun n ↦
      homogeneousLittlewoodPaleyBlock_comm φ φ j k (u n))
  -- `Pⱼ gₖ = 0` for `j` far from `k`, and the other `Pⱼ gₖ` sum to `gₖ`.
  have hfar (j : ℤ) (hj : j ∉ Finset.Ioo (k - L) (k + L)) :
      homogeneousLittlewoodPaleyBlock F φ j (g k) = 0 := by
    have h0 (ξ : E) : φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0 := by
      rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hj
      rcases hj with hj | hj
      · exact hL j k (by omega) ξ
      · rw [mul_comm, hL k j (by omega) ξ]
    refine tendsto_nhds_unique (hlim j k) (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (DFunLike.congr_fun
      (homogeneousLittlewoodPaleyBlock_compL_homogeneousLittlewoodPaleyBlock_eq_zero_of_mul_eq_zero
        φ φ h0).1 (u n)).symm
  have hnear : ∑ j ∈ Finset.Ioo (k - L) (k + L),
      homogeneousLittlewoodPaleyBlock F φ j (g k) = g k := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ ↦ hlim j k) ((hg k).congr fun n ↦ ?_)
    simpa using (DFunLike.congr_fun
      (sum_Ioo_homogeneousLittlewoodPaleyBlock_compL_homogeneousLittlewoodPaleyBlock
        (F := F) φ hL k) (u n)).symm
  have hsum : HasSum (fun j ↦ homogeneousLittlewoodPaleyBlock F φ j (g k)) _ :=
    hasSum_sum_of_ne_finset_zero hfar
  rw [hnear] at hsum
  simpa only [hcomm] using hsum

/-- **Limits of weighted blocks are weighted blocks.** If the weighted blocks of elements `uₙ` of
`\dot B^s_{p,q}` converge in `ℓ^q(ℤ, Lᵖ)` to `w`, then `w` is the sequence of weighted blocks of an
element of `\dot B^s_{p,q}`. -/
private theorem exists_weightedBlocks_eq_of_tendsto {u : ℕ → HomogeneousBesovSpace F φ s p q}
    {w : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q}
    (hw : Tendsto (fun n ↦ (u n).weightedBlocks) atTop (𝓝 w)) :
    ∃ v : HomogeneousBesovSpace F φ s p q, v.weightedBlocks = w := by
  have hc (j : ℤ) : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  -- The blocks `Pⱼ uₙ` converge to the function `gⱼ = 2^{-js} wⱼ`.
  set g : ℤ → Lp F p (volume : Measure E) := fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • w j
  have hg (j : ℤ) : Tendsto (fun n ↦ homogeneousLittlewoodPaleyBlock F φ j (u n).toDistr) atTop
      (𝓝 (g j : 𝓢'(E, F))) := by
    simpa only [Function.comp_def, weightedBlocks_apply, inv_smul_smul₀ (hc j),
      Lp.toTemperedDistributionCLM_apply, ← coe_block] using
      ((Lp.toTemperedDistributionCLM F volume p).continuous.tendsto (g j)).comp
        ((tendsto_pi_nhds.1 ((lp.uniformContinuous_coe.continuous.tendsto w).comp hw)
          j).const_smul (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹)
  -- So `gⱼ` has spectrum in the `j`-th dyadic annulus, like `Pⱼ uₙ`.
  have hspec (j : ℤ) : IsVanishingOn (𝓕 (g j : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.ball 0 (2 ^ (j - 1) * φ.rIn) ∪ (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ) :=
    fun ψ hψ ↦ tendsto_nhds_unique (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((fourierCLM ℂ 𝓢'(E, F)).continuous.tendsto _).comp (hg j)) ψ)
      (tendsto_const_nhds.congr fun n ↦
        (isVanishingOn_fourier_homogeneousLittlewoodPaleyBlock φ j (u n).toDistr ψ hψ).symm)
  obtain ⟨C, hC⟩ := exists_hasSum_sub_toDistr_and_norm_le_of_annulus (F := F) φ s
    (half_pos φ.rIn_pos) φ.rOut
  obtain ⟨v, Q, hQ, hv, -⟩ := hC g (lp.toNorm w)
    (fun j ↦ (hspec j).mono Set.subset_union_right)
    (fun j ↦ (hspec j).mono <| Set.subset_union_of_subset_left (by
      rw [zpow_sub_one₀ two_ne_zero, mul_assoc, inv_mul_eq_div]) _)
    fun j ↦ by
      rw [lp.coe_toNorm, norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity),
        mul_inv_cancel_left₀ (by positivity)]
  refine ⟨v, lp.ext <| funext fun k ↦ ?_⟩
  -- The blocks do not see the corrections `Qⱼ`, so `Pₖ v = ∑ⱼ Pₖ gⱼ = gₖ`.
  have hblock : homogeneousLittlewoodPaleyBlock F φ k v.toDistr = g k := by
    refine (hv.map (homogeneousLittlewoodPaleyBlock F φ k) (map_continuous _)).unique ?_
    simpa only [Function.comp_def, map_sub, sub_zero,
      homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ (hQ _)] using
      hasSum_homogeneousLittlewoodPaleyBlock_of_tendsto hg k
  rw [weightedBlocks_apply, Lp.toTemperedDistribution_injective ((coe_block v k).trans hblock),
    smul_inv_smul₀ (hc k)]

/-- **Homogeneous Besov spaces are complete**, for every `s : ℝ` and `1 ≤ p, q ≤ ∞`. By
`SeparationQuotient.instCompleteSpace` the separation quotient of `\dot B^s_{p,q}`, the normed
space of its distributions modulo those with spectrum at the origin, is then a Banach space. -/
instance : CompleteSpace (HomogeneousBesovSpace F φ s p q) := by
  refine (weightedBlocksₗᵢ F φ s p q).isometry.isUniformInducing.completeSpace
    (isClosed_of_closure_subset fun w hw ↦ ?_).isComplete
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose u hu using hx
  obtain ⟨v, hv⟩ := exists_weightedBlocks_eq_of_tendsto
    (hxw.congr fun n ↦ ((weightedBlocksₗᵢ_apply (u n)).symm.trans (hu n)).symm)
  exact ⟨v, (weightedBlocksₗᵢ_apply v).trans hv⟩

end TauCeti.HomogeneousBesovSpace
