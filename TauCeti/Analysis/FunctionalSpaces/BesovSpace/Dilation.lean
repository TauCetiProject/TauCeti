/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz

/-!
# Inhomogeneous Besov spaces under dyadic dilations

Let `B^s_{p,q}` be the inhomogeneous Besov space on a real inner product space `E` of dimension
`n`, built from the Littlewood–Paley blocks `Δⱼ`, `j ∈ ℕ`, of a bump function `φ`. For
`λ = 2^m` let `u (λ ·)` be the dilate of a tempered distribution `u`, the pullback
`TemperedDistribution.compCLMOfContinuousLinearEquiv` along the dilation `x ↦ λ x`. The dyadic
pieces `ψⱼ`, `j ≥ 1`, are dilates of each other, so away from the low-frequency block the dilation
shifts the blocks:

`Δⱼ (u (λ ·)) = (Δₖ u) (λ ·)` whenever `j, k ≥ 1` and `j = k + m`

(`TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv`), and since
`‖g (λ ·)‖_p = λ^{-n/p} ‖g‖_p` the weighted block `2^{js} ‖Δⱼ (u (λ ·))‖_p` is `λ^{s - n/p}` times
the weighted block `2^{ks} ‖Δₖ u‖_p`
(`TemperedDistribution.exists_littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq`).

Unlike the homogeneous spaces (`TauCeti.HomogeneousBesovSpace`), the inhomogeneous spaces have no
exact dilation law in general: the low-frequency block `Δ₀` collects all frequencies near `0` and is
not shifted. For `m ≥ 0` the law holds for distributions with no low frequencies. If the Fourier
transform of `u` vanishes on a ball of radius larger than `φ.rOut`, then the blocks `Δⱼ (u (2^m ·))`
with `j ≤ m` and the block `Δ₀ u` vanish
(`TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero`), and

`‖u (2^m ·)‖_{B^s_{p,q}} = 2^{m(s - n/p)} ‖u‖_{B^s_{p,q}}`

(`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`). Here `n / p` is
`n / p.toReal`, which is `0` for `p = ∞`. Such distributions exist in every Besov space
(`TauCeti.BesovSpace.exists_ne_zero_and_norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`), so
pullback along `x ↦ 2^m x`, which is bounded on `B^s_{p,q}` by the change of variables theorem
(`TauCeti.BesovSpace.compCLE`), is not an isometry unless `s = n / p`, and its norm depends on `s`.
For instance on `ℝ` at `p = 1` and `m = 1` the factor `2^{s - 1}` is `1 / 2` for `s = 0` and `2`
for `s = 2`.

## Main declarations

* `TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv`: the dyadic dilation
  `x ↦ 2^m x` shifts the blocks of positive index by `m`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq`: the weighted
  blocks of the dilate are `2^{m(s - n/p)}` times shifted weighted blocks.
* `TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero`: the low
  blocks of the dilate of a distribution without low frequencies vanish.
* `TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`: the dilation law
  `‖u (2^m ·)‖ = 2^{m(s - n/p)} ‖u‖` for distributions without low frequencies.
* `TauCeti.BesovSpace.exists_ne_zero_and_norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`:
  a nonzero element of `B^s_{p,q}` whose dilate has norm `2^{m(s - n/p)}` times its own.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.4
  (pullback of Besov spaces along diffeomorphisms).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Module Distribution
open scoped ENNReal SchwartzMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E))

/-- **The blocks under dyadic dilations.** If `e` is the dilation `x ↦ 2^m x`, then away from the
low-frequency block the blocks of the dilate `u ∘ e` are the dilates of the blocks of `u`, shifted
by `m`: `Δⱼ (u ∘ e) = (Δₖ u) ∘ e` whenever `j, k ≥ 1` and `j = k + m`. -/
theorem littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv {e : E ≃L[ℝ] E} {m : ℤ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : (j : ℤ) = k + m)
    (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) =
      compCLMOfContinuousLinearEquiv F e (littlewoodPaleyBlock F φ k u) := by
  rw [littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he,
    littlewoodPaleyBlock_apply]
  congr 3
  ext ξ
  rw [← inv_inv ((2 : ℝ) ^ m), ← zpow_neg, φ.inhomogeneousLittlewoodPaley_of_ne_zero hj,
    φ.inhomogeneousLittlewoodPaley_of_ne_zero hk, φ.littlewoodPaley_two_zpow_inv_smul, hjk]
  ring_nf

/-- **The low blocks of a dilate without low frequencies.** Let `e` be the dilation `x ↦ 2^m x`
with `m ≥ 0`, and let the Fourier transform of `u` vanish on a ball of radius `R > φ.rOut`. Then
the blocks `Δⱼ (u ∘ e)` with `j ≤ m` vanish. -/
theorem littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero {e : E ≃L[ℝ] E} {m : ℕ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) {u : 𝓢'(E, F)} {R : ℝ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 R)) (hR : φ.rOut < R) {j : ℕ}
    (hj : j ≤ m) : littlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) = 0 := by
  rw [littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he,
    fourierMultiplierCLM_eq_zero_of_isVanishingOn hu, map_zero]
  -- The symbol `ψⱼ (2^m ·)` is supported in the closed ball of radius `2^{j - m} φ.rOut`.
  refine (closure_mono fun ξ hξ ↦ ?_).trans (Metric.isClosed_closedBall.closure_subset.trans
    (Metric.closedBall_subset_ball hR))
  have hξ' : (2 : ℝ) ^ m • ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j) := by
    exact subset_tsupport _ fun h ↦ hξ (by simp only [h, Complex.ofReal_zero])
  have hle :=
    Metric.mem_closedBall.1 (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ')
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hj
  nlinarith [norm_nonneg ξ, φ.rOut_pos, pow_pos (two_pos : (0 : ℝ) < 2) m]

variable [CompleteSpace F] {φ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The weighted blocks under dyadic dilations.** If `e` is the dilation `x ↦ 2^m x`, `j, k ≥ 1`
with `j = k + m`, and the block `Δₖ u` is the `Lᵖ` function `f`, then the block `Δⱼ (u ∘ e)` is an
`Lᵖ` function `w`, with `2^{js} ‖w‖_p = 2^{m(s - n/p)} (2^{ks} ‖f‖_p)`, where `n` is the
dimension of `E`. -/
theorem exists_littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq {e : E ≃L[ℝ] E} {m : ℤ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) {u : 𝓢'(E, F)} {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0)
    (hjk : (j : ℤ) = k + m) {f : Lp F p (volume : Measure E)}
    (hf : littlewoodPaleyBlock F φ k u = f) :
    ∃ w : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) = w ∧
        2 ^ (s * j) * ‖w‖ = 2 ^ (m * (s - finrank ℝ E / p.toReal)) * (2 ^ (s * k) * ‖f‖) := by
  obtain ⟨w, hw, -, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul
      volume he f
  refine ⟨w, by rw [littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv φ he hj hk hjk, hf, hw],
    ?_⟩
  -- The `Lᵖ` norm is multiplied by `(2^m)^{-n/p} = 2^{-mn/p}`.
  rw [hnorm, abs_of_pos (zpow_pos two_pos m), ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
    ← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  have hjk' : (j : ℝ) = k + m := by exact_mod_cast hjk
  congr 2
  rw [hjk']
  ring

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- **The dilation law of the inhomogeneous Besov norm at high frequencies.** Let `e` be the
dilation `x ↦ 2^m x` with `m ≥ 0`, let the Fourier transform of `u ∈ B^s_{p,q}` vanish on a ball of
radius `R > φ.rOut`, and let `v` be the dilate `u ∘ e`. Then `‖v‖ = 2^{m(s - n/p)} ‖u‖`, where `n`
is the dimension of `E` and `n / p` is `0` for `p = ∞`. -/
theorem norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv {e : E ≃L[ℝ] E} {m : ℕ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) {u v : BesovSpace F φ s p q} {R : ℝ}
    (hu : IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) (Metric.ball 0 R)) (hR : φ.rOut < R)
    (huv : v.toDistr = compCLMOfContinuousLinearEquiv F e u.toDistr) :
    ‖v‖ = 2 ^ (m * (s - finrank ℝ E / p.toReal)) * ‖u‖ := by
  set c : ℝ := 2 ^ (m * (s - finrank ℝ E / p.toReal))
  have hc : 0 < c := by positivity
  have he' : ∀ x, e x = (2 : ℝ) ^ (m : ℤ) • x := fun x ↦ by rw [he, zpow_natCast]
  -- The blocks of `v` of index at most `m` vanish.
  have hzero (j : ℕ) (hj : j ≤ m) : v.block j = 0 := Lp.toTemperedDistribution_injective <|
    ((coe_block v j).trans <| by
      rw [huv, littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero φ he hu hR hj]).trans
      Lp.toTemperedDistribution_zero.symm
  -- The weighted block of `v` of index `k + m` is `c` times that of `u` of index `k`.
  have hblock (k : ℕ) : ‖v.weightedBlocks (k + m)‖ = c * ‖u.weightedBlocks k‖ := by
    rcases k with _ | k
    · have hu0 : u.block 0 = 0 := Lp.toTemperedDistribution_injective <|
        ((coe_block u 0).trans <| littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu
          (φ.tsupport_inhomogeneousLittlewoodPaley_zero_subset.trans
            (Metric.closedBall_subset_ball hR))).trans Lp.toTemperedDistribution_zero.symm
      rw [zero_add, norm_weightedBlocks_apply, norm_weightedBlocks_apply, hzero m le_rfl, hu0,
        norm_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨w, hw, hwn⟩ :=
        exists_littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq (s := s) he'
          (j := k + 1 + m) (k := k + 1) (by omega) (by omega) (by push_cast; ring)
          (coe_block u (k + 1)).symm
      have hvw : v.block (k + 1 + m) = w :=
        Lp.toTemperedDistribution_injective ((coe_block v _).trans (by rw [huv, hw]))
      rw [norm_weightedBlocks_apply, norm_weightedBlocks_apply, hvw, hwn]
      norm_cast
  -- The weighted blocks of `v` of index less than `m` vanish.
  have hlow (j : ℕ) (hj : j < m) : v.weightedBlocks j = 0 := by
    rw [← norm_eq_zero, norm_weightedBlocks_apply, hzero j hj.le, norm_zero, mul_zero]
  have hsmul (k : ℕ) : ‖(c • u.weightedBlocks) k‖ = c * ‖u.weightedBlocks k‖ := by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  refine le_antisymm ?_ ?_
  · -- `v` reads `c u` along `j ↦ j - m` on `{j | m ≤ j}` and vanishes elsewhere.
    rw [← Real.norm_of_nonneg hc.le, ← norm_smul, ← lp.norm_normSeq,
      ← lp.norm_normSeq (c • u.weightedBlocks)]
    refine lp.norm_le_of_forall_eq_indicator_comp (s := {j | m ≤ j}) (g := fun j ↦ j - m)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Set.mem_ofPred] at hj₁ hj₂ h; omega) fun j ↦ ?_
    by_cases hj : m ≤ j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + m := ⟨j - m, by omega⟩
      simp [lp.normSeq_apply, hblock k, norm_smul, Real.norm_of_nonneg hc.le]
    · simp [lp.normSeq_apply, Set.indicator_of_notMem (show j ∉ {j | m ≤ j} from hj),
        hlow j (by omega)]
  · -- `c u` reads `v` along `k ↦ k + m`.
    rw [← Real.norm_of_nonneg hc.le, ← norm_smul]
    exact lp.norm_le_of_forall_norm_eq_comp (add_left_injective m) fun k ↦ by
      rw [hsmul, hblock]

variable [Nontrivial E] (φ s p q) in
/-- **Dyadic dilations are not isometries of `B^s_{p,q}`.** For the dilation `e : x ↦ 2^m x` with
`m ≥ 0` there is a nonzero `u ∈ B^s_{p,q}` whose dilate `v = u ∘ e` lies in `B^s_{p,q}` with
`‖v‖ = 2^{m(s - n/p)} ‖u‖`, where `n ≠ 0` is the dimension of `E`. One can take for `u` the
Schwartz function `𝓕⁻ ψₖ` for a piece `ψₖ` of the partition supported far from the origin. -/
theorem exists_ne_zero_and_norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv {e : E ≃L[ℝ] E}
    {m : ℕ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) :
    ∃ u v : BesovSpace ℂ φ s p q, u ≠ 0 ∧
      v.toDistr = compCLMOfContinuousLinearEquiv ℂ e u.toDistr ∧
        ‖v‖ = 2 ^ (m * (s - finrank ℝ E / p.toReal)) * ‖u‖ := by
  obtain ⟨k, hk⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set σ := φ.inhomogeneousLittlewoodPaleySchwartz (k + 1)
  set f : 𝓢(E, ℂ) := 𝓕⁻ σ
  have hv : (SchwartzMap.toBesovSpaceCLM ℂ φ s p q
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f)).toDistr =
        compCLMOfContinuousLinearEquiv ℂ e (SchwartzMap.toBesovSpaceCLM ℂ φ s p q f).toDistr := by
    rw [SchwartzMap.toDistr_toBesovSpaceCLM, SchwartzMap.toDistr_toBesovSpaceCLM]
    exact (compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM volume e f).symm
  refine ⟨SchwartzMap.toBesovSpaceCLM ℂ φ s p q f,
    SchwartzMap.toBesovSpaceCLM ℂ φ s p q (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f),
    fun h ↦ ?_, hv, norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv he ?_ hk hv⟩
  · -- `f ≠ 0`, since its `Lᵖ` norm is positive.
    have hf : f = 0 :=
      SchwartzMap.toBesovSpaceCLM_injective ℂ φ s p q (h.trans (map_zero _).symm)
    have hpos : 0 < ‖SchwartzMap.toLpCLM ℂ ℂ p volume f‖ :=
      φ.norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_pos (k + 1)
        (zero_lt_one.trans_le Fact.out).ne'
    rw [hf, map_zero, norm_zero] at hpos
    exact hpos.false
  · -- The Fourier transform of `f` is `ψ_{k+1}`, which vanishes on the ball of radius `2^k φ.rIn`.
    rw [SchwartzMap.toDistr_toBesovSpaceCLM, fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq]
    have hsub : Metric.ball 0 (2 ^ k * φ.rIn) ⊆ (tsupport σ)ᶜ := fun ξ hξ hσ ↦ by
      have hσ' : ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley (k + 1)) :=
        tsupport_comp_subset Complex.ofReal_zero _ (by
          rwa [φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hσ)
      have h := (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k hσ').1
      rw [Metric.mem_ball, dist_zero_right] at hξ
      linarith
    exact (SchwartzMap.isVanishingOn_toTemperedDistributionCLM_compl_tsupport _ σ).mono hsub

end TauCeti.BesovSpace
