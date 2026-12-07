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
with `j ≤ m` vanish
(`TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero`), so does the
block `Δ₀ u` (`TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn`), and

`‖u (2^m ·)‖_{B^s_{p,q}} = 2^{m(s - n/p)} ‖u‖_{B^s_{p,q}}`

(`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`). Here `n / p` is
`n / p.toReal`, which is `0` for `p = ∞`. Such distributions exist in every Besov space
(`TauCeti.BesovSpace.exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq`).
So for `m ≥ 1` pullback along `x ↦ 2^m x`, which is bounded on `B^s_{p,q}` by the change of
variables theorem (`TauCeti.BesovSpace.compCLE`), is not an isometry when `s ≠ n / p`, and its
norm is at least `2^{m(s - n/p)}`.
For instance on `ℝ` at `p = 1` and `m = 1` the factor `2^{s - 1}` is `1 / 2` for `s = 0` and `2`
for `s = 2`.

At low frequencies the dilation acts differently. If the Fourier transform of `u` vanishes outside
the closed ball of radius `ρ`, with `ρ ≤ φ.rIn` and `2^m ρ ≤ φ.rIn`, then `u` and its dilate are
their own low-frequency blocks
(`TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_ite`), so
`‖u‖ = ‖Δ₀ u‖_p` (`TauCeti.BesovSpace.norm_eq_norm_block_zero_of_isVanishingOn`) and

`‖u (2^m ·)‖_{B^s_{p,q}} = 2^{-mn/p} ‖u‖_{B^s_{p,q}}`

for every `m ∈ ℤ`, a factor which does not depend on `s`
(`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv_of_isVanishingOn`). Such
nonzero distributions exist in every Besov space (in the `TauCeti.BesovSpace` namespace,
`exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq_two_rpow_neg`).
For instance at `p = ∞` a plane wave `x ↦ 𝐞 ⟪x, ξ⟫` with `2^m ‖ξ‖ ≤ φ.rIn` keeps its norm `1` under
the dilation, for every `s`, where the dyadic law would multiply it by `2^{ms}`. Comparing the two
regimes, the inhomogeneous norm has no dilation law at all when `m ≥ 1` and `s ≠ 0`: no constant
`c` satisfies `‖u (2^m ·)‖ = c ‖u‖` for every `u ∈ B^s_{p,q}` (in the `TauCeti.BesovSpace`
namespace, `not_exists_forall_norm_eq_mul_norm_of_toDistr_eq_compCLMOfContinuousLinearEquiv`).

## Main declarations

* `TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv`: the dyadic dilation
  `x ↦ 2^m x` shifts the blocks of positive index by `m`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq`: the weighted
  blocks of the dilate are `2^{m(s - n/p)}` times shifted weighted blocks.
* `TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero`: the low
  blocks of the dilate of a distribution without low frequencies vanish.
* `TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`: the dilation law
  `‖u (2^m ·)‖ = 2^{m(s - n/p)} ‖u‖` for distributions without low frequencies.
* `TauCeti.BesovSpace.exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq`:
  a nonzero element of `B^s_{p,q}` whose dilate has norm `2^{m(s - n/p)}` times its own.
* `TemperedDistribution.littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_ite`: a dilate with
  only low frequencies is its own low-frequency block.
* `TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv_of_isVanishingOn`: the
  dilation law `‖u (2^m ·)‖ = 2^{-mn/p} ‖u‖` for distributions with only low frequencies.
* `not_exists_forall_norm_eq_mul_norm_of_toDistr_eq_compCLMOfContinuousLinearEquiv`, in the
  `TauCeti.BesovSpace` namespace: for `m ≥ 1` and `s ≠ 0` the inhomogeneous norm is not scaled by
  any single factor.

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
  rw [φ.inhomogeneousLittlewoodPaley_of_ne_zero hj, φ.inhomogeneousLittlewoodPaley_of_ne_zero hk,
    φ.littlewoodPaley_two_zpow_smul, hjk, add_sub_cancel_right]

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
  have hξ' : (2 : ℝ) ^ m • ξ ∈ tsupport (φ.inhomogeneousLittlewoodPaley j) :=
    subset_tsupport _ fun h ↦ hξ (by simp only [h, Complex.ofReal_zero])
  have hle :=
    Metric.mem_closedBall.1 (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j hξ')
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hj
  nlinarith [norm_nonneg ξ, φ.rOut_pos, pow_pos (two_pos : (0 : ℝ) < 2) m]

/-- **The blocks of a dilate with only low frequencies.** Let `e` be the dilation `x ↦ 2^m x` with
`m ∈ ℤ`, and let the Fourier transform of `u` vanish outside the closed ball of radius `ρ`, where
`2^m ρ ≤ φ.rIn`. Then the dilate `u ∘ e` is its own low-frequency block, `Δ₀ (u ∘ e) = u ∘ e`, and
all its other blocks vanish. -/
theorem littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_ite {e : E ≃L[ℝ] E} {m : ℤ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) {u : 𝓢'(E, F)} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : 2 ^ m * ρ ≤ φ.rIn)
    (j : ℕ) :
    littlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) =
      if j = 0 then compCLMOfContinuousLinearEquiv F e u else 0 := by
  have h2m : (0 : ℝ) < 2 ^ m := zpow_pos two_pos m
  -- In the frequency variable the symbols are read at `2^m ξ`, and `‖2^m ξ‖ = 2^m ‖ξ‖`.
  have hnorm (ξ : E) : ‖(2 : ℝ) ^ m • ξ‖ = 2 ^ m * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg h2m.le]
  -- The Fourier transform of `u` vanishes off the open ball of radius `r = 2^{-m} φ.rIn`.
  set r : ℝ := ((2 : ℝ) ^ m)⁻¹ * φ.rIn
  have hr : 0 < r := mul_pos (inv_pos.2 h2m) φ.rIn_pos
  have hρr : ρ ≤ r := (le_inv_mul_iff₀ h2m).2 hρ
  have hu' : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 r)ᶜ :=
    Distribution.TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall hr
      (hu.mono (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hρr)))
  -- The dilation `ξ ↦ 2^m ξ` sends the open ball of radius `r` into that of radius `φ.rIn`.
  have hball {ξ : E} (hξ : ξ ∈ Metric.ball (0 : E) r) : 2 ^ m * ‖ξ‖ < φ.rIn := by
    rw [mem_ball_zero_iff] at hξ
    calc 2 ^ m * ‖ξ‖ < 2 ^ m * r := mul_lt_mul_of_pos_left hξ h2m
      _ = φ.rIn := mul_inv_cancel_left₀ h2m.ne' _
  rw [littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he]
  rcases j with _ | j
  · -- The symbol `φ (2^m ·)` is `1` on the open ball of radius `r`.
    rw [ite_eq_left rfl]
    refine congrArg _ (fourierMultiplierCLM_eq_self_of_isVanishingOn hu' ?_ ?_)
    · exact (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0).comp
        (((2 : ℝ) ^ m • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
    · refine closure_minimal (fun ξ hξ hmem ↦ hξ ?_) Metric.isOpen_ball.isClosed_compl
      rw [Pi.sub_apply, Pi.one_apply, φ.inhomogeneousLittlewoodPaley_zero,
        φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hnorm ξ).trans_le (hball hmem).le)),
        Complex.ofReal_one, sub_self]
  · -- The symbol `ψ_{j+1} (2^m ·)` vanishes on the open ball of radius `r`.
    rw [ite_eq_right j.succ_ne_zero,
      fourierMultiplierCLM_eq_zero_of_isVanishingOn hu' ?_, map_zero]
    refine closure_minimal (fun ξ hξ hmem ↦ hξ ?_) Metric.isOpen_ball.isClosed_compl
    dsimp only
    rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le, Complex.ofReal_zero]
    rw [hnorm]
    exact (hball hmem).le.trans (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two))

/-- **The blocks of a distribution with only low frequencies.** If the Fourier transform of `u`
vanishes outside the closed ball of radius `ρ ≤ φ.rIn`, then `u` is its own low-frequency block,
`Δ₀ u = u`, and all its other blocks vanish. -/
theorem littlewoodPaleyBlock_eq_ite_of_isVanishingOn {u : 𝓢'(E, F)} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : ρ ≤ φ.rIn) (j : ℕ) :
    littlewoodPaleyBlock F φ j u = if j = 0 then u else 0 := by
  simpa only [compCLMOfContinuousLinearEquiv_refl] using
    littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_ite φ
      (e := ContinuousLinearEquiv.refl ℝ E) (m := 0) (fun x ↦ by simp) hu (by simpa using hρ) j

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
  obtain ⟨w, hw, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq
      volume he (s := s) (j := j) (k := k) (by exact_mod_cast hjk) f
  exact ⟨w, by rw [littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv φ he hj hk hjk, hf, hw],
    hnorm⟩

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
  have hzero (j : ℕ) (hj : j ≤ m) : v.block j = 0 := block_eq_zero_iff.2 <| by
    rw [huv, littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_zero φ he hu hR hj]
  -- The weighted block of `v` of index `k + m` is `c` times that of `u` of index `k`.
  have hblock (k : ℕ) : ‖v.weightedBlocks (k + m)‖ = c * ‖u.weightedBlocks k‖ := by
    rcases k with _ | k
    · have hu0 : u.block 0 = 0 := block_eq_zero_iff.2 <|
        littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu
          (φ.tsupport_inhomogeneousLittlewoodPaley_zero_subset.trans
            (Metric.closedBall_subset_ball hR))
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
/-- **A nonzero element scaled exactly by a dyadic dilation.** For the dilation `e : x ↦ 2^m x` with
`m ≥ 0` there is a nonzero `u ∈ B^s_{p,q}` whose dilate `v = u ∘ e` lies in `B^s_{p,q}` with
`‖v‖ = 2^{m(s - n/p)} ‖u‖`, where `n ≠ 0` is the dimension of `E`; hence the dilation is not an
isometry of `B^s_{p,q}` when `m ≥ 1` and `s ≠ n/p`. One can take for `u` the Schwartz function
`𝓕⁻ ψₖ` for a piece `ψₖ` of the partition supported far from the origin. -/
theorem exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq {e : E ≃L[ℝ] E}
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

/-- **The Besov norm at low frequencies.** If the Fourier transform of `u ∈ B^s_{p,q}` vanishes
outside the closed ball of radius `ρ ≤ φ.rIn`, then `u` is its own low-frequency block and
`‖u‖ = ‖Δ₀ u‖_p`, whatever `s` and `q`. -/
theorem norm_eq_norm_block_zero_of_isVanishingOn {u : BesovSpace F φ s p q} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : ρ ≤ φ.rIn) :
    ‖u‖ = ‖u.block 0‖ := by
  rw [norm_eq_of_block_eq_zero (m := 0) fun k hk ↦ block_eq_zero_iff.2 <| by
    simp [littlewoodPaleyBlock_eq_ite_of_isVanishingOn φ hu hρ, hk]]
  simp

/-- **The dilation law of the inhomogeneous Besov norm at low frequencies.** Let `e` be the dilation
`x ↦ 2^m x` with `m ∈ ℤ`, let the Fourier transform of `u ∈ B^s_{p,q}` vanish outside the closed
ball of radius `ρ`, where `ρ ≤ φ.rIn` and `2^m ρ ≤ φ.rIn`, and let `v` be the dilate `u ∘ e`. Then
`‖v‖ = 2^{-mn/p} ‖u‖`, where `n` is the dimension of `E` and `n / p` is `0` for `p = ∞`: both `u`
and `v` are their own low-frequency blocks, so the factor does not depend on `s`. -/
theorem norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv_of_isVanishingOn {e : E ≃L[ℝ] E}
    {m : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) {u v : BesovSpace F φ s p q} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : ρ ≤ φ.rIn)
    (hmρ : 2 ^ m * ρ ≤ φ.rIn) (huv : v.toDistr = compCLMOfContinuousLinearEquiv F e u.toDistr) :
    ‖v‖ = 2 ^ (-(m * finrank ℝ E / p.toReal)) * ‖u‖ := by
  have hv (j : ℕ) : littlewoodPaleyBlock F φ j v.toDistr =
      if j = 0 then compCLMOfContinuousLinearEquiv F e u.toDistr else 0 := by
    rw [huv, littlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_eq_ite φ he hu hmρ]
  have hu0 : (u.block 0 : 𝓢'(E, F)) = u.toDistr := by
    simp [coe_block, littlewoodPaleyBlock_eq_ite_of_isVanishingOn φ hu hρ]
  -- The block `Δ₀ v` is the dilate of `Δ₀ u`, whose norm scales by `2^{-mn/p}`.
  obtain ⟨w, hw, hwn⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_two_rpow_mul_norm_eq
      volume he (s := 0) (j := m) (k := 0) (zero_add _).symm (u.block 0)
  have hvw : v.block 0 = w := Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [coe_block, hv, ite_eq_left rfl, ← hu0, hw]
  rw [norm_eq_of_block_eq_zero (m := 0) fun k hk ↦ block_eq_zero_iff.2 (by simp [hv, hk]),
    norm_eq_norm_block_zero_of_isVanishingOn hu hρ, hvw]
  simp only [zero_mul, Real.rpow_zero, one_mul] at hwn
  rw [hwn, show (m : ℝ) * (0 - finrank ℝ E / p.toReal) = -(m * finrank ℝ E / p.toReal) by ring]
  simp

variable (φ s p q) in
/-- **A nonzero element of low frequency under a dyadic dilation.** For the dilation `e : x ↦ 2^m x`
with `m ≥ 0` there is a nonzero `u ∈ B^s_{p,q}` whose dilate `v = u ∘ e` lies in `B^s_{p,q}` with
`‖v‖ = 2^{-mn/p} ‖u‖`, where `n` is the dimension of `E`. One can take for `u` the Schwartz function
`𝓕⁻ χ` for a bump function `χ` supported in the closed ball of radius `2^{-m} φ.rIn`. -/
theorem exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq_two_rpow_neg
    {e : E ≃L[ℝ] E} {m : ℕ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) :
    ∃ u v : BesovSpace ℂ φ s p q, u ≠ 0 ∧
      v.toDistr = compCLMOfContinuousLinearEquiv ℂ e u.toDistr ∧
        ‖v‖ = 2 ^ (-(m * finrank ℝ E / p.toReal)) * ‖u‖ := by
  set ρ : ℝ := ((2 : ℝ) ^ m)⁻¹ * φ.rIn
  have hρ0 : 0 < ρ := mul_pos (inv_pos.2 (pow_pos two_pos m)) φ.rIn_pos
  have hmρ : (2 : ℝ) ^ m * ρ = φ.rIn := mul_inv_cancel_left₀ (pow_ne_zero m two_ne_zero) _
  have hρ : ρ ≤ φ.rIn :=
    mul_le_of_le_one_left φ.rIn_pos.le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  -- A bump function supported in the closed ball of radius `ρ`, as a Schwartz function.
  let χ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  set σ := χ.inhomogeneousLittlewoodPaleySchwartz 0 with hσ_def
  set f : 𝓢(E, ℂ) := 𝓕⁻ σ
  have hv : (SchwartzMap.toBesovSpaceCLM ℂ φ s p q
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f)).toDistr =
        compCLMOfContinuousLinearEquiv ℂ e (SchwartzMap.toBesovSpaceCLM ℂ φ s p q f).toDistr := by
    rw [SchwartzMap.toDistr_toBesovSpaceCLM, SchwartzMap.toDistr_toBesovSpaceCLM]
    exact (compCLMOfContinuousLinearEquiv_toTemperedDistributionCLM volume e f).symm
  refine ⟨SchwartzMap.toBesovSpaceCLM ℂ φ s p q f,
    SchwartzMap.toBesovSpaceCLM ℂ φ s p q (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f),
    fun h ↦ ?_, hv, norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv_of_isVanishingOn
      (m := m) (by simpa using he) ?_ hρ (by rw [zpow_natCast, hmρ]) hv⟩
  · -- `f ≠ 0`, since its Fourier transform `σ` takes the value `1` at the origin.
    have hf : f = 0 :=
      SchwartzMap.toBesovSpaceCLM_injective ℂ φ s p q (h.trans (map_zero _).symm)
    have hσ : σ = 0 := by
      have h1 : 𝓕 f = σ := FourierTransform.fourier_fourierInv_eq σ
      simpa [hf] using h1.symm
    have h0 := congrArg (· 0) hσ
    simp only [σ, χ.inhomogeneousLittlewoodPaleySchwartz_apply, χ.inhomogeneousLittlewoodPaley_zero,
      χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hρ0).le)] at h0
    simp at h0
  · -- The Fourier transform of `f` is `σ`, which vanishes outside the closed ball of radius `ρ`.
    rw [SchwartzMap.toDistr_toBesovSpaceCLM, fourier_toTemperedDistributionCLM_eq,
      FourierTransform.fourier_fourierInv_eq]
    have hsub : (Metric.closedBall (0 : E) ρ)ᶜ ⊆ (tsupport σ)ᶜ := by
      refine Set.compl_subset_compl.2 ?_
      rw [hσ_def, χ.coe_inhomogeneousLittlewoodPaleySchwartz]
      refine (tsupport_comp_subset Complex.ofReal_zero (χ.inhomogeneousLittlewoodPaley 0)).trans ?_
      rw [χ.inhomogeneousLittlewoodPaley_zero, χ.tsupport_eq]
    exact (SchwartzMap.isVanishingOn_toTemperedDistributionCLM_compl_tsupport _ σ).mono hsub

variable [Nontrivial E] in
/-- **The inhomogeneous Besov norm has no dilation law.** Let `e` be the dilation `x ↦ 2^m x` with
`m ≥ 1`, and let `s ≠ 0`. Then there is no constant `c` with `‖u ∘ e‖ = c ‖u‖` for all
`u ∈ B^s_{p,q}`: at high frequencies the factor is `2^{m(s - n/p)}`
(`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv`), and at low frequencies
it is `2^{-mn/p}`
(`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_compCLMOfContinuousLinearEquiv_of_isVanishingOn`), since
the low-frequency block `Δ₀` is not shifted by the dilation. The homogeneous norm, by contrast,
scales exactly by `2^{m(s - n/p)}`. -/
theorem not_exists_forall_norm_eq_mul_norm_of_toDistr_eq_compCLMOfContinuousLinearEquiv
    {e : E ≃L[ℝ] E} {m : ℕ} (he : ∀ x, e x = (2 : ℝ) ^ m • x) (hm : m ≠ 0) (hs : s ≠ 0) :
    ¬ ∃ c : ℝ, ∀ u v : BesovSpace ℂ φ s p q,
      v.toDistr = compCLMOfContinuousLinearEquiv ℂ e u.toDistr → ‖v‖ = c * ‖u‖ := by
  rintro ⟨c, hc⟩
  obtain ⟨u₁, v₁, hu₁, huv₁, hn₁⟩ :=
    exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq φ s p q he
  obtain ⟨u₂, v₂, hu₂, huv₂, hn₂⟩ :=
    exists_ne_zero_and_toDistr_eq_compCLMOfContinuousLinearEquiv_and_norm_eq_two_rpow_neg
      φ s p q he
  have h₁ := mul_right_cancel₀ (norm_ne_zero_iff.2 hu₁) ((hc u₁ v₁ huv₁).symm.trans hn₁)
  have h₂ := mul_right_cancel₀ (norm_ne_zero_iff.2 hu₂) ((hc u₂ v₂ huv₂).symm.trans hn₂)
  have h := (Real.rpow_right_inj two_pos (by norm_num)).1 (h₁.symm.trans h₂)
  have hms : (m : ℝ) * s = 0 := by linear_combination h
  rcases mul_eq_zero.1 hms with h | h
  · exact hm (by exact_mod_cast h)
  · exact hs h

end TauCeti.BesovSpace
