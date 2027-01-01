/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Frequency blocks of a smooth dyadic partition

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`) of a
finite-dimensional real inner product space, or more generally a smooth dyadic family
(`TauCeti.IsDyadicFamily`), whose pieces need not sum to `1`. The Fourier multipliers
`ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` cut a tempered distribution into frequency blocks. This file proves the facts on
which their use in function spaces rests, for every `1 ≤ p ≤ ∞`.

* The blocks of a dyadic family are bounded on `Lᵖ`, uniformly in `j` and `p`, because the
  convolution kernels `𝓕⁻ ψⱼ` have uniformly bounded `L¹` norms. In the same way, a Fourier
  multiplier `g(D)` of order `m` satisfies `‖g(D) ψⱼ(D) f‖_p ≤ C 2^{jm} ‖f‖_p`.
* The blocks of a dyadic partition reconstruct every tempered distribution: `u = ∑ⱼ ψⱼ(D) u`,
  unconditionally in `𝓢'`.
* The blocks of a dyadic partition `ψ` control those of a dyadic family `ψ'`:
  `ψ'ⱼ(D) u = ∑ₖ ψ'ⱼ(D) ψₖ(D) u`, where only the indices `j - L ≤ k < j + L` contribute, so that
  `2^{js} ‖ψ'ⱼ(D) u‖_p` is at most a constant times `∑_{j - L ≤ k < j + L} 2^{ks} ‖ψₖ(D) u‖_p`.

The Littlewood–Paley blocks of a bump function (`TemperedDistribution.littlewoodPaleyBlock`) are the
case of `ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`.

## Main declarations

* `TauCeti.IsDyadicFamily.exists_integral_norm_fourierInv_smul_le` and
  `TauCeti.IsDyadicFamily.exists_integral_norm_fourierInv_le`: the `L¹` kernel bounds, for `ψⱼ g`
  with `g` a symbol of order `m`, and for `ψⱼ`.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le` and
  `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`: the corresponding `Lᵖ`
  bounds.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero`: distant blocks
  of two dyadic families annihilate each other.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_add_and_norm_le`: up to an `Lᵖ` function
  of norm `O(t ^ M)`, a block with spectrum in the ball of radius `R` has its spectrum in the
  smaller ball of radius `R / (1 + t)`, uniformly in the block.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_sum_range_eq`: the partial sums of a
  dyadic partition do not change the blocks of lower index.
* `TauCeti.IsDyadicPartition.hasSum_fourierMultiplierCLM`: every tempered distribution is the sum of
  its blocks.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of a dyadic family
  as finite sums over the blocks of a dyadic partition.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le`: the weighted
  comparison of the blocks of a dyadic family with those of a dyadic partition.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

open Distribution FourierTransform MeasureTheory Metric Module TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ ψ' : ℕ → E → ℝ}

namespace IsDyadicFamily

/-- Each piece of a dyadic family is a Schwartz function. -/
private theorem exists_schwartzMap_coe_eq (hψ : IsDyadicFamily ψ) (j : ℕ) :
    ∃ σ : 𝓢(E, ℂ), ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) :=
  ⟨((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j)),
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- The Schwartz seminorms of the rescaled pieces `ψⱼ (2^j ·)` of a dyadic family are bounded
uniformly in `j`. -/
private theorem exists_sup_seminorm_dilate_le (hψ : IsDyadicFamily ψ) (s : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (σ : 𝓢(E, ℂ)), (⇑σ = fun ξ ↦ (ψ j ξ : ℂ)) →
      s.sup (schwartzSeminormFamily ℝ E ℂ)
        (σ.dilate (pow_ne_zero j (two_ne_zero (α := ℝ)))) ≤ C := by
  obtain ⟨_, b, _, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  choose B hB0 hB using hψ.exists_nonneg_and_norm_iteratedFDeriv_le
  set b' := max b 0
  have hnn (i : ℕ × ℕ) : 0 ≤ b' ^ i.1 * B i.2 := mul_nonneg (by positivity) (hB0 _)
  have hsum : 0 ≤ ∑ i ∈ s, b' ^ i.1 * B i.2 := Finset.sum_nonneg fun i _ ↦ hnn i
  refine ⟨∑ i ∈ s, b' ^ i.1 * B i.2, hsum, fun j σ hσ ↦
    Seminorm.finset_sup_apply_le hsum fun i hi ↦ ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : ℕ × ℕ ↦ b' ^ i.1 * B i.2)
    (fun i _ ↦ hnn i) hi)
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _ (hnn i) fun x ↦ ?_
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hnorm (ξ : E) : ‖iteratedFDeriv ℝ i.2 σ ξ‖ = ‖iteratedFDeriv ℝ i.2 (ψ j) ξ‖ := by
    rw [hσ]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((hψ.contDiff j).contDiffAt) (mod_cast le_top)
  rw [SchwartzMap.iteratedFDeriv_dilate, norm_smul, hnorm, norm_pow, Real.norm_of_nonneg h2.le]
  rcases eq_or_ne (iteratedFDeriv ℝ i.2 (ψ j) ((2 : ℝ) ^ j • x)) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, mul_zero]
    exact hnn i
  have hx : ‖x‖ ≤ b' := by
    have hts : tsupport (ψ j) ⊆ closedBall 0 (2 ^ j * b') :=
      closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2
        ((hab j ξ hξ).1.trans (by gcongr; exact le_max_left _ _))) isClosed_closedBall
    have := mem_closedBall_zero_iff.1 (hts (support_iteratedFDeriv_subset _ h0))
    rw [norm_smul, Real.norm_of_nonneg h2.le] at this
    exact le_of_mul_le_mul_left this h2
  calc ‖x‖ ^ i.1 * ((2 ^ j) ^ i.2 * ‖iteratedFDeriv ℝ i.2 (ψ j) ((2 : ℝ) ^ j • x)‖)
      ≤ b' ^ i.1 * ((2 ^ j) ^ i.2 * (B i.2 / (2 ^ j) ^ i.2)) := by
        gcongr
        exact hB _ _ _
    _ = b' ^ i.1 * B i.2 := by rw [mul_div_cancel₀ _ (by positivity)]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Kernels of symbols cut off by a dyadic family.** For every real `m` there is a constant `C`
such that, for every smooth `g` with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ dim E + 1`, and every `j`,

`∫ ‖𝓕⁻ (ψⱼ g) x‖ dx ≤ C W 2^{jm}`. -/
theorem exists_integral_norm_fourierInv_smul_le (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, ∀ {g : E → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∫ x, ‖𝓕⁻ (fun ξ ↦ ψ j ξ • g ξ) x‖ ≤ C * W * 2 ^ (m * j) := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) m
    (N := finrank ℝ E + 1) (by omega) (b := b) ha B
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  rw [mul_comm m, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact hC g W hg hgW (2 ^ j) (ψ j) (by positivity) (hψ.contDiff j) (hab j) fun k _ ↦ hB k j

/-- **The kernels of a dyadic family are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with `C`
independent of `j`. -/
theorem exists_integral_norm_fourierInv_le (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, ∀ j : ℕ, ∫ x, ‖𝓕⁻ (fun ξ ↦ (ψ j ξ : ℂ)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_smul_le 0
  refine ⟨C, fun j ↦ ?_⟩
  -- The constant function `1` is a symbol of order `0`.
  have h1 (i : ℕ) (ξ : E) :
      ‖iteratedFDeriv ℝ i (fun _ : E ↦ (1 : ℂ)) ξ‖ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_succ_const]
      simpa using by positivity
  simpa using hC contDiff_const (fun i _ ↦ h1 i) j

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Fourier multipliers of order `m` on the blocks of a dyadic family.** For every real `m` there
is a constant `C ≥ 0` such that, for every `g` of temperate growth with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ dim E + 1`, every
`1 ≤ p ≤ ∞`, every `j` and every `f ∈ Lᵖ`, the distribution `g(D) ψⱼ(D) f` is an `Lᵖ` function `h`
with `‖h‖_p ≤ C W 2^{jm} ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F]
    (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F))) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_smul_le m
  refine ⟨max C 0, le_max_right _ _, fun {g W} hg hgW {p} _ j f ↦ ?_⟩
  have hW : 0 ≤ W := nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgW 0 (Nat.zero_le _))
  -- The composition is the Fourier multiplier by the Schwartz function `ψⱼ g`.
  set σ : 𝓢(E, ℂ) := ((hψ.hasCompactSupport j).smul_right (f' := g)).toSchwartzMap
    ((hψ.contDiff j).smul hg.1)
  have hσ : ⇑σ = fun ξ ↦ ψ j ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨h, hh, hhf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  have hmul : (fun ξ ↦ (ψ j ξ : ℂ)) * g = fun ξ ↦ ψ j ξ • g ξ :=
    funext fun ξ ↦ by rw [Pi.mul_apply, Complex.real_smul]
  refine ⟨h, ?_, hhf.trans ?_⟩
  · rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j) hg, hmul,
      ← hh, hσ]
  · rw [hσ]
    gcongr
    exact (hC hg.1 hgW j).trans (by gcongr; exact le_max_left _ _)

/-- **The blocks of a dyadic family are bounded on `Lᵖ`**, uniformly in `j` and `1 ≤ p ≤ ∞`:
for `f ∈ Lᵖ` the block `ψⱼ(D) f` is an `Lᵖ` function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F] (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  obtain ⟨g, hg, hgf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

/-- **Distant blocks of two dyadic families annihilate each other:** there is `L` with
`ψ'ₖ(D) ψⱼ(D) u = 0` for every tempered distribution `u` when `|j - k| ≥ L`. -/
theorem exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (hψ : IsDyadicFamily ψ)
    (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ j k : ℕ, k + L ≤ j ∨ j + L ≤ k → ∀ u : 𝓢'(E, F),
      fourierMultiplierCLM F (fun ξ ↦ (ψ' k ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) = 0 := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'
  refine ⟨L, fun j k hjk u ↦ ?_⟩
  have h0 : (fun ξ ↦ (ψ j ξ : ℂ)) * (fun ξ ↦ (ψ' k ξ : ℂ)) = fun _ ↦ 0 :=
    funext fun ξ ↦ by rw [Pi.mul_apply, ← Complex.ofReal_mul, hL j k hjk.symm, Complex.ofReal_zero]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j)
    (hψ'.hasTemperateGrowth_ofReal k), h0, fourierMultiplierCLM_const, zero_smul, zero_apply]

/-- **The spectrum of a sum of blocks.** If the pieces `ψₖ`, `k ∈ t`, of a dyadic family vanish
on `s`, then the Fourier transform of `∑_{k ∈ t} ψₖ(D) u` vanishes on `s`. -/
theorem isVanishingOn_fourier_sum_fourierMultiplierCLM (hψ : IsDyadicFamily ψ) {t : Finset ℕ}
    {s : Set E} (h : ∀ k ∈ t, ∀ ξ ∈ s, ψ k ξ = 0) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (∑ k ∈ t, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) : 𝓢'(E, F)) s := by
  rw [← _root_.sum_apply, ← fourierMultiplierCLM_sum F fun k _ ↦ hψ.hasTemperateGrowth_ofReal k]
  exact isVanishingOn_fourier_fourierMultiplierCLM
    (fun ξ hξ ↦ Finset.sum_eq_zero fun k hk ↦ by rw [h k hk ξ hξ, Complex.ofReal_zero]) u

/-- **The blocks of a dyadic family near the edge of their spectrum.** Let `M` be a natural number.
There is `C ≥ 0`, depending only on `ψ` and `M`, with the following property. Let `1 ≤ p ≤ ∞`,
`f ∈ Lᵖ` and `0 < t ≤ 1 / 2`, and let `ψⱼ` vanish outside the closed ball of radius `R`. Then the
block `ψⱼ(D) f` is a sum `g + h` of two `Lᵖ` functions, where `‖g‖_p ≤ C t ^ M ‖f‖_p` and the
Fourier transform of `h` vanishes outside the smaller closed ball of radius `R / (1 + t)`. -/
theorem exists_fourierMultiplierCLM_eq_add_and_norm_le [CompleteSpace F] (hψ : IsDyadicFamily ψ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {R : ℝ},
      (∀ ξ, ψ j ξ ≠ 0 → ‖ξ‖ ≤ R) → ∀ (f : Lp F p (volume : Measure E)) (t : ℝ), 0 < t →
      t ≤ 1 / 2 → ∃ g h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) =
          ((g + h : Lp F p (volume : Measure E)) : 𝓢'(E, F)) ∧
        ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
        IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (R / (1 + t)))ᶜ := by
  obtain ⟨C, s, hC, hsplit⟩ :=
    SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset (V := E) (H := ℂ) M
  obtain ⟨B, hB, hBs⟩ := hψ.exists_sup_seminorm_dilate_le s
  refine ⟨C * B, by positivity, fun {p} _ j {R} hR f t ht ht' ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2p : (0 : ℝ) < 2 ^ j := by positivity
  have hm : ((2 : ℝ) ^ j)⁻¹ ≠ 0 := inv_ne_zero h2
  -- Split the rescaled piece `ψⱼ (2^j ·)`, whose Schwartz seminorms are bounded in `j`.
  obtain ⟨τ, ρ, hτρ, hτ, hρ⟩ := hsplit (σ.dilate h2) (R := R / 2 ^ j) (fun ξ hξ ↦ by
    rw [Function.mem_support, SchwartzMap.dilate_apply, hσ, Complex.ofReal_ne_zero] at hξ
    have := hR _ hξ
    rw [norm_smul, Real.norm_of_nonneg h2p.le] at this
    exact mem_closedBall_zero_iff.2 ((le_div_iff₀' h2p).2 this)) t ht ht'
  obtain ⟨g, hg, hgn⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le
    (τ.dilate hm) f
  obtain ⟨h, hh, -⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le
    (ρ.dilate hm) f
  refine ⟨g, h, ?_, ?_, ?_⟩
  · have hsym : (fun ξ ↦ (ψ j ξ : ℂ)) = ⇑(τ.dilate hm) + ⇑(ρ.dilate hm) := by
      rw [← hσ]
      ext ξ
      have := DFunLike.congr_fun hτρ (((2 : ℝ) ^ j)⁻¹ • ξ)
      simpa [smul_smul, h2] using this
    rw [hsym, fourierMultiplierCLM_add (τ.dilate hm).hasTemperateGrowth
      (ρ.dilate hm).hasTemperateGrowth, _root_.add_apply, hg, hh, Lp.toTemperedDistribution_add]
  · rw [SchwartzMap.coe_dilate, integral_norm_fourierInv_comp_smul _ hm] at hgn
    refine hgn.trans ?_
    gcongr
    exact hτ.trans (by gcongr; exact hBs j σ hσ)
  · rw [← hh]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    by_contra h0
    rw [SchwartzMap.dilate_apply] at h0
    have := mem_closedBall_zero_iff.1 (hρ h0)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h2p.le, div_right_comm,
      le_div_iff₀' h2p, mul_inv_cancel_left₀ h2] at this
    exact hξ (mem_closedBall_zero_iff.2 this)

end IsDyadicFamily

namespace IsDyadicPartition

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Reconstruction from the blocks of a dyadic partition.** Every tempered distribution `u` is the
unconditional sum in `𝓢'(E, F)` of its blocks: `u = ∑ⱼ ψⱼ(D) u`. -/
theorem hasSum_fourierMultiplierCLM (hψ : IsDyadicPartition ψ) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  have h := ((hψ.hasSum_smulLeftCLM (𝓕⁻ f)).map (fourierCLM ℂ 𝓢(E, ℂ))
    (fourierCLM ℂ 𝓢(E, ℂ)).continuous).map u (map_continuous u)
  rw [fourierCLM_apply, fourier_fourierInv_eq] at h
  refine h.congr fun t ↦ ?_
  simp [_root_.sum_apply, fourierMultiplierCLM_apply_apply, ← SchwartzMap.smulLeftCLM_ofReal ℂ
    (hψ.hasTemperateGrowth _)]

/-- **The partial sums of a dyadic partition absorb the blocks of low index.** Let `ψ'` be a dyadic
partition and `ψ` a dyadic family. There is `L` such that, for `k + L ≤ n`, the block `ψₖ(D) u` is
unchanged if `u` is replaced by the partial sum `∑_{i < n} ψ'ᵢ(D) u`, and is equal to its own
partial sum `∑_{i < n} ψ'ᵢ(D) ψₖ(D) u`. -/
theorem exists_fourierMultiplierCLM_sum_range_eq (hψ' : IsDyadicPartition ψ')
    (hψ : IsDyadicFamily ψ) :
    ∃ L : ℕ, ∀ k n : ℕ, k + L ≤ n → ∀ u : 𝓢'(E, F),
      fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ))
        (∑ i ∈ Finset.range n, fourierMultiplierCLM F (fun ξ ↦ (ψ' i ξ : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u ∧
      ∑ i ∈ Finset.range n, fourierMultiplierCLM F (fun ξ ↦ (ψ' i ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u := by
  obtain ⟨L₁, h₁⟩ :=
    hψ'.toIsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (F := F) hψ
  obtain ⟨L₂, h₂⟩ :=
    hψ.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (F := F) hψ'.toIsDyadicFamily
  refine ⟨max L₁ L₂, fun k n hkn u ↦ ⟨?_, ?_⟩⟩
  · rw [map_sum]
    refine (hasSum_sum_of_ne_finset_zero fun i hi ↦ h₁ i k ?_ u).unique
      ((hψ'.hasSum_fourierMultiplierCLM u).map _
        (fourierMultiplierCLM F fun ξ ↦ (ψ k ξ : ℂ)).continuous)
    rw [Finset.mem_range] at hi
    omega
  · refine (hasSum_sum_of_ne_finset_zero fun i hi ↦ h₂ k i ?_ u).unique
      (hψ'.hasSum_fourierMultiplierCLM _)
    rw [Finset.mem_range] at hi
    omega

/-- **The blocks of a dyadic partition and of a dyadic family interact only at nearby indices:**
there is `L` with `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every `j` and every tempered
distribution `u`. -/
theorem exists_fourierMultiplierCLM_eq_sum_Ico (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  refine ⟨L, fun j u ↦ ?_⟩
  have hsymb : (fun ξ ↦ (ψ' j ξ : ℂ)) = fun ξ ↦ ∑ k ∈ Finset.Ico (j - L) (j + L),
      ((fun ξ ↦ (ψ k ξ : ℂ)) * fun ξ ↦ (ψ' j ξ : ℂ)) ξ := by
    funext ξ
    conv_lhs => rw [hL j ξ]
    simp [mul_comm]
  conv_lhs => rw [hsymb, fourierMultiplierCLM_sum F fun k _ ↦
    (hψ.hasTemperateGrowth_ofReal k).mul (hψ'.hasTemperateGrowth_ofReal j)]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hψ.hasTemperateGrowth_ofReal k) (hψ'.hasTemperateGrowth_ofReal j) u).symm

/-- **The blocks of a dyadic partition control those of a dyadic family.** If the blocks `ψₖ(D) u`
of a tempered distribution for a dyadic partition are `Lᵖ` functions `fₖ`, then the blocks
`ψ'ⱼ(D) u` for any dyadic family, such as another partition, are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{j - L ≤ k < j + L} 2^{ks} ‖fₖ‖_p`. The constants `K` and `L` do not depend
on `p` or `u`. -/
theorem exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le [CompleteSpace F]
    (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicFamily ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℕ → Lp F p (volume : Measure E)),
      (∀ k, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u = f k) →
      ∃ f' : ℕ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f' j) ∧
        ∀ j : ℕ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ k ∈ Finset.Ico (j - L) (j + L), 2 ^ (s * k) * ‖f k‖ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_eq_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := hψ'.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC (p := p) j (f k)
  refine ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), g j k, fun j ↦ ?_, fun j ↦
    two_rpow_mul_norm_sum_Ico_le s (hgC j) j L⟩
  rw [hL j u, Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hg j k]

end IsDyadicPartition

end TauCeti
