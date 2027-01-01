/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Off-diagonal decay of the terms of Bony's paraproducts

A term of a paraproduct is the product of a low-frequency truncation `χ (2^{-m} D) f` and a function
`g` with spectrum in a dyadic annulus. Here `χ` is any Schwartz symbol supported in the ball of
radius `R`, for instance a smooth cutoff function, and the annulus is
`2^{m+N} a ≤ ‖ξ‖ ≤ 2^{m+N+1} b`, with a gap `N` such that `R ≤ 2^N a`. We show that, for every `M`,
the Littlewood–Paley blocks of the product satisfy, with `j = m + N + 1`,

`‖Δₖ (χ (2^{-m} D) f · g)‖_r ≤ C 2^{-M |k - j|} ‖f‖_{p₁} ‖g‖_{p₂}`, `1/r = 1/p₁ + 1/p₂`,

with `C` independent of `m`, `k` and the exponents
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq`),
and the same when the low-frequency factor is the vector-valued one
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq'`).

The spectrum of `χ (2^{-m} D) f` lies in the ball of radius `2^m R`. If `R < 2^N a`, then the
product has its spectrum in an annulus of size `2^j`, and its blocks with `|k - j|` large vanish. In
the borderline case `R = 2^N a` the ball touches the annulus, and the spectrum of the product may
contain the origin. This is the case of the customary paraproduct `∑ⱼ S_{j-1} u · Δⱼ v` built from a
cutoff function equal to `1` on the unit ball and supported in the ball of radius `2`. There the low
frequencies of the product only involve the frequencies of `χ (2^{-m} D) f` close to the sphere of
radius `2^m R`, where the smooth symbol `χ (2^{-m} ·)` vanishes to infinite order. The splitting of
`χ (2^{-m} D) f` near this sphere is
`TemperedDistribution.exists_fourierMultiplierCLM_inv_smul_eq_add_and_norm_le`, and the decay of the
blocks follows from it by
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add`.

For the Littlewood–Paley blocks `Δⱼ` of a bump function `φ` with `φ.rOut ≤ 2^N φ.rIn` this bounds
the blocks of `S_{j-N} u · Δⱼ v` by `C 2^{-M |k - j|} ‖S_j u‖_{p₁} ‖Δⱼ v‖_{p₂}`
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le`), and those of
`Δⱼ u · S_{j-N} v` in the same way
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Section 2.8.1.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

section Cutoff

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding a ball of radius `2^m R / (1 + t)` to an annulus of inner radius `2^{m+N} a` avoids the
ball of radius `2^{m+N+1} (a / 4) t`, when `R ≤ 2^N a`. -/
private theorem closedBall_add_annulus_subset_compl_ball {R a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    (hN : R ≤ 2 ^ N * a) (b : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    closedBall (0 : E) (2 ^ m * (R / (1 + t))) +
        (closedBall 0 (2 ^ (m + N + 1) * b) \ ball 0 (2 ^ (m + N) * a)) ⊆
      (ball 0 (2 ^ (m + N + 1) * (a / 4 * t)))ᶜ := by
  refine (closedBall_zero_add_diff_ball_subset _ _ _).trans fun ξ hξ ↦
    fun h ↦ hξ.2 (ball_subset_ball ?_ h)
  have h1 := two_pow_mul_div_one_add_le ha hN m ht.le (by linarith)
  rw [pow_succ]
  linarith

/-- The decay argument common to the two paraproducts. The product of the low-frequency factor
`S = χ (2^{-m} D) f` and the function `g` with spectrum in a dyadic annulus is taken by an operation
`B` which is additive in the first argument, satisfies `‖B f g‖ ≤ ‖f‖ ‖g‖`, and adds spectra. -/
private theorem exists_littlewoodPaleyBlock_apply_eq_and_norm_le {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) {R a : ℝ}
    (hχ : Function.support χ ⊆ closedBall 0 R) (ha : 0 < a) {N : ℕ} (hN : R ≤ 2 ^ N * a) (b : ℝ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      (B : Lp G p₁ (volume : Measure E) → Lp H p₂ (volume : Measure E) →
        Lp F r (volume : Measure E)),
      (∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g) → (∀ f g, ‖B f g‖ ≤ ‖f‖ * ‖g‖) →
      (∀ (f : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) (K₁ K₂ : Set E),
        IsCompact K₁ → IsCompact K₂ →
        IsVanishingOn (𝓕 (f : 𝓢'(E, G)) : 𝓢'(E, G)) K₁ᶜ →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) K₂ᶜ →
        IsVanishingOn (𝓕 (B f g : 𝓢'(E, F)) : 𝓢'(E, F)) (K₁ + K₂)ᶜ) →
      ∀ (m : ℕ) {f S : Lp G p₁ (volume : Measure E)} {g : Lp H p₂ (volume : Measure E)},
        fourierMultiplierCLM G (fun ξ ↦ χ (((2 : ℝ) ^ m)⁻¹ • ξ)) (f : 𝓢'(E, G)) = S →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H))
          (closedBall 0 (2 ^ (m + N + 1) * b) \ ball 0 (2 ^ (m + N) * a))ᶜ →
        ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
          littlewoodPaleyBlock F φ k (B S g : 𝓢'(E, F)) = w ∧
          ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - (m + N + 1 : ℕ)|)) * (‖f‖ * ‖g‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add (F := F) φ
    (show 0 < a / 4 by linarith) (|R| + b) M
  obtain ⟨C₁, -, h₁⟩ :=
    exists_fourierMultiplierCLM_inv_smul_eq_add_and_norm_le (F := G) χ hχ M
  set A := ∫ x, ‖𝓕⁻ (χ : E → ℂ) x‖
  refine ⟨C₀ * max A C₁, by positivity,
    fun {p₁ p₂ r} _ _ _ B hadd hle hspec m {f S g} hS hg k ↦ ?_⟩
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have hSn : ‖S‖ ≤ max A C₁ * ‖f‖ := by
    obtain ⟨S', hS', hS'n⟩ := exists_fourierMultiplierCLM_comp_smul_eq_and_norm_le χ
      (inv_ne_zero hm.ne') f
    rw [Lp.toTemperedDistribution_injective (hS.symm.trans hS')]
    exact hS'n.trans (by gcongr; exact le_max_left _ _)
  have hSv : IsVanishingOn (𝓕 (S : 𝓢'(E, G)) : 𝓢'(E, G)) (closedBall 0 (2 ^ m * R))ᶜ := by
    rw [← hS]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    refine Function.notMem_support.1 fun h ↦ hξ (mem_closedBall_zero_iff.2 ?_)
    exact (norm_inv_smul_le_iff hm).1 (mem_closedBall_zero_iff.1 (hχ h))
  have hK := (isCompact_closedBall (0 : E) (2 ^ (m + N + 1) * b)).diff
    (isOpen_ball (x := 0) (ε := 2 ^ (m + N) * a))
  have hR : (2 : ℝ) ^ m * R + 2 ^ (m + N + 1) * b ≤ 2 ^ (m + N + 1) * (|R| + b) := by
    have : (2 : ℝ) ^ m * R ≤ 2 ^ (m + N + 1) * |R| :=
      (mul_le_mul_of_nonneg_left (le_abs_self R) hm.le).trans <|
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (abs_nonneg R)
    linarith
  have hball := (hspec _ _ _ _ (isCompact_closedBall _ _) hK hSv hg).mono
    (Set.compl_subset_compl.2 ((closedBall_zero_add_diff_ball_subset _ _ _).trans
      (Set.sdiff_subset.trans (closedBall_subset_closedBall hR))))
  have hsplit (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
      ∃ y z : Lp F r (volume : Measure E), B S g = y + z ∧
        ‖y‖ ≤ t ^ M * (max A C₁ * (‖f‖ * ‖g‖)) ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ (m + N + 1) * (a / 4 * t))) := by
    obtain ⟨y, z, hyz, hy, hz⟩ := h₁ hm f t ht ht'
    have hSyz : S = y + z := Lp.toTemperedDistribution_injective (hS.symm.trans hyz)
    refine ⟨B y g, B z g, by rw [hSyz, hadd], (hle _ _).trans ?_, ?_⟩
    · calc ‖y‖ * ‖g‖ ≤ max A C₁ * t ^ M * ‖f‖ * ‖g‖ := by
            gcongr
            exact hy.trans (by gcongr; exact le_max_right _ _)
        _ = t ^ M * (max A C₁ * (‖f‖ * ‖g‖)) := by ring
    · exact (hspec _ _ _ _ (isCompact_closedBall _ _) hK hz hg).mono
        (Set.subset_compl_comm.1 (closedBall_add_annulus_subset_compl_ball ha.le hN b m ht ht'))
  obtain ⟨w, hw, hwn⟩ := h₀ _ (m + N + 1) (max A C₁ * (‖f‖ * ‖g‖))
    ((hle _ _).trans (by rw [← mul_assoc]; gcongr)) hball hsplit k
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

/-- **Off-diagonal decay of a paraproduct term with an arbitrary cutoff.** Let `χ` be a Schwartz
symbol supported in the ball of radius `R`, let `a > 0` and `R ≤ 2^N a`, and let `M` be a natural
number. There is `C ≥ 0`, depending only on `φ`, `χ`, `R`, `a`, `b`, `N` and `M`, with the following
property. Let `1/r = 1/p₁ + 1/p₂`, let `S = χ (2^{-m} D) f` with `f ∈ L^{p₁}`, and let `g ∈ L^{p₂}`
have its spectrum in the annulus `2^{m+N} a ≤ ‖ξ‖ ≤ 2^{m+N+1} b`. Then the block `Δₖ (S · g)` is an
`Lʳ` function of norm at most `C 2^{-M |k - (m+N+1)|} ‖f‖_{p₁} ‖g‖_{p₂}`. -/
theorem exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) {R a : ℝ}
    (hχ : Function.support χ ⊆ closedBall 0 R) (ha : 0 < a) {N : ℕ} (hN : R ≤ 2 ^ N * a) (b : ℝ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] (m : ℕ) {f S : Lp ℂ p₁ (volume : Measure E)}
      {g : Lp F p₂ (volume : Measure E)},
      fourierMultiplierCLM ℂ (fun ξ ↦ χ (((2 : ℝ) ^ m)⁻¹ • ξ)) (f : 𝓢'(E, ℂ)) = S →
      IsVanishingOn (𝓕 (g : 𝓢'(E, F)) : 𝓢'(E, F))
        (closedBall 0 (2 ^ (m + N + 1) * b) \ ball 0 (2 ^ (m + N) * a))ᶜ →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k ((S • g : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - (m + N + 1 : ℕ)|)) * (‖f‖ * ‖g‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_apply_eq_and_norm_le (F := F) (G := ℂ) (H := F)
    φ χ hχ ha hN b M
  exact ⟨C, hC, h (fun f g ↦ f • g) Lp.smul_add Lp.norm_smul_le
    fun _ _ _ _ hK₁ hK₂ hf hg ↦ Lp.isVanishingOn_fourier_smul hK₁ hK₂ hf hg⟩

/-- **Off-diagonal decay of a paraproduct term with an arbitrary cutoff**, when the low-frequency
factor `S = χ (2^{-m} D) f` is vector-valued and the factor `g` with spectrum in the annulus
`2^{m+N} a ≤ ‖ξ‖ ≤ 2^{m+N+1} b` is scalar. See
`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq`. -/
theorem exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq'
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) {R a : ℝ}
    (hχ : Function.support χ ⊆ closedBall 0 R) (ha : 0 < a) {N : ℕ} (hN : R ≤ 2 ^ N * a) (b : ℝ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] (m : ℕ) {f S : Lp F p₂ (volume : Measure E)}
      {g : Lp ℂ p₁ (volume : Measure E)},
      fourierMultiplierCLM F (fun ξ ↦ χ (((2 : ℝ) ^ m)⁻¹ • ξ)) (f : 𝓢'(E, F)) = S →
      IsVanishingOn (𝓕 (g : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (closedBall 0 (2 ^ (m + N + 1) * b) \ ball 0 (2 ^ (m + N) * a))ᶜ →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k ((g • S : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - (m + N + 1 : ℕ)|)) * (‖g‖ * ‖f‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_apply_eq_and_norm_le (F := F) (G := F) (H := ℂ)
    φ χ hχ ha hN b M
  refine ⟨C, hC, fun {p₁ p₂ r} _ _ _ _ m {f S g} hS hg k ↦ ?_⟩
  rw [mul_comm ‖g‖]
  exact h (fun f g ↦ g • f) (fun f₁ f₂ g ↦ Lp.add_smul g f₁ f₂)
    (fun f g ↦ (Lp.norm_smul_le g f).trans_eq (mul_comm _ _))
    (fun _ _ K₁ K₂ hK₁ hK₂ hf hg ↦
      add_comm K₂ K₁ ▸ Lp.isVanishingOn_fourier_smul hK₂ hK₁ hg hf) m hS hg k

end Cutoff

section Bump

variable {φ : ContDiffBump (0 : E)} {N : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of `S_1` is supported in the ball of radius `φ.rOut`. -/
private theorem support_lowPassSchwartz_one_subset (φ : ContDiffBump (0 : E)) :
    Function.support (φ.lowPassSchwartz one_ne_zero) ⊆ closedBall 0 φ.rOut := by
  simpa using φ.support_lowPassSchwartz_subset one_ne_zero

/-- If `φ.rOut ≤ 2^N φ.rIn`, the cut-off `S_{m+1} u` is the truncation of `S_{m+N+1} u`. -/
private theorem fourierMultiplierCLM_lowPass_eq (hN : φ.rOut ≤ 2 ^ N * φ.rIn) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : BesovSpace F φ s p q) (m : ℕ) :
    fourierMultiplierCLM F (fun ξ ↦ φ.lowPassSchwartz one_ne_zero (((2 : ℝ) ^ m)⁻¹ • ξ))
      (u.lowPass (m + N + 1) : 𝓢'(E, F)) = u.lowPass (m + 1) := by
  simp only [ContDiffBump.lowPassSchwartz_apply, inv_one, one_smul]
  rw [← littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM, coe_lowPass, coe_lowPass,
    littlewoodPaleyLowPass_succ_littlewoodPaleyLowPass φ hN]

/-- **Off-diagonal decay of the terms of the paraproduct `T_u v`.** Let `φ.rOut ≤ 2^N φ.rIn` and let
`M` be a natural number. There is `C ≥ 0`, depending only on `φ`, `N` and `M`, such that, for
`1/r = 1/p₁ + 1/p₂`, the block `Δₖ (S_{j-N} u · Δⱼ v)` is an `Lʳ` function of norm at most
`C 2^{-M |k - j|} ‖S_j u‖_{p₁} ‖Δⱼ v‖_{p₂}`. -/
theorem exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.lowPass j‖ * ‖v.block j‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq
    (F := F) φ _ (support_lowPassSchwartz_one_subset φ) φ.rIn_pos hN φ.rOut M
  refine ⟨C, hC, fun u v k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN], by rw [norm_zero]; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  rw [show m + N + 1 - N = m + 1 by omega]
  exact h m (fourierMultiplierCLM_lowPass_eq hN u m) (v.coe_block (m + N + 1) ▸
    isVanishingOn_fourier_littlewoodPaleyBlock_succ φ (m + N) v.toDistr) k

/-- **Off-diagonal decay of the terms of the paraproduct `T_v u`.** Let `φ.rOut ≤ 2^N φ.rIn` and let
`M` be a natural number. There is `C ≥ 0`, depending only on `φ`, `N` and `M`, such that, for
`1/r = 1/p₁ + 1/p₂`, the block `Δₖ (Δⱼ u · S_{j-N} v)` is an `Lʳ` function of norm at most
`C 2^{-M |k - j|} ‖Δⱼ u‖_{p₁} ‖S_j v‖_{p₂}`. Here the low-frequency factor is vector-valued. -/
theorem exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.block j‖ * ‖v.lowPass j‖) := by
  obtain ⟨C, hC, h⟩ := exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq'
    (F := F) φ _ (support_lowPassSchwartz_one_subset φ) φ.rIn_pos hN φ.rOut M
  refine ⟨C, hC, fun u v k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN], by rw [norm_zero]; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  rw [show m + N + 1 - N = m + 1 by omega]
  exact h m (fourierMultiplierCLM_lowPass_eq hN v m) (u.coe_block (m + N + 1) ▸
    isVanishingOn_fourier_littlewoodPaleyBlock_succ φ (m + N) u.toDistr) k

end Bump

end TauCeti.BesovSpace
