/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Gap
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Off-diagonal decay of the terms of Bony's paraproducts

Let `ψ` be a smooth dyadic partition with dyadic gap `N` (`TauCeti.IsDyadicPartition`,
`TauCeti.IsDyadicGap`): the supports of `ψₖ` and `ψⱼ` are separated by a sphere about the origin
when `k + N < j`. Write `S_m = ∑_{i < m} ψᵢ(D)`. The terms of the paraproduct `T_u v` are the
products `S_{j-N} u · ψⱼ(D) v`. We show that, for every `M`, the Littlewood–Paley blocks `Δₖ` of a
bump function `φ` satisfy

`‖Δₖ (S_{j-N} f · g)‖_r ≤ C 2^{-M |k - j|} ‖f‖_{p₁} ‖g‖_{p₂}`, `1/r = 1/p₁ + 1/p₂`,

if the spectrum of `g` lies in the support of `ψⱼ`, with `C` depending only on `ψ`, `N`, `φ` and `M`
(`TauCeti.IsDyadicPartition.exists_littlewoodPaleyBlock_lowPass_smul_eq_and_norm_le`), and the same
for the products `g · S_{j-N} f` with a vector-valued low-frequency factor
(`TauCeti.IsDyadicPartition.exists_littlewoodPaleyBlock_smul_lowPass_eq_and_norm_le`). This includes
the partition of `φ` itself, which has gap `N` if `φ.rOut ≤ 2^N φ.rIn`
(`ContDiffBump.isDyadicGap_inhomogeneousLittlewoodPaley`).

If the supports of `ψₖ`, `k < j - N`, stayed at a distance comparable to `2^j` from that of `ψⱼ`,
the product would have its spectrum in an annulus of size `2^j`, and its blocks with `|k - j|` large
would vanish. But the supports may touch a common sphere, and then the spectrum of the product may
contain the origin. This is the case of the customary paraproduct `∑ⱼ S_{j-1} u · Δⱼ v` built from a
cutoff function equal to `1` on the unit ball and supported in the ball of radius `2`. There the low
frequencies of the product only involve the frequencies of `S_{j-N} u` close to the sphere, where
the smooth symbols vanish to infinite order. Only boundedly many of the blocks `ψₖ(D) u` have
frequencies close to the sphere; they are split by
`TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_add_and_norm_le`, and the decay follows by
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add`. For the boundedly many
small indices `j`, the decay holds for every `Lʳ` function with spectrum in a ball of radius
`O(2^j)` (`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_index_lt`).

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

namespace TauCeti

variable {ψ : ℕ → E → ℝ} {N : ℕ}

/-- Let `ψ` have dyadic gap `N`. If the radius `R` separates the supports of the `ψₖ`, `k + N < j`,
from that of `ψⱼ`, then `∑_{k < j - N} ψₖ(D) f` is the sum of an `Lᵖ` function of norm
`O(t ^ M ‖f‖)` and of one with spectrum in the ball of radius `max (2^j a / 8) (R / (1 + t))`. The
error comes from the boundedly many `k` for which `ψₖ` is not supported in the ball of radius
`2^j a / 8`. -/
private theorem exists_sum_range_eq_add_and_norm_le (hψ : IsDyadicPartition ψ) (N M : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {R : ℝ},
      (∀ k ξ, k + N < j → ψ k ξ ≠ 0 → ‖ξ‖ ≤ R) → ∀ (f : Lp F p (volume : Measure E)) (t : ℝ),
      0 < t → t ≤ 1 / 2 → ∃ g h : Lp F p (volume : Measure E),
        ∑ k ∈ Finset.range (j - N), fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (f : 𝓢'(E, F)) =
          ((g + h : Lp F p (volume : Measure E)) : 𝓢'(E, F)) ∧
        ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
        IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F))
          (closedBall 0 (max (2 ^ j * (a / 8)) (R / (1 + t))))ᶜ := by
  obtain ⟨_, b, _, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (max b 0 / (a / 8)) (one_lt_two (α := ℝ))
  obtain ⟨C₁, _, h₁⟩ := hψ.exists_sum_range_fourierMultiplierCLM_eq_and_norm_le (F := F)
  -- The blocks of index `j - N - L ≤ k < j - N` add up to one block of a dyadic family.
  have hE : IsDyadicFamily fun j ξ ↦ ∑ k ∈ Finset.Ico (j - N - L) (j - N), ψ k ξ :=
    hψ.sum_of_forall_mem (L := N + L) fun j k hk ↦ by rw [Finset.mem_Ico] at hk; omega
  obtain ⟨C, hC, hsplit⟩ := hE.exists_fourierMultiplierCLM_eq_add_and_norm_le (F := F) M
  refine ⟨C, hC, fun {p} _ j {R} hR f t ht ht' ↦ ?_⟩
  obtain ⟨g₁, hg₁, -⟩ := h₁ (j - N - L) f
  obtain ⟨g, h, hgh, hg, hh⟩ := hsplit j (R := R) (fun ξ hξ ↦ by
    obtain ⟨k, hk, hkξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    rw [Finset.mem_Ico] at hk
    exact hR k ξ (by omega) hkξ) f t ht ht'
  refine ⟨g, g₁ + h, ?_, hg, ?_⟩
  · have hE' : fourierMultiplierCLM F (fun ξ ↦ ((∑ k ∈ Finset.Ico (j - N - L) (j - N), ψ k ξ : ℝ)
        : ℂ)) (f : 𝓢'(E, F)) = ∑ k ∈ Finset.Ico (j - N - L) (j - N),
          fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (f : 𝓢'(E, F)) := by
      simp_rw [Complex.ofReal_sum]
      rw [fourierMultiplierCLM_sum F fun k _ ↦ hψ.hasTemperateGrowth_ofReal k, _root_.sum_apply]
    rw [hE'] at hgh
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le _ L),
      ← Finset.range_eq_Ico, hg₁, hgh]
    simp only [Lp.toTemperedDistribution_add]
    abel
  · rw [Lp.toTemperedDistribution_add, FourierTransform.fourier_add]
    refine IsVanishingOn.add ?_ (hh.mono (Set.compl_subset_compl.2
      (closedBall_subset_closedBall (le_max_right _ _))))
    rw [← hg₁]
    refine isVanishingOn_fourier_sum_fourierMultiplierCLM (fun k hk ξ hξ ↦ ?_) _
    refine Complex.ofReal_eq_zero.2 ?_
    by_contra h0
    rw [Finset.mem_range] at hk
    refine hξ (mem_closedBall_zero_iff.2 (le_max_of_le_left ?_))
    calc ‖ξ‖ ≤ 2 ^ k * max b 0 := (hab k ξ h0).1.trans (by gcongr; exact le_max_left _ _)
      _ ≤ 2 ^ k * (2 ^ L * (a / 8)) := by
          gcongr
          exact ((div_lt_iff₀ (by positivity)).1 hL).le
      _ = 2 ^ (k + L) * (a / 8) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ j * (a / 8) := by gcongr; exacts [one_le_two, by omega]

/-- The radius arithmetic behind the gap in the spectrum of the paraproduct terms: if
`R ≥ 2^j a / 2` and `0 < t ≤ 1 / 2`, then `2^j a t / 3 ≤ R - max (2^j a / 8) (R / (1 + t))`. -/
private theorem mul_le_sub_max {j : ℕ} {a t R : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hR : 2 ^ j * a / 2 ≤ R) : 2 ^ j * (a / 3 * t) ≤ R - max (2 ^ j * (a / 8)) (R / (1 + t)) := by
  have hA : 0 < 2 ^ j * a := by positivity
  have h1 : 2 ^ j * (a / 3 * t) + 2 ^ j * (a / 8) ≤ R := by nlinarith
  have h2 : 2 ^ j * (a / 3 * t) + R / (1 + t) ≤ R := by
    have h3 : R / (1 + t) * (1 + t) = R := div_mul_cancel₀ _ (by positivity)
    have h4 : 2 ^ j * a / 3 ≤ R / (1 + t) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 ht.le]
  rcases max_cases (2 ^ j * (a / 8)) (R / (1 + t)) with h5 | h5 <;> linarith [h5.1]

/-- **Decay of the blocks for boundedly many indices.** For `b : ℝ` and `M J : ℕ` there is `C ≥ 0`,
depending only on `F`, `φ`, `b`, `M` and `J`, with the following property. If `x ∈ Lʳ` has
`‖x‖ ≤ P` and its spectrum lies in the closed ball of radius `2^j b` with `j < J`, then
`‖Δₖ x‖ ≤ C 2^{-M |k - j|} P` for every `k`: the blocks with `k ≥ j + L` vanish, and the remaining
pairs `(j, k)` lie in a bounded window. -/
theorem _root_.TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_index_lt
    (φ : ContDiffBump (0 : E)) (b : ℝ) (M J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → IsVanishingOn (𝓕 (x : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ →
      j < J → ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨L, hL⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  -- The nonzero blocks have `j < J` and `k < j + L`, so `|k - j|` is at most `W`.
  obtain ⟨W, hJW, hLW⟩ : ∃ W : ℕ, J ≤ W ∧ L ≤ W := ⟨max J L, le_max_left _ _, le_max_right _ _⟩
  refine ⟨max C₀ 0 * 2 ^ ((M : ℝ) * W), by positivity, fun {r} _ x j P hx hball hjJ k ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hC₀ k x
  refine ⟨w, hw, ?_⟩
  have h := Real.rpow_mul_le_of_add_le_imp_eq_zero one_le_two (s := 0) (L := W) (x := ‖w‖)
    (j := j) (k := k) (Nat.cast_nonneg M) (le_max_right C₀ 0) ((norm_nonneg _).trans hx)
    (fun hjk ↦ ?_) (hwn.trans (mul_le_mul (le_max_left _ _) hx (norm_nonneg _) (le_max_right _ _)))
    (by rw [zero_mul, Real.rpow_zero, one_mul])
  · rwa [zero_mul, Real.rpow_zero, one_mul, abs_sub_comm] at h
  rcases hjk with hjk | hjk
  · have hjk' : j + L ≤ k := by
      have : j + W ≤ k := by exact_mod_cast hjk
      omega
    have h0 : (w : 𝓢'(E, F)) = ((0 : Lp F r (volume : Measure E)) : 𝓢'(E, F)) := by
      rw [← hw, Lp.toTemperedDistribution_zero]
      exact hL j k x hball hjk'
    rw [Lp.toTemperedDistribution_injective h0, norm_zero]
  · have : k + W ≤ j := by exact_mod_cast hjk
    omega

section Product

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The properties of the products `(f, g) ↦ f • g` and `(f, g) ↦ g • f` used in the decay argument
common to the two paraproducts: additivity in the first argument, Hölder's inequality, and the fact
that spectra add up. -/
private structure IsSpectralProduct {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    [Fact (1 ≤ r)] (B : Lp G p₁ (volume : Measure E) →
    Lp H p₂ (volume : Measure E) → Lp F r (volume : Measure E)) : Prop where
  add_left (f₁ f₂ : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) :
    B (f₁ + f₂) g = B f₁ g + B f₂ g
  norm_le (f : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) :
    ‖B f g‖ ≤ ‖f‖ * ‖g‖
  isVanishingOn (f : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E))
    (K₁ K₂ : Set E) : IsCompact K₁ → IsCompact K₂ →
    IsVanishingOn (𝓕 (f : 𝓢'(E, G)) : 𝓢'(E, G)) K₁ᶜ →
    IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) K₂ᶜ →
    IsVanishingOn (𝓕 (B f g : 𝓢'(E, F)) : 𝓢'(E, F)) (K₁ + K₂)ᶜ

/-- The product of `S = ∑_{i < j - N} ψᵢ(D) f` and of a function `g` with spectrum in the support of
`ψⱼ` has norm `O(‖f‖ ‖g‖)` and spectrum in a ball of radius `O(2^j)`. -/
private theorem exists_norm_apply_le_and_isVanishingOn (hψ : IsDyadicPartition ψ) (N : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      {B : Lp G p₁ (volume : Measure E) → Lp H p₂ (volume : Measure E) →
        Lp F r (volume : Measure E)}, IsSpectralProduct B →
      ∀ (f S : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) (j : ℕ),
        (S : 𝓢'(E, G)) = ∑ i ∈ Finset.range (j - N),
          fourierMultiplierCLM G (fun ξ ↦ (ψ i ξ : ℂ)) (f : 𝓢'(E, G)) →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) (tsupport (ψ j))ᶜ →
        ‖B S g‖ ≤ C * (‖f‖ * ‖g‖) ∧
          IsVanishingOn (𝓕 (B S g : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ := by
  obtain ⟨b, hb, hts⟩ := hψ.exists_nonneg_and_tsupport_subset_closedBall
  obtain ⟨C, hC, h⟩ := hψ.exists_sum_range_fourierMultiplierCLM_eq_and_norm_le (F := G)
  refine ⟨C, 2 * b, hC, fun {_ _ _} _ _ _ {B} hB f S g j hS hg ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨S', hS', hSn⟩ := h (j - N) f
    rw [Lp.toTemperedDistribution_injective (hS.trans hS'), ← mul_assoc]
    exact (hB.norm_le _ _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg g))
  have hSv : IsVanishingOn (𝓕 (S : 𝓢'(E, G)) : 𝓢'(E, G)) (closedBall 0 (2 ^ j * b))ᶜ := by
    rw [hS]
    refine isVanishingOn_fourier_sum_fourierMultiplierCLM (fun i hi ξ hξ ↦ ?_) _
    refine Complex.ofReal_eq_zero.2 ?_
    by_contra h0
    exact hξ (hts i j (by rw [Finset.mem_range] at hi; omega) (subset_tsupport _ h0))
  refine (hB.isVanishingOn _ _ _ _ (isCompact_closedBall _ _) (hψ.hasCompactSupport j) hSv
    hg).mono (Set.compl_subset_compl.2 ?_)
  refine (Set.add_subset_add subset_rfl (hts j j le_rfl)).trans ?_
  rw [closedBall_add_closedBall (by positivity) (by positivity), zero_add]
  exact closedBall_subset_closedBall (by linarith)

/-- For large `j`, the product of `S = ∑_{i < j - N} ψᵢ(D) f` and of a function `g` with spectrum in
the support of `ψⱼ` has no frequencies in the ball of radius `2^j a t`, up to an error of norm
`O(t ^ M ‖f‖ ‖g‖)`. -/
private theorem exists_apply_eq_add_and_norm_le (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N)
    (M : ℕ) :
    ∃ (C a : ℝ) (J : ℕ), 0 ≤ C ∧ 0 < a ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
      [Fact (1 ≤ r)] {B : Lp G p₁ (volume : Measure E) → Lp H p₂ (volume : Measure E) →
        Lp F r (volume : Measure E)}, IsSpectralProduct B →
      ∀ (f S : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) (j : ℕ), J ≤ j →
        (S : 𝓢'(E, G)) = ∑ i ∈ Finset.range (j - N),
          fourierMultiplierCLM G (fun ξ ↦ (ψ i ξ : ℂ)) (f : 𝓢'(E, G)) →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) (tsupport (ψ j))ᶜ →
        ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp F r (volume : Measure E), B S g = y + z ∧
          ‖y‖ ≤ t ^ M * (C * (‖f‖ * ‖g‖)) ∧
          IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * (a * t))) := by
  obtain ⟨a, ha, hsep⟩ := hψ.exists_forall_exists_separating_radius hN
  obtain ⟨b, _, hts⟩ := hψ.exists_nonneg_and_tsupport_subset_closedBall
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 / a) (one_lt_two (α := ℝ))
  obtain ⟨C, hC, h⟩ := exists_sum_range_eq_add_and_norm_le (F := G) hψ N M ha
  refine ⟨C, a / 3, J, hC, by positivity, fun {_ _ _} _ _ _ {B} hB f S g j hJj hS hg t ht ht' ↦ ?_⟩
  obtain ⟨R, hR, hlow, hhigh⟩ := hsep j
  have hR2 : 2 ^ j * a / 2 ≤ R := by
    have : 2 ≤ 2 ^ j * a := ((div_lt_iff₀ ha).1 hJ).le.trans (by gcongr; exact one_le_two)
    linarith
  have hKR : ∀ η ∈ tsupport (ψ j), R ≤ ‖η‖ :=
    closure_minimal (t := {η : E | R ≤ ‖η‖}) hhigh (isClosed_le continuous_const continuous_norm)
  have hK : tsupport (ψ j) ⊆ closedBall 0 (2 ^ j * b) \ ball 0 R := fun η hη ↦
    ⟨hts j j le_rfl hη, by rw [mem_ball_zero_iff, not_lt]; exact hKR η hη⟩
  obtain ⟨y, z, hyz, hy, hz⟩ := h j hlow f t ht ht'
  refine ⟨B y g, B z g, ?_, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_injective (hS.trans hyz), hB.add_left]
  · exact ((hB.norm_le _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg g))).trans_eq
      (by ring)
  · -- The sum of the two spectra avoids the ball of radius `R - max (2^j a / 8) (R / (1 + t))`.
    refine (hB.isVanishingOn _ _ _ _ (isCompact_closedBall _ _) (hψ.hasCompactSupport j) hz hg).mono
      (Set.subset_compl_comm.1 ((Set.add_subset_add subset_rfl hK).trans <|
        (closedBall_zero_add_diff_ball_subset _ _ _).trans <| (Set.sdiff_subset_compl _ _).trans <|
          Set.compl_subset_compl.2 (ball_subset_ball (mul_le_sub_max ha ht ht' hR2))))

/-- The decay argument common to the two paraproducts. -/
private theorem exists_littlewoodPaleyBlock_apply_eq_and_norm_le (φ : ContDiffBump (0 : E))
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      {B : Lp G p₁ (volume : Measure E) → Lp H p₂ (volume : Measure E) →
        Lp F r (volume : Measure E)}, IsSpectralProduct B →
      ∀ (f S : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) (j : ℕ),
        (S : 𝓢'(E, G)) = ∑ i ∈ Finset.range (j - N),
          fourierMultiplierCLM G (fun ξ ↦ (ψ i ξ : ℂ)) (f : 𝓢'(E, G)) →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) (tsupport (ψ j))ᶜ →
        ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
          littlewoodPaleyBlock F φ k (B S g : 𝓢'(E, F)) = w ∧
          ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖f‖ * ‖g‖) := by
  obtain ⟨C₁, b, hC₁, h₁⟩ := exists_norm_apply_le_and_isVanishingOn (F := F) (G := G) (H := H) hψ N
  obtain ⟨C₂, a, J, hC₂, ha, h₂⟩ :=
    exists_apply_eq_add_and_norm_le (F := F) (G := G) (H := H) hψ hN M
  obtain ⟨C₃, hC₃, h₃⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_index_lt (F := F) φ b M J
  obtain ⟨C₄, hC₄, h₄⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add (F := F) φ ha b M
  refine ⟨(C₃ + C₄) * (C₁ + C₂), by positivity, fun {_ _ _} _ _ _ {B} hB f S g j hS hg k ↦ ?_⟩
  obtain ⟨hx, hball⟩ := h₁ hB f S g j hS hg
  set P := (C₁ + C₂) * (‖f‖ * ‖g‖)
  have _ : 0 ≤ P := by positivity
  have hxP : ‖B S g‖ ≤ P := hx.trans (by simp only [P]; gcongr; linarith)
  have hfin {C : ℝ} (hC : C ≤ C₃ + C₄) : C * 2 ^ (-(M * |(k : ℝ) - j|)) * P ≤
      (C₃ + C₄) * (C₁ + C₂) * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖f‖ * ‖g‖) :=
    calc _ ≤ (C₃ + C₄) * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by gcongr
      _ = _ := by simp only [P]; ring
  rcases lt_or_ge j J with hjJ | hJj
  · obtain ⟨w, hw, hwn⟩ := h₃ (B S g) j P hxP hball hjJ k
    exact ⟨w, hw, hwn.trans (hfin (by linarith))⟩
  · obtain ⟨w, hw, hwn⟩ := h₄ (B S g) j P hxP hball (fun t ht ht' ↦ by
      obtain ⟨y, z, hyz, hy, hz⟩ := h₂ hB f S g j hJj hS hg t ht ht'
      refine ⟨y, z, hyz, hy.trans ?_, hz⟩
      simp only [P]
      gcongr
      linarith) k
    exact ⟨w, hw, hwn.trans (hfin (by linarith))⟩

end Product

/-- **Off-diagonal decay of the terms of the paraproduct `T_u v`, for an arbitrary dyadic
partition.** Let the smooth dyadic partition `ψ` have dyadic gap `N`, let `φ` be a bump function and
`M` a natural number. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ` and `M`, with the following
property, for `1/r = 1/p₁ + 1/p₂`. If `S = ∑_{i < j - N} ψᵢ(D) f` with `f ∈ L^{p₁}`, and the
spectrum of `g ∈ L^{p₂}` lies in the support of `ψⱼ`, then the Littlewood–Paley block `Δₖ (S · g)`
of `φ` is an `Lʳ` function of norm at most `C 2^{-M |k - j|} ‖f‖_{p₁} ‖g‖_{p₂}`. -/
theorem IsDyadicPartition.exists_littlewoodPaleyBlock_lowPass_smul_eq_and_norm_le
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] (f S : Lp ℂ p₁ (volume : Measure E))
      (g : Lp F p₂ (volume : Measure E)) (j : ℕ),
      (S : 𝓢'(E, ℂ)) = ∑ i ∈ Finset.range (j - N),
        fourierMultiplierCLM ℂ (fun ξ ↦ (ψ i ξ : ℂ)) (f : 𝓢'(E, ℂ)) →
      IsVanishingOn (𝓕 (g : 𝓢'(E, F)) : 𝓢'(E, F)) (tsupport (ψ j))ᶜ →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k ((S • g : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖f‖ * ‖g‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_littlewoodPaleyBlock_apply_eq_and_norm_le (F := F) (G := ℂ) (H := F) φ hψ hN M
  exact ⟨C, hC, h (B := fun f g ↦ f • g) ⟨Lp.smul_add, Lp.norm_smul_le,
    fun _ _ _ _ hK₁ hK₂ hf hg ↦ Lp.isVanishingOn_fourier_smul hK₁ hK₂ hf hg⟩⟩

/-- **Off-diagonal decay of the terms of the paraproduct `T_v u`, for an arbitrary dyadic
partition.** This is
`TauCeti.IsDyadicPartition.exists_littlewoodPaleyBlock_lowPass_smul_eq_and_norm_le` with the roles
of the factors exchanged: the low-frequency factor `S = ∑_{i < j - N} ψᵢ(D) f` is vector-valued, and
the spectrum of the scalar factor `g` lies in the support of `ψⱼ`. -/
theorem IsDyadicPartition.exists_littlewoodPaleyBlock_smul_lowPass_eq_and_norm_le
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] (g : Lp ℂ p₁ (volume : Measure E))
      (f S : Lp F p₂ (volume : Measure E)) (j : ℕ),
      (S : 𝓢'(E, F)) = ∑ i ∈ Finset.range (j - N),
        fourierMultiplierCLM F (fun ξ ↦ (ψ i ξ : ℂ)) (f : 𝓢'(E, F)) →
      IsVanishingOn (𝓕 (g : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (tsupport (ψ j))ᶜ →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k ((g • S : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖g‖ * ‖f‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_littlewoodPaleyBlock_apply_eq_and_norm_le (F := F) (G := F) (H := ℂ) φ hψ hN M
  refine ⟨C, hC, fun g f S j hS hg k ↦ ?_⟩
  rw [mul_comm ‖g‖]
  exact h (B := fun f g ↦ g • f) ⟨fun f₁ f₂ g ↦ Lp.add_smul g f₁ f₂,
    fun f g ↦ (Lp.norm_smul_le g f).trans_eq (mul_comm _ _),
    fun _ _ K₁ K₂ hK₁ hK₂ hf hg ↦
      add_comm K₂ K₁ ▸ Lp.isVanishingOn_fourier_smul hK₂ hK₁ hg hf⟩ f S g j hS hg k

end TauCeti
