/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Almost diagonal operators on Besov spaces

Let `T` be a continuous linear map of tempered distributions which moves frequencies between the
Littlewood–Paley blocks only a little: for a real number `N`, the block `Δⱼ T Δₖ u` is an `Lᵖ`
function with

`‖Δⱼ T Δₖ u‖_p ≤ K 2^{-N |j - k|} ‖Δₖ u‖_p`.

If `N > |s|`, then `T` maps `B^s_{p,q}` boundedly to itself, for all `1 ≤ p, q ≤ ∞`
(`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_le`). This is a case of
a reconstruction theorem for series `∑ₖ uₖ` of tempered distributions, here with `uₖ = T Δₖ u`: if
`2^{ks} ‖Δⱼ uₖ‖_p ≤ K 2^{-N |j - k|} wₖ` with `w ∈ ℓ^q`, then the series converges in the tempered
distributions to an element of `B^s_{p,q}` of norm `O(‖w‖)`
(`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le`). Indeed the
weighted interaction `2^{js} 2^{-N |j - k|} 2^{-ks}` of the blocks `j` and `k` is at most
`r^{|j - k|}` with `r = 2^{|s| - N} < 1`, so the weighted blocks of the sum are the row sums of a
matrix with geometric decay away from the diagonal, applied to the sequence `w`. Grouping
the terms by the offset `d = k - j ∈ ℤ` gives a series in `ℓ^q(ℕ, Lᵖ)` whose `d`-th term has norm
`O(r^{|d|} ‖w‖)` (`lp.exists_hasSum_and_norm_le_of_summable`).

Multiplication by a smooth function and pullback by a diffeomorphism with bounded derivatives are
almost diagonal in this sense, and this is how they are shown to be bounded on Besov spaces. For
the blocks above the diagonal the decay comes from smoothness: if the derivatives of order `M` of
a tempered distribution `T` along an orthonormal basis are `Lᵖ` functions of norm at most `A`,
then the reverse Bernstein inequality on the `(j+1)`-st dyadic annulus bounds the block
`Δ_{j+1} T` by a constant multiple of `2^{-jM} A`
(`TauCeti.exists_norm_littlewoodPaleyBlock_succ_le_of_iteratedLineDerivOp`).

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.8.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.4.
-/

public section

noncomputable section

open MeasureTheory Distribution
open scoped ENNReal SchwartzMap LineDeriv FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

open TemperedDistribution

/-- **Blocks of a smooth distribution.** Let `M` be a natural number. There is `C`, depending only
on `F`, `φ` and `M`, with the following property. Let the block `Δ_{j+1} T` of a tempered
distribution be an `Lᵖ` function `w`, and let the derivatives `∂_{b_{i₁}} ⋯ ∂_{b_{i_M}} T` of order
`M` along the standard orthonormal basis `b` be `Lᵖ` functions of norm at most `A`. Then
`‖w‖_p ≤ C A / (2^j)^M`. -/
theorem exists_norm_littlewoodPaleyBlock_succ_le_of_iteratedLineDerivOp
    (φ : ContDiffBump (0 : E)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (T : 𝓢'(E, F))
      (w : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ (j + 1) T = w → ∀ {A : ℝ},
      (∀ i : Fin M → Fin (Module.finrank ℝ E), ∃ y : Lp F p (volume : Measure E),
        ∂^{⇑(stdOrthonormalBasis ℝ E) ∘ i} T = y ∧ ‖y‖ ≤ A) →
      ‖w‖ ≤ C * A / (2 ^ j) ^ M := by
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨Cr, hCr, hrev⟩ :=
    b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (2 * φ.rOut / φ.rIn)
  obtain ⟨CΔ, hΔ⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  have hrIn := φ.rIn_pos
  refine ⟨(Cr / φ.rIn) ^ M * Module.finrank ℝ E ^ M * max CΔ 0, by positivity,
    fun {p} _ j T w hw {A} hA ↦ ?_⟩
  have hR : (0 : ℝ) < 2 ^ j * φ.rIn := by positivity
  -- `w` has spectrum in the `(j+1)`-st dyadic annulus.
  have hwv : IsVanishingOn (𝓕 (w : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.ball 0 (2 ^ j * φ.rIn) ∪
        (Metric.closedBall 0 (2 * φ.rOut / φ.rIn * (2 ^ j * φ.rIn)))ᶜ) := by
    rw [φ.two_mul_rOut_div_rIn_mul, ← hw]
    simpa only [Set.compl_sdiff, Set.union_comm] using
      isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j _
  -- Its derivatives are the blocks of those of `T`.
  choose y hy hyn using hA
  choose z hz hzn using fun i ↦ hΔ (j + 1) (y i)
  have hder (i : Fin M → Fin (Module.finrank ℝ E)) : ∂^{⇑b ∘ i} (w : 𝓢'(E, F)) = z i := by
    rw [← hw, ← littlewoodPaleyBlock_iteratedLineDerivOp, hy i, hz i]
  calc ‖w‖ ≤ (Cr / (2 ^ j * φ.rIn)) ^ M * ∑ i, ‖z i‖ := hrev M hR w z hwv hder
    _ ≤ (Cr / (2 ^ j * φ.rIn)) ^ M * ∑ _i : Fin M → Fin (Module.finrank ℝ E), max CΔ 0 * A := by
        gcongr with i
        exact (hzn i).trans (mul_le_mul (le_max_left _ _) (hyn i) (norm_nonneg _)
          (le_max_right _ _))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, div_pow, mul_pow]
        push_cast
        field_simp

/-- **Off-diagonal decay between Littlewood–Paley blocks.** Let `T` be a map of tempered
distributions and `M` a natural number, and let `1 ≤ p ≤ ∞`. Suppose that, whenever the block
`Δₖ u` of a tempered distribution is an `Lᵖ` function `f`, the block `Δₖ T f` is an `Lᵖ` function
of norm at most `K₀ ‖f‖_p`, for `j > k` the block `Δⱼ T f` is one of norm at most
`K₁ (2^k / 2^j)^M ‖f‖_p`, and, for `k = k' + 1`, every block `Δⱼ T f` is one of norm at most
`K₂ (2^j / (2^{k'} φ.rIn))^M ‖f‖_p`. Then every block `Δⱼ T f` of such an `f` is an `Lᵖ`
function of norm at most `(K₁ + K₂ (2 / φ.rIn)^M + K₀) 2^{-M |j - k|} ‖f‖_p`. The hypotheses
hold when they hold for all `f` with spectrum in the ball of radius `2^k φ.rOut`
(`TauCeti.isVanishingOn_fourier_littlewoodPaleyBlock`), respectively in the annulus
`2^{k'} φ.rIn ≤ ‖ξ‖ ≤ 2^{k'+1} φ.rOut` (`TauCeti.isVanishingOn_fourier_littlewoodPaleyBlock_succ`).
-/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_block_le (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : 𝓢'(E, F) → 𝓢'(E, F)) {M : ℕ} {K₀ K₁ K₂ : ℝ} (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₀ : ∀ (k : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ k u = f → ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ k (T f) = v ∧ ‖v‖ ≤ K₀ * ‖f‖)
    (h₁ : ∀ {j k : ℕ}, k < j → ∀ (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ k u = f → ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (T f) = v ∧ ‖v‖ ≤ K₁ * ((2 : ℝ) ^ k / 2 ^ j) ^ M * ‖f‖)
    (h₂ : ∀ (j k : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ (k + 1) u = f → ∃ v : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (T f) = v ∧
          ‖v‖ ≤ K₂ * ((2 : ℝ) ^ j / (2 ^ k * φ.rIn)) ^ M * ‖f‖)
    (j k : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E))
    (hf : littlewoodPaleyBlock F φ k u = f) :
    ∃ v : Lp F p (volume : Measure E), littlewoodPaleyBlock F φ j (T f) = v ∧
      ‖v‖ ≤ (K₁ + K₂ * (2 / φ.rIn) ^ M + K₀) * (2 : ℝ) ^ (-(M * |(j : ℝ) - k|)) * ‖f‖ := by
  have hrIn := φ.rIn_pos
  have h₂' : 0 ≤ K₂ * (2 / φ.rIn) ^ M := by positivity
  have hK (K : ℝ) (hKK : K ≤ K₁ + K₂ * (2 / φ.rIn) ^ M + K₀) :
      K * (2 : ℝ) ^ (-(M * |(j : ℝ) - k|)) * ‖f‖ ≤
        (K₁ + K₂ * (2 / φ.rIn) ^ M + K₀) * (2 : ℝ) ^ (-(M * |(j : ℝ) - k|)) * ‖f‖ := by
    gcongr
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · -- High output frequency.
    obtain ⟨v, hv, hvn⟩ := h₁ hkj u f hf
    refine ⟨v, hv, (hvn.trans_eq ?_).trans (hK K₁ (by linarith))⟩
    rw [Real.pow_div_pow_pow_eq_rpow_of_le two_pos hkj.le]
  · -- Equal frequencies.
    obtain ⟨v, hv, hvn⟩ := h₀ k u f hf
    refine ⟨v, hv, ?_⟩
    calc ‖v‖ ≤ K₀ * (2 : ℝ) ^ (-(M * |(k : ℝ) - k|)) * ‖f‖ := by simpa using hvn
      _ ≤ _ := hK _ (by linarith)
  · -- High input frequency.
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨v, hv, hvn⟩ := h₂ j k u f hf
    refine ⟨v, hv, (hvn.trans_eq ?_).trans (hK (K₂ * (2 / φ.rIn) ^ M) (by linarith))⟩
    rw [abs_sub_comm, ← Real.pow_div_pow_pow_eq_rpow_of_le two_pos hjk.le, div_pow, div_pow,
      div_pow, mul_pow, pow_succ]
    field_simp
    ring

namespace BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Moving the weight `2^{s k}` of a norm `x` with off-diagonal decay `2^{-N |j - k|}` from the
index `k` to the index `j`, with exponent `t`, costs at most `2^{|t| |j - k|}`. -/
private theorem two_rpow_mul_two_rpow_mul_le {N K x y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) {j k : ℕ}
    (h : 2 ^ (s * k) * x ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * y) (t : ℝ) :
    2 ^ (t * j) * (2 ^ ((s - t) * k) * x) ≤ K * 2 ^ ((|t| - N) * |(j : ℝ) - k|) * |y| := by
  have ht : t * (j - k) ≤ |t| * |(j : ℝ) - k| := (le_abs_self _).trans_eq (abs_mul _ _)
  calc 2 ^ (t * j) * (2 ^ ((s - t) * k) * x)
      = 2 ^ (t * (j - k)) * (2 ^ (s * k) * x) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        ring_nf
    _ ≤ 2 ^ (|t| * |(j : ℝ) - k|) * (K * 2 ^ (-(N * |(j : ℝ) - k|)) * |y|) := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two ht)
          (h.trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_abs_self _
    _ = K * 2 ^ ((|t| - N) * |(j : ℝ) - k|) * |y| := by
        rw [show (|t| - N) * |(j : ℝ) - k| = |t| * |(j : ℝ) - k| + -(N * |(j : ℝ) - k|) by ring,
          Real.rpow_add two_pos]
        ring

/-- The series of `exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le` converges in the
tempered distributions: for `s' = s - (N - |s|)`, the norms of its terms in `B^{s'}_{p,∞}` decay
geometrically, so it converges absolutely in that space. -/
private theorem exists_hasSum_of_littlewoodPaleyBlock_le {N : ℝ} (hN : |s| < N) {K : ℝ}
    (hK : 0 ≤ K) (u : ℕ → 𝓢'(E, F)) (w : lp (fun _ : ℕ ↦ ℝ) q)
    (hu : ∀ j k : ℕ, ∃ v : Lp F p (volume : Measure E), littlewoodPaleyBlock F φ j (u k) = v ∧
      2 ^ (s * k) * ‖v‖ ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * w k) :
    ∃ U : 𝓢'(E, F), HasSum u U := by
  set r : ℝ := 2 ^ (|s| - N)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  choose v hv hvn using hu
  set s' := s - (N - |s|) with hs'
  have hs'N : |s'| ≤ N :=
    abs_le.2 ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s, abs_nonneg s]⟩
  have hbound (j k : ℕ) : 2 ^ (s' * j) * ‖v j k‖ ≤ K * ‖w‖ * r ^ k := by
    have h1 : (2 : ℝ) ^ ((|s'| - N) * |(j : ℝ) - k|) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    have h2 : r ^ k * (2 : ℝ) ^ ((s - s') * k) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        show (|s| - N) * k + (s - s') * k = 0 by rw [hs']; ring, Real.rpow_zero]
    calc 2 ^ (s' * j) * ‖v j k‖
        = r ^ k * (2 ^ (s' * j) * (2 ^ ((s - s') * k) * ‖v j k‖)) := by
          linear_combination (-(2 ^ (s' * j) * ‖v j k‖)) * h2
      _ ≤ r ^ k * (K * 1 * ‖w‖) := by
          refine mul_le_mul_of_nonneg_left
            ((two_rpow_mul_two_rpow_mul_le hK (norm_nonneg _) (hvn j k) s').trans ?_)
            (by positivity)
          gcongr
          exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' w k
      _ = K * ‖w‖ * r ^ k := by ring
  choose V hV hVn using fun k ↦
    exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le (φ := φ)
      (fun j ↦ v j k) (fun j ↦ hv j k) (hbound · k)
  have hsum : Summable V := .of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hr1).mul_left (K * ‖w‖)) hVn
  refine ⟨_, (hsum.hasSum.map (toDistrCLM F φ s' p ∞)
    (toDistrCLM F φ s' p ∞).continuous).congr_fun fun k ↦ ?_⟩
  rw [Function.comp_apply, toDistrCLM_apply, hV]

/-- **Reconstruction from almost diagonal pieces.** Let `N` be a real number with `|s| < N` and let
`uₖ` be tempered distributions. If every block `Δⱼ uₖ` is an `Lᵖ` function with
`2^{ks} ‖Δⱼ uₖ‖_p ≤ K 2^{-N |j - k|} wₖ` for a sequence `w ∈ ℓ^q`, then `∑ₖ uₖ` converges in the
tempered distributions to an element of `B^s_{p,q}`, of norm at most `K ∑_{d ∈ ℤ} r^{|d|} ‖w‖` for
`r = 2^{|s| - N} < 1`. -/
theorem exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le
    {N : ℝ} (hN : |s| < N) {K : ℝ} (hK : 0 ≤ K) (u : ℕ → 𝓢'(E, F)) (w : lp (fun _ : ℕ ↦ ℝ) q)
    (hu : ∀ j k : ℕ, ∃ v : Lp F p (volume : Measure E), littlewoodPaleyBlock F φ j (u k) = v ∧
      2 ^ (s * k) * ‖v‖ ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * w k) :
    ∃ v : BesovSpace F φ s p q, HasSum u v.toDistr ∧
      ‖v‖ ≤ K * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - N)) ^ d.natAbs) * ‖w‖ := by
  obtain ⟨U, hU⟩ := exists_hasSum_of_littlewoodPaleyBlock_le hN hK u w hu
  set r : ℝ := 2 ^ (|s| - N)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  choose v hv hvn using hu
  -- The weighted blocks of the sum are the row sums of a matrix with geometric decay.
  set c : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)
  have hentry (j k : ℕ) : ‖c j • v j k‖ ≤ K * r ^ ((k : ℤ) - j).natAbs * ‖w k‖ := by
    have hr : r ^ ((k : ℤ) - j).natAbs = (2 : ℝ) ^ ((|s| - N) * |(j : ℝ) - k|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, Int.cast_abs,
        abs_sub_comm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), hr]
    simpa using two_rpow_mul_two_rpow_mul_le hK (norm_nonneg _) (hvn j k) s
  have hsum : Summable fun d : ℤ ↦ r ^ d.natAbs :=
    summable_int_iff_summable_nat_and_neg.2
      ⟨by simpa using summable_geometric_of_lt_one hr0 hr1,
        by simpa using summable_geometric_of_lt_one hr0 hr1⟩
  obtain ⟨W, hWj, hWn⟩ := lp.exists_hasSum_and_norm_le_of_summable w
    (fun d ↦ by positivity) hsum hK (fun j k ↦ c j • v j k) hentry
  have hW (j : ℕ) : (W j : 𝓢'(E, F)) = c j • littlewoodPaleyBlock F φ j U := by
    refine ((hWj j).map (Lp.toTemperedDistributionCLM F volume p)
      (Lp.toTemperedDistributionCLM F volume p).continuous).unique
      ((hU.map (c j • littlewoodPaleyBlock F φ j)
        (c j • littlewoodPaleyBlock F φ j).continuous).congr_fun fun k ↦ ?_)
    simp only [Function.comp_apply, map_smul, smul_apply, Lp.toTemperedDistributionCLM_apply, hv]
  exact ⟨⟨U, W, hW⟩, hU, by rwa [← norm_weightedBlocks]⟩

/-- **Almost diagonal operators are bounded on Besov spaces.** Let `T` be a continuous linear map
of tempered distributions, `N` a real number with `|s| < N` and `u ∈ B^s_{p,q}`. If every block
`Δⱼ T Δₖ u` is an `Lᵖ` function of norm at most `K 2^{-N |j - k|} ‖Δₖ u‖_p`, then `T u` lies in
`B^s_{p,q}`, with norm at most `K ∑_{d ∈ ℤ} r^{|d|} ‖u‖` for `r = 2^{|s| - N} < 1`. -/
theorem exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_le
    (T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)) {N : ℝ} (hN : |s| < N) {K : ℝ} (hK : 0 ≤ K)
    (u : BesovSpace F φ s p q)
    (hT : ∀ j k : ℕ, ∃ v : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j (T (u.block k : 𝓢'(E, F))) = v ∧
        ‖v‖ ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * ‖u.block k‖) :
    ∃ v : BesovSpace F φ s p q, v.toDistr = T u.toDistr ∧
      ‖v‖ ≤ K * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - N)) ^ d.natAbs) * ‖u‖ := by
  obtain ⟨v, hv, hvn⟩ := exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le
    (φ := φ) (s := s) (p := p) hN hK (fun k ↦ T (u.block k : 𝓢'(E, F))) u.weightedBlockNorms
    fun j k ↦ by
      obtain ⟨v, hv, hvn⟩ := hT j k
      refine ⟨v, hv, ?_⟩
      rw [weightedBlockNorms_apply, mul_left_comm]
      gcongr
  refine ⟨v, hv.unique (((hasSum_littlewoodPaleyBlock φ u.toDistr).map T T.continuous).congr_fun
    fun k ↦ ?_), by rwa [norm_weightedBlockNorms] at hvn⟩
  rw [Function.comp_apply, coe_block]

end BesovSpace

end TauCeti
