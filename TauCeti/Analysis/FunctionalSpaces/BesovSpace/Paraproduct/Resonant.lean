/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.One
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Ball
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.SingleBlock
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bony's resonant remainder

For a bump function `φ` and gap `N : ℕ`, Bony's decomposition
(`TauCeti.BesovSpace.lowPass_smul_lowPass`) splits `S_M u · S_M v` into two paraproducts and the
truncated resonant remainder. Each piece
`Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v` (`TauCeti.BesovSpace.resonantTerm`) is spectrally supported in the
ball `‖ξ‖ ≤ 2 ^ j (1 + 2 ^ N) φ.rOut` (`TauCeti.BesovSpace.isVanishingOn_fourier_resonantTerm`).
Reconstructing Besov norms from dyadic-ball series (`exists_hasSum_toDistr_and_norm_le_of_ball`)
for `0 < α + β` yields Bahouri–Chemin–Danchin, Theorem 2.85. The argument only uses the spectral
localisation and the size of the factors, so it is carried out for sequences of `Lᵖ` functions with
spectra in dyadic balls:

* `TauCeti.BesovSpace.exists_hasSum_smul_sum_Icc_and_norm_le`: the resonant estimate for such
  sequences, and `TauCeti.BesovSpace.tendsto_sum_smul_sum_of_hasSum`: convergence of the truncated
  sums which appear in Bony's decomposition. Both rest on the weighted bound
  `TauCeti.BesovSpace.two_rpow_mul_norm_smul_sum_le` on a single term.
* `TauCeti.BesovSpace.resonantCLM`: `B^α_{p₁,q₁} × B^β_{p₂,q₂} →L[ℂ] B^{α + β}_{r,q}` for
  `0 < α + β`, `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`, with uniform norm bound, truncated-sum
  convergence (`tendsto_sum_block_smul_sum_resonantCLM`), and scalar symmetry
  (`toDistr_resonantCLM_comm`).
* Single-block (`toDistr_resonantCLM_of_block_eq_zero`) and constant-`1`
  (`toDistr_resonantCLM_one_left`, `toDistr_resonantCLM_one_right`) identities; companion
  paraproduct estimates live in `TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Estimate`,
  and the Bony product (`TauCeti.BesovSpace.smulL`) lives in
  `TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product`.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Theorem 2.85 (resonant remainder).
-/

public section

noncomputable section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

section Sequence

/-! ### Resonant series of `Lᵖ` functions with spectra in dyadic balls -/

omit [CompleteSpace F] in
/-- **The weighted bound on a term of the resonant part.** For a window `t ⊆ [j - N, j + N]`, moving
the dyadic weight `2 ^ (β j)` of `xⱼ · ∑_{k ∈ t} yₖ` onto the indices `k` costs at most
`2 ^ (|β| (N + 1))`. -/
theorem two_rpow_mul_norm_smul_sum_le (α β : ℝ) (N j : ℕ) {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] {t : Finset ℕ} (ht : t ⊆ Finset.Icc (j - N) (j + N))
    (x : ℕ → Lp ℂ p₁ (volume : Measure E)) (y : ℕ → Lp F p₂ (volume : Measure E)) :
    2 ^ ((α + β) * j) * ‖(x j • ∑ k ∈ t, y k : Lp F r (volume : Measure E))‖ ≤
      2 ^ (|β| * (N + 1 : ℕ)) * (2 ^ (α * j) * ‖x j‖ *
        ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * ‖y k‖) := by
  have hnorm : ‖(x j • ∑ k ∈ t, y k : Lp F r (volume : Measure E))‖ ≤
      ‖x j‖ * ∑ k ∈ Finset.Icc (j - N) (j + N), ‖y k‖ :=
    (Lp.norm_smul_le _ _).trans <| mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ norm_nonneg _) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans <|
    TauCeti.two_rpow_mul_mul_sum_Icc_le α β N j (x := fun i ↦ ‖x i‖) (norm_nonneg _)
      fun _ _ ↦ norm_nonneg _

/-- **The resonant estimate for functions with spectra in dyadic balls** (Bahouri–Chemin–Danchin,
Theorem 2.85). Let `0 < α + β`, let `N` be a gap, and let `xⱼ ∈ L^{p₁}` and `yⱼ ∈ L^{p₂}` have their
spectra in the ball of radius `2^j b`. If `2^{αj} ‖xⱼ‖` is dominated by `a ∈ ℓ^{q₁}` and
`2^{βj} ‖yⱼ‖` by `c ∈ ℓ^{q₂}`, then `∑ⱼ xⱼ · ∑_{|k - j| ≤ N} yₖ` converges in the tempered
distributions to an element of `B^{α+β}_{r,q}` of norm at most `C ‖a‖ ‖c‖`, where
`1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`. The constant depends on `φ`, `N`, `α`, `β` and `b`, but
not on the exponents. No cancellation or partition of unity is needed, so this applies to the blocks
of any dyadic family. -/
theorem exists_hasSum_smul_sum_Icc_and_norm_le (φ : ContDiffBump (0 : E)) (N : ℕ) {α β : ℝ}
    (hαβ : 0 < α + β) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (x : ℕ → Lp ℂ p₁ (volume : Measure E)) (y : ℕ → Lp F p₂ (volume : Measure E))
      (a : lp (fun _ : ℕ ↦ ℝ) q₁) (c : lp (fun _ : ℕ ↦ ℝ) q₂),
      (∀ j, IsVanishingOn (𝓕 (x j : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j, IsVanishingOn (𝓕 (y j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j : ℕ, 2 ^ (α * j) * ‖x j‖ ≤ a j) → (∀ j : ℕ, 2 ^ (β * j) * ‖y j‖ ≤ c j) →
      ∃ z : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k :
          Lp F r (volume : Measure E)) : 𝓢'(E, F))) z.toDistr ∧ ‖z‖ ≤ C * ‖a‖ * ‖c‖ := by
  obtain ⟨C₀, hC₀, hball⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_ball (F := F) φ hαβ ((1 + 2 ^ N) * b)
  set K : ℝ := 2 ^ (|β| * (N + 1 : ℕ))
  have hK : 0 ≤ K := by positivity
  refine ⟨C₀ * K * (2 * (N + 1 : ℕ)), by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ x y a c hx hy ha hc ↦ ?_⟩
  obtain ⟨d, hd_eq, hd⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le c (N + 1)
  obtain ⟨z, hz, hzn⟩ := hball (fun j ↦ x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k)
    (K • lp.mulL ℝ ℝ q a d)
    (fun j ↦ isVanishingOn_fourier_smul_sum N j (fun _ hk ↦ (Finset.mem_Icc.1 hk).2) hb (hx j)
      fun k _ ↦ hy k) fun j ↦ by
      refine (two_rpow_mul_norm_smul_sum_le α β N j Finset.Subset.rfl x y).trans ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, hd_eq]
      have ha0 : 0 ≤ a j := le_trans (by positivity) (ha j)
      gcongr with k
      exacts [ha j, hc k]
  refine ⟨z, hz, hzn.trans ?_⟩
  calc C₀ * ‖K • lp.mulL ℝ ℝ q a d‖ = C₀ * (K * ‖lp.mulL ℝ ℝ q a d‖) := by
        rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ C₀ * (K * (‖a‖ * (2 * (N + 1 : ℕ) * ‖c‖))) := by
        gcongr
        exact (lp.norm_mulL_apply_apply_le ℝ ℝ q a d).trans
          (mul_le_mul_of_nonneg_left hd (norm_nonneg a))
    _ = C₀ * K * (2 * (N + 1 : ℕ)) * ‖a‖ * ‖c‖ := by ring

variable {α β A B : ℝ} {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]
  {x : ℕ → Lp ℂ p₁ (volume : Measure E)} {y : ℕ → Lp F p₂ (volume : Measure E)}

omit [CompleteSpace F] in
/-- Geometric decay bound on any partial-window resonant piece when `2^{αj} ‖xⱼ‖ ≤ A` and
`2^{βj} ‖yⱼ‖ ≤ B`. -/
private theorem norm_smul_sum_le_pow (hx : ∀ j : ℕ, 2 ^ (α * j) * ‖x j‖ ≤ A)
    (hy : ∀ j : ℕ, 2 ^ (β * j) * ‖y j‖ ≤ B) (N j : ℕ) {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc (j - N) (j + N)) :
    ‖(x j • ∑ k ∈ t, y k : Lp F r (volume : Measure E))‖ ≤
      2 ^ (|β| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ)) * A * B * ((2 : ℝ) ^ (-(α + β))) ^ j := by
  have hρj : ((2 : ℝ) ^ (-(α + β))) ^ j * 2 ^ ((α + β) * j) = 1 := by
    simpa using Real.rpow_neg_pow_mul_rpow_mul_natCast_add two_pos (α + β) j 0
  have hA : 0 ≤ A := le_trans (by positivity) (hx 0)
  have hB : 0 ≤ B := le_trans (by positivity) (hy 0)
  have hysum : ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * ‖y k‖ ≤
      2 * (N + 1 : ℕ) * B :=
    (Finset.sum_le_card_nsmul _ _ B fun k _ ↦ hy k).trans <| by
      rw [nsmul_eq_mul]; gcongr; rw [Nat.card_Ico]; norm_cast; omega
  have hmain := two_rpow_mul_norm_smul_sum_le (r := r) α β N j ht x y
  calc ‖(x j • ∑ k ∈ t, y k : Lp F r (volume : Measure E))‖
      = ((2 : ℝ) ^ (-(α + β))) ^ j * (2 ^ ((α + β) * j) *
          ‖(x j • ∑ k ∈ t, y k : Lp F r (volume : Measure E))‖) := by
        rw [← mul_assoc, hρj, one_mul]
    _ ≤ ((2 : ℝ) ^ (-(α + β))) ^ j *
          (2 ^ (|β| * (N + 1 : ℕ)) * (A * (2 * (N + 1 : ℕ) * B))) :=
        mul_le_mul_of_nonneg_left (hmain.trans (by gcongr; exact hx j)) (by positivity)
    _ = _ := by ring

omit [CompleteSpace F] in
/-- Quantitative `Lʳ` tail bound between the doubly-truncated resonant sum and the partial sum of
the resonant series: only indices `M - N ≤ j < M` differ, contributing
`O(2 ^ (-(α + β) (M - N)))`. -/
private theorem norm_sum_smul_sum_sub_le [Fact (1 ≤ r)] (hx : ∀ j : ℕ, 2 ^ (α * j) * ‖x j‖ ≤ A)
    (hy : ∀ j : ℕ, 2 ^ (β * j) * ‖y j‖ ≤ B) (N M : ℕ) (hαβ : 0 < α + β) :
    ‖(∑ j ∈ Finset.range M, (x j •
          ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), y k :
            Lp F r (volume : Measure E))) -
        ∑ j ∈ Finset.range M, (x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k :
          Lp F r (volume : Measure E))‖ ≤
      (N : ℝ) * (2 * (2 ^ (|β| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ)) * A * B)) *
        ((2 : ℝ) ^ (-(α + β))) ^ (M - N) := by
  set tM : ℕ → Finset ℕ := fun j ↦ (Finset.range M).filter fun k ↦ k ≤ j + N ∧ j ≤ k + N
  set ρ : ℝ := 2 ^ (-(α + β))
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hαβ)
  have hA : 0 ≤ A := le_trans (by positivity) (hx 0)
  have hB : 0 ≤ B := le_trans (by positivity) (hy 0)
  set K : ℝ := 2 ^ (|β| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ)) * A * B
  have : 0 ≤ K := by positivity
  have heq : (∑ j ∈ Finset.range M, (x j • ∑ k ∈ tM j, y k : Lp F r (volume : Measure E))) -
        ∑ j ∈ Finset.range M, (x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k :
          Lp F r (volume : Measure E)) =
      ∑ j ∈ Finset.Ico (M - N) M, ((x j • ∑ k ∈ tM j, y k : Lp F r (volume : Measure E)) -
        (x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k : Lp F r (volume : Measure E))) := by
    rw [← Finset.sum_sub_distrib, Finset.range_eq_Ico]
    refine (Finset.sum_subset (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl)
      fun j hj hnot ↦ ?_).symm
    have hjM : j + N < M := by rw [Finset.mem_Ico] at hj hnot; omega
    have ht : tM j = Finset.Icc (j - N) (j + N) := by
      ext k; simp only [tM, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [ht, sub_self]
  rw [heq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * K * ρ ^ (M - N))
    fun j hj ↦ ?_).trans ?_)
  · have hρj : ρ ^ j ≤ ρ ^ (M - N) := pow_le_pow_of_le_one (by positivity) hρ1.le
      (Finset.mem_Ico.1 hj).1
    have h₁ := norm_smul_sum_le_pow (r := r) hx hy N j (t := tM j)
      (fun k hk ↦ by simp only [tM, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
    have h₂ := norm_smul_sum_le_pow (r := r) hx hy N j Finset.Subset.rfl
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by
      rw [← two_mul, ← mul_assoc (2 : ℝ)]; gcongr))
  · have : 0 ≤ 2 * K * ρ ^ (M - N) := by positivity
    rw [nsmul_eq_mul, mul_assoc (N : ℝ)]; gcongr; rw [Nat.card_Ico]; omega

/-- **Convergence of truncated resonant sums.** Let `0 < α + β`, and let `2^{αj} ‖xⱼ‖` and
`2^{βj} ‖yⱼ‖` be bounded. If `∑ⱼ xⱼ · ∑_{|k - j| ≤ N} yₖ` has the sum `w` in the tempered
distributions, then the truncated sums `∑_{j < M} xⱼ · ∑_{k < M, |k - j| ≤ N} yₖ` appearing in
Bony's decomposition also converge to `w`: the inner truncation `k < M` affects at most the top `N`
indices `M - N ≤ j < M`, whose `Lʳ` norms decay as `O(2^{-(α + β) M})`. -/
theorem tendsto_sum_smul_sum_of_hasSum [Fact (1 ≤ r)] (N : ℕ) (hαβ : 0 < α + β)
    (hx : ∀ j : ℕ, 2 ^ (α * j) * ‖x j‖ ≤ A) (hy : ∀ j : ℕ, 2 ^ (β * j) * ‖y j‖ ≤ B)
    {w : 𝓢'(E, F)}
    (hw : HasSum (fun j ↦ ((x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) w) :
    Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (x j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), y k :
          Lp F r (volume : Measure E)) : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 w) := by
  have hρ1 : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hαβ)
  set C : ℝ := (N : ℝ) * (2 * (2 ^ (|β| * (N + 1 : ℕ)) * (2 * (N + 1 : ℕ)) * A * B))
  have hzero : Tendsto (fun M ↦ C * ((2 : ℝ) ^ (-(α + β))) ^ (M - N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1).comp
        (tendsto_sub_atTop_nat N)).const_mul C
  have hdiff : Tendsto (fun M ↦ (∑ j ∈ Finset.range M, (x j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), y k :
          Lp F r (volume : Measure E))) - ∑ j ∈ Finset.range M,
            (x j • ∑ k ∈ Finset.Icc (j - N) (j + N), y k : Lp F r (volume : Measure E)))
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun M ↦ by rw [sub_zero]; exact norm_sum_smul_sum_sub_le hx hy N M hαβ) hzero
  have hdiff' := ((Lp.toTemperedDistributionCLM F volume r).continuous.tendsto 0).comp hdiff
  rw [map_zero] at hdiff'
  rw [← add_zero w]
  exact (hw.tendsto_sum_nat.add hdiff').congr fun M ↦ by simp

end Sequence

section Resonant

section Term

variable {φ : ContDiffBump (0 : E)} {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]

variable (r) in
/-- Bilinear map packaging the `j`-th resonant piece `Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v`. -/
private def resonantTermₗ (N j : ℕ) :
    BesovSpace ℂ φ α p₁ q₁ →ₗ[ℂ] BesovSpace F φ β p₂ q₂ →ₗ[ℂ] Lp F r (volume : Measure E) :=
  ((Lp.lpSMulₗ ℂ).comp (blockₗ ℂ φ α p₁ q₁ j)).compl₂
    (∑ k ∈ Finset.Icc (j - N) (j + N), blockₗ F φ β p₂ q₂ k)

variable (r) in
/-- The `j`-th piece `Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v` of Bony's resonant remainder with gap `N`, as an
`Lʳ` function (`1/r = 1/p₁ + 1/p₂`). -/
def resonantTerm (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    Lp F r (volume : Measure E) :=
  resonantTermₗ r N j u v

/-- Unfolding `TauCeti.BesovSpace.resonantTerm`. -/
theorem resonantTerm_eq_smul_sum (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
    (j : ℕ) :
    resonantTerm r N u v j = u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k := by
  simp only [resonantTerm, resonantTermₗ, LinearMap.compl₂_apply, LinearMap.comp_apply,
    blockₗ_apply, Lp.lpSMulₗ_apply_apply, LinearMap.coe_sum, Finset.sum_apply]

@[simp] theorem resonantTerm_zero_left (N : ℕ) (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N (0 : BesovSpace ℂ φ α p₁ q₁) v j = 0 := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_zero_right (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁) (j : ℕ) :
    resonantTerm r N u (0 : BesovSpace F φ β p₂ q₂) j = 0 := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_add_left (N : ℕ) (u₁ u₂ : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N (u₁ + u₂) v j = resonantTerm r N u₁ v j + resonantTerm r N u₂ v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_smul_left (N : ℕ) (c : ℂ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N (c • u) v j = c • resonantTerm r N u v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_neg_left (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N (-u) v j = -resonantTerm r N u v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_sub_left (N : ℕ) (u₁ u₂ : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N (u₁ - u₂) v j = resonantTerm r N u₁ v j - resonantTerm r N u₂ v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_add_right (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v₁ v₂ : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N u (v₁ + v₂) j = resonantTerm r N u v₁ j + resonantTerm r N u v₂ j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_smul_right (N : ℕ) (c : ℂ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N u (c • v) j = c • resonantTerm r N u v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_neg_right (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N u (-v) j = -resonantTerm r N u v j := by
  simp [resonantTerm]

@[simp] theorem resonantTerm_sub_right (N : ℕ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v₁ v₂ : BesovSpace F φ β p₂ q₂) (j : ℕ) :
    resonantTerm r N u (v₁ - v₂) j = resonantTerm r N u v₁ j - resonantTerm r N u v₂ j := by
  simp [resonantTerm]

/-- **Spectral localisation of a resonant piece.** The Fourier transform of `resonantTerm r N u v j`
vanishes outside the closed ball of radius `2 ^ j (1 + 2 ^ N) φ.rOut`. -/
theorem isVanishingOn_fourier_resonantTerm [Fact (1 ≤ r)] (N j : ℕ)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    IsVanishingOn (𝓕 ((resonantTerm r N u v j : Lp F r (volume : Measure E)) :
        𝓢'(E, F)) : 𝓢'(E, F))
      (closedBall 0 (2 ^ j * ((1 + 2 ^ N) * φ.rOut)))ᶜ := by
  rw [resonantTerm_eq_smul_sum]
  exact isVanishingOn_fourier_block_smul_sum_block N j (fun _ hk ↦ (Finset.mem_Icc.1 hk).2) u v

end Term

variable {φ : ContDiffBump (0 : E)} {α β : ℝ} {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]

/-- Uniform existence and Besov bound for Bony's resonant remainder when `0 < α + β`. -/
private theorem exists_resonant (N : ℕ) (α β : ℝ) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((resonantTerm r N u v j : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          y.toDistr ∧
        ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ :=
    exists_hasSum_smul_sum_Icc_and_norm_le (F := F) φ N hαβ φ.rOut_pos.le
  refine ⟨C, hC, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  simpa only [resonantTerm_eq_smul_sum, norm_weightedBlockNorms] using
    h u.block v.block u.weightedBlockNorms v.weightedBlockNorms
      (fun j ↦ u.coe_block j ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u.toDistr)
      (fun j ↦ v.coe_block j ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j v.toDistr)
      (fun j ↦ (u.weightedBlockNorms_apply j).ge) (fun j ↦ (v.weightedBlockNorms_apply j).ge)

variable (r q) in
/-- **Bony's resonant remainder** (Bahouri–Chemin–Danchin, Theorem 2.85). For any gap `N : ℕ`,
`0 < α + β`, `1/r = 1/p₁ + 1/p₂`, and `1/q = 1/q₁ + 1/q₂`, the series
`R_N(u, v) = ∑ⱼ Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v` defines a continuous bilinear map
`B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α + β}_{r,q}`, with operator norm bounded independently of
`p₁, p₂, r, q₁, q₂, q`. -/
def resonantCLM (N : ℕ) (hαβ : 0 < α + β) :
    BesovSpace ℂ φ α p₁ q₁ →L[ℂ] BesovSpace F φ β p₂ q₂ →L[ℂ] BesovSpace F φ (α + β) r q :=
  mkContinuousOfHasSum₂ (resonantTermₗ r N)
    ((exists_resonant (F := F) (φ := φ) N α β hαβ).choose_spec.2)

/-- The tempered distribution of `resonantCLM r q N hαβ u v` is the sum of the resonant series
`∑ⱼ Δⱼ u · ∑_{|k - j| ≤ N} Δₖ v`. -/
theorem hasSum_resonantCLM (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    HasSum (fun j ↦ ((resonantTerm r N u v j : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      (resonantCLM r q N hαβ u v).toDistr := by
  rw [resonantCLM]
  exact hasSum_mkContinuousOfHasSum₂ (X := BesovSpace ℂ φ α p₁ q₁)
    (Y := BesovSpace F φ β p₂ q₂) (r := r) (q := q) (γ := α + β) (resonantTermₗ r N)
    ((exists_resonant (F := F) (φ := φ) N α β hαβ).choose_spec.2) u v

/-- **Uniform operator norm bound for `resonantCLM`.** The operator norm is bounded by a constant
depending only on `E`, `F`, `φ`, `N`, `α` and `β`, independently of `p₁, p₂, r, q₁, q₂, q`. -/
theorem exists_norm_resonantCLM_le (N : ℕ) (α β : ℝ) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖resonantCLM (F := F) (φ := φ) (α := α) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q N hαβ‖ ≤ C :=
  ⟨_, (exists_resonant (F := F) (φ := φ) N α β hαβ).choose_spec.1,
    fun {_ _ r _ _ _} _ _ _ _ _ _ _ _ ↦ by
      rw [resonantCLM]
      exact norm_mkContinuousOfHasSum₂_le _ _
        (exists_resonant (F := F) (φ := φ) N α β hαβ).choose_spec.1⟩

/-- **Convergence of the truncated resonant sums.** For `0 < α + β`, the truncated resonant sums
`∑_{j < M} Δⱼ u · ∑_{k < M, |k - j| ≤ N} Δₖ v` appearing in Bony's decomposition of `S_M u · S_M v`
converge in `𝓢'(E, F)` to `(resonantCLM r q N hαβ u v).toDistr` as `M → ∞`: the inner truncation
`k < M` affects at most the top `N` indices `M - N ≤ j < M`, whose `Lʳ` norms decay as
`O(2^{-(α + β) M})`. -/
theorem tendsto_sum_block_smul_sum_resonantCLM (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (u.block j •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), v.block k :
          Lp F r (volume : Measure E)) : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 (resonantCLM r q N hαβ u v).toDistr) := by
  exact tendsto_sum_smul_sum_of_hasSum N hαβ u.rpow_mul_norm_block_le v.rpow_mul_norm_block_le <| by
    simpa only [resonantTerm_eq_smul_sum] using hasSum_resonantCLM (r := r) (q := q) N hαβ u v

/-- **Scalar symmetry of the resonant remainder.** When `F = ℂ` and `0 < α + β`, swapping the two
factors leaves `(resonantCLM r q N hαβ u v).toDistr` unchanged. -/
theorem toDistr_resonantCLM_comm (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace ℂ φ β p₂ q₂) :
    (resonantCLM r q N hαβ u v).toDistr =
      (resonantCLM r q N (add_comm α β ▸ hαβ) v u).toDistr := by
  refine tendsto_nhds_unique (tendsto_sum_block_smul_sum_resonantCLM (r := r) (q := q) N hαβ u v) ?_
  refine (tendsto_sum_block_smul_sum_resonantCLM (r := r) (q := q) N
      (add_comm α β ▸ hαβ) v u).congr
    fun M ↦ congrArg _ ?_
  simp_rw [Lp.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  -- After `Finset.sum_comm`, the two filter conditions `k ≤ j + N ∧ j ≤ k + N` and
  -- `j ≤ k + N ∧ k ≤ j + N` coincide.
  split_ifs with h₁ h₂ h₃
  · exact Lp.lpSMul_comm (v.block k) (u.block j)
  · exact absurd ⟨h₁.2, h₁.1⟩ h₂
  · exact absurd ⟨h₃.2, h₃.1⟩ h₁
  · rfl

end Resonant

section Checks

section SingleBlock

variable {φ : ContDiffBump (0 : E)} {α β : ℝ} {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

/-- **Same-frequency resonant term carries the product.** When `u` and `v` are both carried by the
single dyadic block `j₀`, `R_N(u, v)` equals `Δ_{j₀} u · Δ_{j₀} v`. -/
theorem toDistr_resonantCLM_of_block_eq_zero [q₁.HolderTriple q₂ q] (N : ℕ) (hαβ : 0 < α + β)
    {j₀ : ℕ} {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂}
    (hu : ∀ k ≠ j₀, u.block k = 0) (hv : ∀ k ≠ j₀, v.block k = 0) :
    (resonantCLM r q N hαβ u v).toDistr =
      ((u.block j₀ • v.block j₀ : Lp F r (volume : Measure E)) : 𝓢'(E, F)) :=
  (hasSum_resonantCLM (r := r) (q := q) N hαβ u v).unique
    (by simpa only [resonantTerm_eq_smul_sum] using
      hasSum_block_smul_sum_block_of_block_eq_zero N hu hv)

end SingleBlock

section One

variable {φ : ContDiffBump (0 : E)} {α β : ℝ} {p₁ p₂ q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

/-- **Resonant remainder with `1` on the left.** Only the `j = 0` term survives, giving
`R_N(1, v) = ∑_{k ≤ N} Δₖ v = S_{N + 1} v` (at `N = 1`, `Δ₀ v + Δ₁ v`). -/
@[simp]
theorem toDistr_resonantCLM_one_left [q₁.HolderTriple q₂ q] (N : ℕ) (hαβ : 0 < α + β)
    (v : BesovSpace F φ β p₂ q₂) :
    (resonantCLM p₂ q N hαβ (1 : BesovSpace ℂ φ α ∞ q₁) v).toDistr =
      (v.lowPass (N + 1) : 𝓢'(E, F)) :=
  (hasSum_resonantCLM (r := p₂) (q := q) N hαβ (1 : BesovSpace ℂ φ α ∞ q₁) v).unique
    (by simpa [resonantTerm_eq_smul_sum, coe_lowPass, littlewoodPaleyLowPass_apply] using
      hasSum_block_smul_sum_block_of_toDistr_eq_volume toDistr_one N v)

/-- **Resonant remainder with `1` on the right (`F = ℂ`).** -/
@[simp]
theorem toDistr_resonantCLM_one_right [q₁.HolderTriple q₂ q] (N : ℕ) (hαβ : 0 < α + β)
    (u : BesovSpace ℂ φ α p₁ q₁) :
    (resonantCLM p₁ q N hαβ u (1 : BesovSpace ℂ φ β ∞ q₂)).toDistr =
      (u.lowPass (N + 1) : 𝓢'(E, ℂ)) := by
  rw [toDistr_resonantCLM_comm N hαβ u 1, toDistr_resonantCLM_one_left]

end One

end Checks

end TauCeti.BesovSpace

end
