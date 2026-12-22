/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Riesz derivatives shift the order of homogeneous Besov spaces

The Riesz derivative `|D|^t` of real order `t` is the Fourier multiplier by `(2π‖ξ‖)^t`. It acts on
the homogeneous Littlewood–Paley blocks of a tempered distribution through the operators
`|D|^t Pⱼ` (`TemperedDistribution.rieszDerivBlock`), whose norm on `Lᵖ` is `O(2^{jt})`. So if the
blocks of `v` are the Riesz derivatives `Pⱼ v = |D|^t Pⱼ u` of the blocks of `u ∈ \dot B^s_{p,q}`,
then `v ∈ \dot B^{s-t}_{p,q}`, with

`‖v‖_{\dot B^{s-t}_{p,q}} ≤ C ‖u‖_{\dot B^s_{p,q}}`,

and `C` depends only on `φ`, `s` and `t`
(`TauCeti.HomogeneousBesovSpace.exists_toDistr_eq_and_norm_le_of_rieszDerivBlock`). The relation
is symmetric: then also `Pⱼ u = |D|^{-t} Pⱼ v`
(`TemperedDistribution.rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock`), so the two
seminorms are comparable.

The bound holds at the level of the blocks, before a `v` is known to exist: the weighted pieces
`2^{j(s-t)} |D|^t Pⱼ u` are `Lᵖ` functions that form an `ℓ^q` sequence of norm at most
`C ‖u‖_{\dot B^s_{p,q}}`
(`TauCeti.HomogeneousBesovSpace.exists_lp_eq_rieszDerivBlock_and_norm_le`). This is the form used to
sum the series `∑ⱼ |D|^t Pⱼ u`, and so to construct the Riesz derivative.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (homogeneous Besov spaces and the action of Fourier multipliers on them).
-/

public section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Riesz derivatives of `Lᵖ` blocks.** If the homogeneous blocks `Pₖ u` are `Lᵖ` functions `fₖ`,
then the pieces `|D|^t Pⱼ u` are `Lᵖ` functions `f'ⱼ`, with
`2^{j(s-t)} ‖f'ⱼ‖_p ≤ K ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. The constants `K` and `L` depend
only on `φ`, `s` and `t`. -/
theorem TemperedDistribution.exists_rieszDerivBlock_eq_and_two_rpow_mul_norm_le
    (φ : ContDiffBump (0 : E)) (s t : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℤ → Lp F p (volume : Measure E)), (∀ k, homogeneousLittlewoodPaleyBlock F φ k u = f k) →
      ∃ f' : ℤ → Lp F p (volume : Measure E), (∀ j, rieszDerivBlock F φ t j u = f' j) ∧
        ∀ j : ℤ, 2 ^ ((s - t) * j) * ‖f' j‖ ≤
          K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  obtain ⟨L, hL⟩ := exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero (F := F) φ
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ t
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC (p := p) j (f k)
  refine ⟨fun j ↦ ∑ i ∈ Finset.Ico (-(L : ℤ)) L, g j (j + i), fun j ↦ ?_, fun j ↦ ?_⟩
  · have hI : Finset.Ico (j - L) (j + L) = Finset.Ico (-(L : ℤ) + j) (L + j) := by
      congr 1 <;> ring
    rw [(hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ t j u).unique
      (hasSum_sum_of_ne_finset_zero (s := Finset.Ico (j - L) (j + L)) fun k hk ↦
        hL t j k (fun hk' ↦ hk (Finset.Ioo_subset_Ico_self hk')) u), hI, ← Finset.sum_Ico_add]
    simp_rw [hf, hg]
    exact (map_sum (Lp.toTemperedDistributionCLM F volume p) _ _).symm
  · -- Move the factor `2^{-jt}` onto the pieces, which are then bounded uniformly.
    set c : ℂ := (((2 : ℝ) ^ (-(t * j)) : ℝ) : ℂ)
    have hc : ‖c‖ = 2 ^ (-(t * j)) := Complex.norm_of_nonneg (by positivity)
    have hbound (k : ℤ) : ‖c • g j k‖ ≤ C * ‖f k‖ := by
      rw [norm_smul, hc]
      calc _ ≤ 2 ^ (-(t * j)) * (C * 2 ^ (t * j) * ‖f k‖) := by gcongr; exact hgC j k
        _ = 2 ^ (-(t * j)) * 2 ^ (t * j) * (C * ‖f k‖) := by ring
        _ = C * ‖f k‖ := by
          rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine le_of_eq_of_le ?_ (TauCeti.two_rpow_mul_norm_sum_Ico_add_le s hbound j L)
    rw [← Finset.smul_sum, norm_smul, hc, ← mul_assoc, ← Real.rpow_add two_pos,
      show (s - t) * (j : ℝ) = s * j + -(t * j) by ring]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)}

variable (F φ) in
/-- **The weighted Riesz derivatives of the blocks of `u ∈ \dot B^s_{p,q}`** form an `ℓ^q` sequence
`2^{j(s-t)} |D|^t Pⱼ u` of `Lᵖ` functions, of norm at most `C ‖u‖`. The constant depends only on
`φ`, `s` and `t`. -/
theorem exists_lp_eq_rieszDerivBlock_and_norm_le (s t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : HomogeneousBesovSpace F φ s p q),
      ∃ f : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
        (∀ j : ℤ, (f j : 𝓢'(E, F)) =
          (((2 : ℝ) ^ ((s - t) * j) : ℝ) : ℂ) • rieszDerivBlock F φ t j u.toDistr) ∧
          ‖f‖ ≤ C * ‖u‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_rieszDerivBlock_eq_and_two_rpow_mul_norm_le (F := F) φ s t
  refine ⟨K * (2 * L), by positivity, fun {p q} _ _ u ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := hKL u.block fun k ↦ (coe_block u k).symm
  -- The weighted block norms of `u`, and their window sums, as elements of `ℓ^q(ℤ)`.
  set b := lp.toNorm u.weightedBlocks
  obtain ⟨w, hw, hwn⟩ := lp.exists_eq_sum_Ico_add_and_norm_le b L
  have hbound (j : ℤ) : ‖(((2 : ℝ) ^ ((s - t) * j) : ℝ) : ℂ) • f' j‖ ≤ (K • w) j := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hw]
    simpa only [b, lp.coe_toNorm, norm_weightedBlocks_apply] using hle j
  refine ⟨⟨fun j ↦ (((2 : ℝ) ^ ((s - t) * j) : ℝ) : ℂ) • f' j, (lp.memℓp (K • w)).mono hbound⟩,
    fun j ↦ ?_, ?_⟩
  · -- The `j`-th term of the sequence is `2^{j(s-t)} f'ⱼ` by definition.
    rw [hf', ← Lp.toTemperedDistribution_smul]
    rfl
  · calc _ ≤ ‖K • w‖ := lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦
        (hbound j).trans (Real.le_norm_self _)
      _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
      _ ≤ K * (2 * L * ‖b‖) := by gcongr
      _ = K * (2 * L) * ‖u‖ := by rw [lp.norm_toNorm, norm_weightedBlocks, mul_assoc K]

variable (F φ) in
/-- **Riesz derivatives shift the order of homogeneous Besov spaces.** Let `u ∈ \dot B^s_{p,q}`, and
let `v` be a tempered distribution whose blocks are the Riesz derivatives `Pⱼ v = |D|^t Pⱼ u` of
those of `u`. Then `v ∈ \dot B^{s-t}_{p,q}`, with seminorm at most `C ‖u‖`, where `C` depends only
on `φ`, `s` and `t`. -/
theorem exists_toDistr_eq_and_norm_le_of_rieszDerivBlock {s t s' : ℝ} (hs' : s' = s - t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : HomogeneousBesovSpace F φ s p q) (v : 𝓢'(E, F)),
      (∀ j, homogeneousLittlewoodPaleyBlock F φ j v = rieszDerivBlock F φ t j u.toDistr) →
        ∃ w : HomogeneousBesovSpace F φ s' p q, w.toDistr = v ∧ ‖w‖ ≤ C * ‖u‖ := by
  subst hs'
  obtain ⟨C, hC, h⟩ := exists_lp_eq_rieszDerivBlock_and_norm_le F φ s t
  refine ⟨C, hC, fun u v hv ↦ ?_⟩
  obtain ⟨f, hf, hfn⟩ := h u
  refine ⟨⟨v, f, fun j ↦ by rw [hf, hv]⟩, rfl, ?_⟩
  rwa [← norm_weightedBlocks]

end TauCeti.HomogeneousBesovSpace
