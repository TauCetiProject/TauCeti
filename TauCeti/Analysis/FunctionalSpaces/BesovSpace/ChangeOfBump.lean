/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Independence of inhomogeneous Besov spaces from the bump function

The definition of the inhomogeneous Besov space `B^s_{p,q}` (`TauCeti.BesovSpace`) is relative to
a chosen smooth bump function `φ : E → ℝ`, but the space itself is not: the Besov spaces built from
two bump functions `φ` and `φ'` contain the same tempered distributions, with equivalent norms.

Indeed, the Littlewood–Paley blocks `Δ'ⱼ` of a second bump function `φ'` interact only with the
blocks `Δₖ` of nearby index, `Δ'ⱼ u = ∑_{j - L ≤ k < j + L} Δ'ⱼ Δₖ u`
(`TemperedDistribution.exists_littlewoodPaleyBlock_eq_sum_Ico`), and the blocks are uniformly
bounded on `Lᵖ`, so `2^{js} ‖Δ'ⱼ u‖_p` is at most a constant times a window sum of the
`2^{ks} ‖Δₖ u‖_p`, whose `ℓ^q` norm is at most `2 L` times theirs.

## Main declarations

* `TemperedDistribution.MemBesov.of_bump`: a tempered distribution in `B^s_{p,q}` for `φ` lies in
  `B^s_{p,q}` for any other bump function `φ'`.
* `TauCeti.BesovSpace.bumpEquiv`: the identity on tempered distributions is an isomorphism of
  normed spaces between the Besov spaces built from two bump functions `φ` and `φ'`.

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

/-- **The blocks of another bump function.** If the blocks `Δₖ u` built from `φ` are `Lᵖ`
functions `fₖ`, then the blocks `Δ'ⱼ u` built from `φ'` are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{j - L ≤ k < j + L} 2^{ks} ‖fₖ‖_p`. The constants `K` and `L` depend only on
`φ`, `φ'` and `s`. -/
private theorem exists_littlewoodPaleyBlock_eq_and_le (φ φ' : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℕ → Lp F p (volume : Measure E)), (∀ k, littlewoodPaleyBlock F φ k u = f k) →
      ∃ f' : ℕ → Lp F p (volume : Measure E), (∀ j, littlewoodPaleyBlock F φ' j u = f' j) ∧
        ∀ j : ℕ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ k ∈ Finset.Ico (j - L) (j + L), 2 ^ (s * k) * ‖f k‖ := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ'
  obtain ⟨C, hC⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ'
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC (p := p) j (f k)
  refine ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), g j k, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hL j u]
    simp_rw [hf, hg]
    exact (map_sum (Lp.toTemperedDistributionCLM F volume p) _ _).symm
  · exact TauCeti.two_rpow_mul_norm_sum_Ico_le s (hgC j) j L

/-- **Independence of the bump function.** A tempered distribution in the Besov space `B^s_{p,q}`
built from the Littlewood–Paley partition of `φ` lies in the Besov space `B^s_{p,q}` built from any
other bump function `φ'`. -/
theorem MemBesov.of_bump {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (φ' : ContDiffBump (0 : E)) :
    u.MemBesov φ' s p q := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  obtain ⟨K, L, _, hKL⟩ := exists_littlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  obtain ⟨f', hf', hle⟩ := hKL f hf
  refine memBesov_iff.2 ⟨f', hf', ((hmem.sum_Ico_sub_add L).const_mul K).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle j

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The Besov norms built from two bump functions are comparable: there is `C`, depending only on
`φ`, `φ'` and `s`, with `‖u‖_{B'} ≤ C ‖u‖_B`. -/
private theorem exists_norm_toBesovSpace_of_bump_le (φ' : ContDiffBump (0 : E)) :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p q,
      ‖(u.memBesov_toDistr.of_bump φ').toBesovSpace‖ ≤ C * ‖u‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_littlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  refine ⟨K * (2 * L), fun u ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := hKL u.block fun k ↦ (coe_block u k).symm
  -- The weighted block norms of `u`, and their window sums, as elements of `ℓ^q`.
  set b := u.weightedBlockNorms
  obtain ⟨w, hw, hwn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le b L
  obtain ⟨v, hv, hvn⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq f' (K • w) hf'
    fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw]
      simpa only [b, weightedBlockNorms_apply] using hle j
  rw [← ext (hv.trans (MemBesov.toDistr_toBesovSpace _).symm)]
  calc ‖v‖ ≤ ‖K • w‖ := hvn
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * L * ‖b‖) := by gcongr
    _ = K * (2 * L) * ‖u‖ := by rw [norm_weightedBlockNorms, mul_assoc K]

variable (F) in
/-- **Independence of the bump function.** The Besov spaces `B^s_{p,q}` built from the
Littlewood–Paley partitions of two bump functions `φ` and `φ'` consist of the same tempered
distributions, with equivalent norms: the identity on tempered distributions is an isomorphism of
normed spaces between them (Triebel, *Theory of Function Spaces*, Section 2.3.2). -/
def bumpEquiv (φ φ' : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ' s p q :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun u := (u.memBesov_toDistr.of_bump φ').toBesovSpace
      invFun v := (v.memBesov_toDistr.of_bump φ).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp)
      left_inv _ := ext (by simp)
      right_inv _ := ext (by simp) }
    _ _ (exists_norm_toBesovSpace_of_bump_le φ').choose_spec
    (exists_norm_toBesovSpace_of_bump_le φ).choose_spec

@[simp]
theorem toDistr_bumpEquiv (φ' : ContDiffBump (0 : E)) (u : BesovSpace F φ s p q) :
    (bumpEquiv F φ φ' s p q u).toDistr = u.toDistr :=
  MemBesov.toDistr_toBesovSpace _

@[simp]
theorem bumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (bumpEquiv F φ φ' s p q).symm = bumpEquiv F φ' φ s p q :=
  ContinuousLinearEquiv.ext <| funext fun u ↦
    ext <| (MemBesov.toDistr_toBesovSpace _).trans (toDistr_bumpEquiv φ u).symm

end TauCeti.BesovSpace
