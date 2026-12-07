/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Little
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.SchwartzSpace.Separable
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Separability of the Besov spaces

The Schwartz functions are dense in the little Besov space `b^s_{p,∞}`, for every `1 ≤ p ≤ ∞`, and
in `B^s_{p,q}` for `p, q < ∞`. With values in a separable Banach space `F` the Schwartz space is
separable (`SchwartzMap.instSeparableSpace`), so these spaces are separable:
`b^s_{p,∞}(E, F)` (`TauCeti.BesovSpace.instSeparableSpaceLittleBesov`), in particular the little
Hölder–Zygmund space `c^s = b^s_{∞,∞}`, and `B^s_{p,q}(E, F)` for `p, q < ∞`
(`TauCeti.BesovSpace.separableSpace`).

The space `B^s_{p,∞}(E, F)` itself is not separable for a nontrivial `E` and a nontrivial `F`, for
any `s` and `p`, in particular the Hölder–Zygmund space `𝒞^s = B^s_{∞,∞}`
(`TauCeti.BesovSpace.not_separableSpace`). This is why `c^s`, and not `𝒞^s`, serves as a separable
carrier, and it shows again that the Schwartz functions are not dense in `B^s_{p,∞}`.

## The argument

The bump function may be changed without changing the space up to isomorphism
(`TauCeti.BesovSpace.bumpEquiv`), so take one with `φ.rOut < 2 φ.rIn`. Then for each `j` the
shell `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn` is nonempty, and there the piece `ψ_{j+1}` of the
Littlewood–Paley partition equals one and all other pieces vanish
(`ContDiffBump.inhomogeneousLittlewoodPaley_eq_ite_of_le_norm_of_norm_le`). A Schwartz function
`Rⱼ`, the inverse Fourier transform of a bump function in this shell, normalized by
`‖Rⱼ‖_p = 2^{-s(j+1)}`, is therefore its own block of index `j + 1`, and all its other blocks
vanish. For a set `A ⊆ ℕ` the series `∑_{j ∈ A} Rⱼ` converges absolutely in `B^{s-1}_{p,∞}`, where
`‖Rⱼ‖_{B^{s-1}_{p,∞}} = 2^{-(j+1)}`, and its sum `V_A` has the blocks `Δ_{j+1} V_A = Rⱼ` for
`j ∈ A` and `0` otherwise. So `V_A` lies in `B^s_{p,∞}`, and for `A ≠ B` some block of `V_A - V_B`
is `± Rⱼ`, whence `‖V_A - V_B‖_{B^s_{p,∞}} ≥ 1`. The sets `A ⊆ ℕ` are uncountably many, and in a
separable space every family of disjoint open balls is countable.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.3.3 (density of the
  Schwartz functions for `p, q < ∞`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Metric TopologicalSpace
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

section Separable

variable [SecondCountableTopology F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The little Besov space `b^s_{p,∞}` is separable**, for every `1 ≤ p ≤ ∞` and separable `F`;
in particular so is the little Hölder–Zygmund space `c^s = b^s_{∞,∞}`. -/
instance instSeparableSpaceLittleBesov : SeparableSpace (littleBesov F φ s p) :=
  (SchwartzMap.denseRange_toLittleBesovCLM φ s p).separableSpace (map_continuous _)

/-- **The Besov space `B^s_{p,q}` is separable** for `p, q < ∞` and separable `F`. -/
theorem separableSpace [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    SeparableSpace (BesovSpace F φ s p q) :=
  (SchwartzMap.denseRange_toBesovSpaceCLM φ s hp hq).separableSpace (map_continuous _)

end Separable

section NotSeparable

variable {φ : ContDiffBump (0 : E)}

/-- **A Schwartz function that is a single block.** If `φ.rOut < 2 φ.rIn`, there is a nonzero
Schwartz function whose Fourier transform is supported in the shell
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, where `ψ_{j+1} = 1` and all other pieces vanish. -/
private theorem exists_schwartzMap_ne_zero_inhomogeneousLittlewoodPaley_eq_ite [Nontrivial E]
    [Nontrivial F] (hφ : φ.rOut < 2 * φ.rIn) (j : ℕ) :
    ∃ f : 𝓢(E, F), f ≠ 0 ∧ ∀ k ξ, 𝓕 f ξ ≠ 0 →
      φ.inhomogeneousLittlewoodPaley k ξ = if k = j + 1 then 1 else 0 := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  set a : ℝ := 2 ^ j * φ.rOut
  set b : ℝ := 2 ^ (j + 1) * φ.rIn
  have ha : 0 < a := mul_pos (by positivity) φ.rOut_pos
  have hab : a < b := by
    simp only [a, b, pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left hφ (by positivity)
  -- A bump function centred at the middle of the shell, of radius half its width.
  let β : ContDiffBump (((a + b) / 2) • e) := ⟨(b - a) / 4, (b - a) / 2, by linarith,
    by linarith⟩
  have hcs : HasCompactSupport fun ξ ↦ β ξ • v := β.hasCompactSupport.smul_right
  let h : 𝓢(E, F) := hcs.toSchwartzMap (β.contDiff.smul contDiff_const)
  have hh (ξ : E) : h ξ = β ξ • v := by simp [h]
  refine ⟨𝓕⁻ h, fun h0 ↦ hv ?_, fun k ξ hξ ↦ ?_⟩
  · have h0' : h = 0 := by simpa using congrArg 𝓕 h0
    have h1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simpa [hh, h1] using congrArg (· (((a + b) / 2) • e)) h0'
  · rw [fourier_fourierInv_eq, hh] at hξ
    have hξc : ‖ξ - ((a + b) / 2) • e‖ < (b - a) / 2 := by
      rw [← dist_eq_norm, ← mem_ball, ← β.support_eq]
      exact left_ne_zero_of_smul hξ
    have hc : ‖((a + b) / 2) • e‖ = (a + b) / 2 := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    refine φ.inhomogeneousLittlewoodPaley_eq_ite_of_le_norm_of_norm_le ?_ ?_ k
    · linarith [norm_sub_norm_le (((a + b) / 2) • e) ξ, norm_sub_rev ξ (((a + b) / 2) • e)]
    · linarith [norm_le_insert' ξ (((a + b) / 2) • e)]

/-- **Normalized single blocks.** If `φ.rOut < 2 φ.rIn`, there are Schwartz functions `Rⱼ` with
`2^{s(j+1)} ‖Rⱼ‖_p = 1` whose spectra lie where `ψ_{j+1} = 1` and all other pieces vanish. -/
private theorem exists_schwartzMap_rpow_mul_norm_toLp_eq_one [Nontrivial E] [Nontrivial F]
    (hφ : φ.rOut < 2 * φ.rIn) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ R : ℕ → 𝓢(E, F), (∀ j, (2 : ℝ) ^ (s * (j + 1 : ℕ)) * ‖(R j).toLp p‖ = 1) ∧
      ∀ j k ξ, 𝓕 (R j) ξ ≠ 0 →
        φ.inhomogeneousLittlewoodPaley k ξ = if k = j + 1 then 1 else 0 := by
  choose g hg0 hg using exists_schwartzMap_ne_zero_inhomogeneousLittlewoodPaley_eq_ite (F := F) hφ
  have hgn (j : ℕ) : 0 < ‖(g j).toLp p‖ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    refine norm_pos_iff.2 fun h ↦ hg0 j (SchwartzMap.injective_toLp hp0 volume ?_)
    simpa using h
  refine ⟨fun j ↦ (((2 : ℝ) ^ (s * (j + 1 : ℕ)))⁻¹ / ‖(g j).toLp p‖ : ℝ) • g j, fun j ↦ ?_,
    fun j k ξ hξ ↦ hg j k ξ fun h ↦ hξ (by simp [h])⟩
  rw [SchwartzMap.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (hgn j).ne', mul_inv_cancel₀ (by positivity)]

/-- **Blocks of a sum of single blocks.** If each `uⱼ ∈ B^s_{p,∞}` is a single block,
`Δ_{j+1} uⱼ = gⱼ` and all its other blocks vanish, and the `uⱼ` with `j ∈ A` are summable, then
their sum has the blocks `Δ_{j+1} = gⱼ` for `j ∈ A` and `0` otherwise. -/
private theorem block_tsum_indicator {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → BesovSpace F φ s p ∞} {g : ℕ → Lp F p (volume : Measure E)}
    (hu : ∀ j k, (u j).block k = if k = j + 1 then g j else 0) {A : Set ℕ}
    (hsum : Summable (A.indicator u)) (k : ℕ) :
    (∑' j, A.indicator u j).block k = if k = 0 then 0 else A.indicator g (k - 1) := by
  have hmap := hsum.hasSum.map (blockₗ F φ s p ∞ k)
    ((continuous_block k).congr fun v ↦ (blockₗ_apply v k).symm)
  have hterm (j : ℕ) : blockₗ F φ s p ∞ k (A.indicator u j) =
      if j + 1 = k then A.indicator g j else 0 := by
    by_cases hj : j ∈ A
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, blockₗ_apply, hu]
      exact if_congr eq_comm rfl rfl
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, map_zero, ite_self]
  rw [← blockₗ_apply _ k, ← hmap.tsum_eq]
  simp only [Function.comp_def, hterm]
  rcases k with _ | m
  · simp
  · rw [tsum_eq_single m fun j hj ↦ by simp [hj]]
    simp

/-- **Sums of single blocks.** Let `Rⱼ` be Schwartz functions with `2^{s(j+1)} ‖Rⱼ‖_p = 1` whose
spectra lie where `ψ_{j+1} = 1` and all other pieces vanish. For every `A ⊆ ℕ` there is
`V ∈ B^s_{p,∞}` with the blocks `Δ_{j+1} V = Rⱼ` for `j ∈ A` and `0` otherwise: the sum of the `Rⱼ`,
`j ∈ A`, which converges absolutely in `B^{s-1}_{p,∞}`. -/
private theorem exists_block_eq_indicator {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℕ → 𝓢(E, F)}
    (hRw : ∀ j, (2 : ℝ) ^ (s * (j + 1 : ℕ)) * ‖(R j).toLp p‖ = 1)
    (hR : ∀ j k ξ, 𝓕 (R j) ξ ≠ 0 →
      φ.inhomogeneousLittlewoodPaley k ξ = if k = j + 1 then 1 else 0) (A : Set ℕ) :
    ∃ V : BesovSpace F φ s p ∞, ∀ k,
      V.block k = if k = 0 then 0 else A.indicator (fun j ↦ (R j).toLp p) (k - 1) := by
  -- In `B^{s-1}_{p,∞}`, the piece `Rⱼ` is its own block of index `j + 1`, of norm `2^{-(j+1)}`.
  let ι := SchwartzMap.toBesovSpaceCLM F φ (s - 1) p ∞
  have hιblock (j k : ℕ) : (ι (R j)).block k = if k = j + 1 then (R j).toLp p else 0 :=
    Lp.toTemperedDistribution_injective <| by
      beta_reduce
      rw [coe_block, SchwartzMap.toDistr_toBesovSpaceCLM,
        littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite φ (hR j)]
      split_ifs
      · exact (Lp.toTemperedDistribution_toLp_eq _).symm
      · simp
  have hιnorm (j : ℕ) : ‖ι (R j)‖ = (1 / 2) ^ (j + 1) := by
    obtain ⟨w, hw, hwn⟩ :=
      exists_toDistr_eq_and_norm_eq (φ := φ) (s := s - 1) (p := p) (q := ∞) (j + 1) (R j) (hR j)
    -- The weights at regularity `s - 1` and `s` differ by the factor `(1/2)^{j+1}`.
    have hexp : (2 : ℝ) ^ ((s - 1) * ((j + 1 : ℕ) : ℝ)) =
        2 ^ (s * (j + 1 : ℕ)) * (1 / 2) ^ (j + 1) := by
      rw [sub_mul, one_mul, Real.rpow_sub two_pos, Real.rpow_natCast, one_div_pow, mul_one_div]
    rw [show ι (R j) = w from ext (by rw [hw, SchwartzMap.toDistr_toBesovSpaceCLM]), hwn, hexp,
      mul_right_comm, hRw, one_mul]
  -- The sum `T = ∑_{j ∈ A} Rⱼ` converges absolutely in `B^{s-1}_{p,∞}`.
  have hsum : Summable (A.indicator fun j ↦ ι (R j)) :=
    Summable.of_norm_bounded (summable_geometric_two.comp_injective (add_left_injective 1))
      fun j ↦ (norm_indicator_le_norm_self _ j).trans (hιnorm j).le
  let T : BesovSpace F φ (s - 1) p ∞ := ∑' j, A.indicator (fun j ↦ ι (R j)) j
  -- Its blocks are `Δ_{j+1} T = Rⱼ` for `j ∈ A`, and `0` otherwise.
  have hTblock (k : ℕ) :
      T.block k = if k = 0 then 0 else A.indicator (fun j ↦ (R j).toLp p) (k - 1) :=
    block_tsum_indicator (u := fun j ↦ ι (R j)) hιblock hsum k
  -- The weighted blocks of `T` at regularity `s` are at most one, so `T` lies in `B^s_{p,∞}`.
  have hTw (k : ℕ) : 2 ^ (s * k) * ‖T.block k‖ ≤ 1 := by
    rw [hTblock]
    split_ifs with hk
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
      rw [Nat.add_sub_cancel]
      by_cases hm : m ∈ A
      · rw [Set.indicator_of_mem hm, hRw]
      · simp [Set.indicator_of_notMem hm]
  obtain ⟨V, hV, -⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le
    (s := s) (φ := φ) T.block (fun k ↦ (coe_block T k).symm) hTw
  exact ⟨V, fun k ↦ (block_eq_of_toDistr_eq hV k).trans (hTblock k)⟩

/-- **A uniformly separated family indexed by the subsets of `ℕ`.** If `φ.rOut < 2 φ.rIn`, there
are elements `V_A ∈ B^s_{p,∞}`, `A ⊆ ℕ`, at mutual distance at least one. -/
private theorem exists_pairwise_one_le_dist [Nontrivial E] [Nontrivial F]
    (hφ : φ.rOut < 2 * φ.rIn) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ V : Set ℕ → BesovSpace F φ s p ∞, Pairwise fun A B ↦ 1 ≤ dist (V A) (V B) := by
  obtain ⟨R, hRw, hR⟩ := exists_schwartzMap_rpow_mul_norm_toLp_eq_one (F := F) hφ s p
  choose V hV using exists_block_eq_indicator hRw hR
  -- Two different sets differ at some `m`, and there the block of index `m + 1` is `± Rₘ`.
  have hsep {A B : Set ℕ} {m : ℕ} (hA : m ∈ A) (hB : m ∉ B) : 1 ≤ dist (V A) (V B) := by
    have hblock : (V A - V B).block (m + 1) = (R m).toLp p := by
      simp [block_sub, hV, Set.indicator_of_mem hA, Set.indicator_of_notMem hB]
    rw [dist_eq_norm, ← hRw m, ← hblock]
    exact rpow_mul_norm_block_le (V A - V B) (m + 1)
  refine ⟨V, fun A B hAB ↦ ?_⟩
  obtain ⟨m, hm⟩ := not_forall.1 (Set.ext_iff.not.1 hAB)
  by_cases hA : m ∈ A
  · exact hsep hA fun hB ↦ hm (iff_of_true hA hB)
  · rw [dist_comm]
    exact hsep (by tauto) hA

/-- **The Besov space `B^s_{p,∞}` is not separable** on a nontrivial finite-dimensional space, with
values in a nontrivial `F`, for every `s` and every `1 ≤ p ≤ ∞`; in particular the Hölder–Zygmund
space `𝒞^s = B^s_{∞,∞}` is not separable, whereas its little space `c^s` is
(`TauCeti.BesovSpace.instSeparableSpaceLittleBesov`). -/
theorem not_separableSpace [Nontrivial E] [Nontrivial F] (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ¬ SeparableSpace (BesovSpace F φ s p ∞) := by
  intro hsep
  -- Change to a bump function with `φ.rOut < 2 φ.rIn`.
  let φ₀ : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  have : SeparableSpace (BesovSpace F φ₀ s p ∞) :=
    (bumpEquiv F φ φ₀ s p ∞).surjective.denseRange.separableSpace
      (bumpEquiv F φ φ₀ s p ∞).continuous
  obtain ⟨V, hV⟩ := exists_pairwise_one_le_dist (F := F) (φ := φ₀) (by norm_num [φ₀]) s p
  -- In a separable space, disjoint open balls are countably many; the subsets of `ℕ` are not.
  have hdisj : Pairwise fun A B ↦ Disjoint (ball (V A) (1 / 2)) (ball (V B) (1 / 2)) :=
    fun A B hAB ↦ ball_disjoint_ball (by linarith [hV hAB])
  have : Countable (Set ℕ) :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
      fun A ↦ ⟨V A, mem_ball_self (by norm_num)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end NotSeparable

end TauCeti.BesovSpace
