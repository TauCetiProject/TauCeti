/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.BlockShift
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Haar block shifts randomized by generation

Group parent Haar functions into generations before inserting independent real signs.
The randomized block shift is bounded by the upper randomized martingale constant,
with no dependence on the descendant depth. The deterministic sum is bounded by the
product of the lower and upper constants. The signs belong to generations, rather than
to individual cells; this is the randomization used in dyadic convolution estimates.

The block boundaries may be any nondecreasing positive sequence with each block
contained in one dyadic partition. In particular, boundaries `2 ^ (k + i)` give
consecutive spatial generations. The input estimate also holds for arbitrary Bochner
inputs, with their full norm and without a mean-zero assumption.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sum_block_eq_atom {m n : ℕ} (hm : 0 < m) (hn : n ≤ 2 * m)
    (g : ℕ → I → ℝ) (hg : ∀ j, m ≤ j → j < n → ∀ x, x ∉ dyadicCell j → g j x = 0)
    (c : ℕ → E) (x : I) :
    (∑ j ∈ Finset.Ico m n, g j x • c j) =
      if dyadicAtom m x < n then g (dyadicAtom m x) x • c (dyadicAtom m x) else 0 := by
  have ha := dyadicAtom_mem_Ico hm x
  have hz (j : ℕ) (hj : j ∈ Finset.Ico m n) (hne : j ≠ dyadicAtom m x) :
      g j x • c j = 0 := by
    have hj' := Finset.mem_Ico.mp hj
    rw [hg j hj'.1 hj'.2 x (fun hx ↦ hne
      ((dyadicAtom_eq_iff ⟨hj'.1, hj'.2.trans_le hn⟩).2 hx).symm), zero_smul]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem _ (Finset.mem_Ico.mpr ⟨ha.1, h⟩) hz
  · apply Finset.sum_eq_zero
    intro j hj
    exact hz j hj (by intro he; subst j; exact h (Finset.mem_Ico.mp hj).2)

/-- On a block contained in one dyadic partition, a bounded Haar block shift is a
pointwise real contraction of the corresponding Haar block. The scalar is common to
all vector coefficients because at most one parent cell contributes. -/
private theorem sum_Ico_haarBlockGenerator_smul_eq_smul {r m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (hm : 0 < m) (hn : n ≤ 2 * m)
    (c : ℕ → E) (x : I) :
    ∃ t : ℝ, |t| ≤ 1 ∧
      (∑ j ∈ Finset.Ico m n, haarBlockGenerator r a (j - 1) x • c j) =
        t • ∑ j ∈ Finset.Ico m n, haarFun j x • c j := by
  have hgen := sum_block_eq_atom hm hn
    (fun j ↦ haarBlockGenerator r a (j - 1))
    (fun j hj _ x hx ↦ by
      simpa only [Nat.sub_add_cancel (hm.trans_le hj)] using
        haarBlockGenerator_eq_zero_of_notMem r a (j - 1) (by
          simpa only [Nat.sub_add_cancel (hm.trans_le hj)] using hx)) c x
  have hhaar := sum_block_eq_atom hm hn haarFun
    (fun j hj _ _ hx ↦ haarFun_eq_zero (hm.trans_le hj) hx) c x
  rw [hgen, hhaar]
  by_cases h : dyadicAtom m x < n
  · simp only [h, ↓reduceIte]
    let j := dyadicAtom m x
    have hj : 0 < j := hm.trans_le (dyadicAtom_mem_Ico hm x).1
    have hb : ‖haarBlockGenerator r a (j - 1) x‖ ≤ ‖haarFun j x‖ := by
      simpa only [Nat.sub_add_cancel hj] using norm_haarBlockGenerator_le ha (j - 1) x
    refine ⟨haarBlockGenerator r a (j - 1) x / haarFun j x, ?_, ?_⟩
    · simpa only [← Real.norm_eq_abs, norm_div] using
        div_le_one_of_le₀ hb (norm_nonneg _)
    · by_cases hz : haarFun j x = 0
      · have hg : haarBlockGenerator r a (j - 1) x = 0 :=
          norm_le_zero_iff.mp (by simpa [hz] using hb)
        simp [j, hz, hg]
      · simp [j, smul_smul, hz]
  · exact ⟨0, by norm_num, by simp [h]⟩

variable {N : ℕ} {p : ℝ≥0∞}

/-- Independent signs on parent generations give a contraction from the original Haar
blocks to their bounded descendant replacements. No martingale bound is needed here. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (m n : Fin N → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≤ 2 * m i)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → ℕ → E) :
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
      haarBlockGenerator r a (j - 1) x • c i j) p volume ≤
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
      haarFun j x • c i j) p volume := by
  have hmg (i : Fin N) : AEStronglyMeasurable
      (fun x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
        haarBlockGenerator r a (j - 1) x • c i j) volume := by
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (measurable_haarBlockGenerator r a (j - 1)).stronglyMeasurable
        |>.aestronglyMeasurable.smul_const (c i j)
  have hmh (i : Fin N) : AEStronglyMeasurable
      (fun x ↦ ∑ j ∈ Finset.Ico (m i) (n i), haarFun j x • c i j) volume := by
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (measurable_haarFun j).stronglyMeasurable.aestronglyMeasurable.smul_const (c i j)
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hmg,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hmh]
  apply eLpNorm_mono_eNorm
    ((aestronglyMeasurable_sum_units_smul_prod _ volume hmg).eLpNorm_prod_left)
  intro x
  simp only [eNorm_eq_self]
  choose t ht he using fun i ↦
    sum_Ico_haarBlockGenerator_smul_eq_smul (r := r) ha (hm i) (hn i) (c i) x
  have hp' : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hp_top hp
  rw [← ENNReal.ofReal_toReal hp_top]
  simp_rw [eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment (by positivity : 0 < p.toReal)]
  simp_rw [he]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [one_mul] using rademacherMoment_smul_le hp' ht
      (fun i ↦ ∑ j ∈ Finset.Ico (m i) (n i), haarFun j x • c i j))

variable [CompleteSpace E]

/-- Grouped bounded-depth Haar block outputs are martingale differences at the scaled
parent block boundaries. The parent blocks may span several generations. -/
theorem lpDifferences_sum_Ico_haarBlockGenerator_smul {τ : ℕ → ℕ}
    (hτ : Monotone τ) (hτ0 : 0 < τ 0) (r : ℕ) (a : ℕ → ℝ)
    (c : Fin N → ℕ → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp (τ := fun n ↦ 2 ^ r * τ n)
      (hτ.const_mul (Nat.zero_le _))) p
      (fun i x ↦ ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarBlockGenerator r a (j - 1) x • c i j) := by
  rw [lpDifferences_iff]
  intro i
  have hjpos {j : ℕ} (hj : j ∈ Finset.Ico (τ i.val) (τ (i.val + 1))) : 0 < j :=
    hτ0.trans_le ((hτ (Nat.zero_le _)).trans (Finset.mem_Ico.mp hj).1)
  have hint (j : ℕ) : Integrable
      (fun x ↦ haarBlockGenerator r a (j - 1) x • c i j) :=
    ((memLp_haarBlockGenerator r a (j - 1) 1).integrable le_rfl).smul_const _
  refine ⟨?_, memLp_finsetSum _ (fun j _ ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c i j)).comp_memLp'
      (memLp_haarBlockGenerator r a (j - 1) p)), fun A hA _ ↦ ?_⟩
  · apply StronglyMeasurable.aestronglyMeasurable
    rw [Filtration.comp_apply]
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    have hj' : j - 1 + 2 ≤ τ (i.val + 1) := by
      have := hjpos hj
      have := (Finset.mem_Ico.mp hj).2
      omega
    exact ((measurable_haarBlockGenerator_dyadicFiltration r a (j - 1)).mono
      (dyadicFiltration.mono (Nat.mul_le_mul_left _ hj')) le_rfl).stronglyMeasurable.smul_const _
  · refine ⟨(integrable_finsetSum _ fun j _ ↦ hint j).integrableOn, ?_⟩
    rw [integral_finsetSum _ fun j _ ↦ (hint j).integrableOn]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Filtration.comp_apply] at hA
    rw [integral_smul_const, setIntegral_haarBlockGenerator_eq_zero r a (j - 1)
      (by simpa only [Nat.sub_add_cancel (hjpos hj)] using
        Nat.mul_le_mul_left (2 ^ r) (Finset.mem_Ico.mp hj).1)
      hA, zero_smul]

/-- Randomizing a bounded Haar shift once per generation costs only the upper randomized
martingale constant. The input can have arbitrary vector coefficients in each parent cell. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le_of_randomBound
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i, τ (i + 1) ≤ 2 * τ i) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → ℕ → E) :
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
      haarBlockGenerator r a (j - 1) x • c i j) p volume ≤
      B * eLpNorm (fun x ↦ ∑ i : Fin N, ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarFun j x • c i j) p volume := by
  exact (rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le ha _ _
    (fun i ↦ hτ0.trans_le (hτ (Nat.zero_le _))) (fun i ↦ hblock i.val) hp hp_top c).trans
    (hB.le_of_lpDifferences (lpDifferences_sum_Ico_haarFun_smul hτ hτ0 c p) hp hp_top)

/-- The scale-randomized block shift of any Bochner input is bounded by the upper
randomized constant times the full input norm. An arbitrary initial mean is permitted. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i, τ (i + 1) ≤ 2 * τ i) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) (N : ℕ) :
    rademacherELpNorm (fun i : Fin N ↦ fun x ↦
      ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarBlockGenerator r a (j - 1) x • haarCoeff f j) p volume ≤
      B * eLpNorm f p volume := by
  let F := dyadicFiltration.comp hτ
  have he (j : ℕ) :
      (fun x ↦ ∑ k ∈ Finset.range (τ j), haarFun k x • haarCoeff f k) =ᵐ[volume]
        volume[f | F j] := by
    simpa only [F, Filtration.comp_apply] using
      sum_range_haarFun_smul_haarCoeff_ae_eq_condExp (hf.integrable hp)
        (hτ0.trans_le (hτ (Nat.zero_le j)))
  have hd (i : Fin N) :
      (fun x ↦ ∑ k ∈ Finset.Ico (τ i.val) (τ (i.val + 1)), haarFun k x • haarCoeff f k) =ᵐ[volume]
        (fun x ↦ volume[f | F (i.val + 1)] x - volume[f | F i.val] x) := by
    filter_upwards [he (i.val + 1), he i.val] with x hx hy
    rw [Finset.sum_Ico_eq_sub _ (hτ i.val.le_succ), hx, hy]
  have hu := hB.rademacherELpNorm_le_with_initial_value
    (martingale_condExp f F volume) hp hp_top (n := N) (hf.condExp hp)
  have hb := rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le (r := r) ha
    (fun i : Fin N ↦ τ i.val) (fun i ↦ τ (i.val + 1))
    (fun i ↦ hτ0.trans_le (hτ (Nat.zero_le _))) (fun i ↦ hblock i.val) hp hp_top
    (fun _ ↦ haarCoeff f)
  rw [rademacherELpNorm_congr_ae _ p volume hd] at hb
  exact hb.trans (hu.trans (mul_le_mul' le_rfl (eLpNorm_condExp_le_eLpNorm f hp)))

/-- The deterministic sum of generation blocks of an arbitrary input is bounded by the
product of the one-sided randomized constants, with no centering loss. -/
theorem eLpNorm_sum_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i, τ (i + 1) ≤ 2 * τ i) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ i : Fin N,
      ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarBlockGenerator r a (j - 1) x • haarCoeff f j) p volume ≤
      (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hl := hA.le_of_lpDifferences
    (lpDifferences_sum_Ico_haarBlockGenerator_smul hτ hτ0 r a
      (fun _ : Fin N ↦ haarCoeff f) p) hp hp_top
  have hu := rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    (r := r) hτ hτ0 hblock ha hB hp hp_top hf N
  exact hl.trans (by
    simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

end TauCeti.unitInterval
