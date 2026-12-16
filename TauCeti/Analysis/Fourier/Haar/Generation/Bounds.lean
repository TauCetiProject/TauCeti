/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.BlockShift
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization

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

The proofs follow the cellwise estimates
`rademacherELpNorm_haarBlockGenerator_smul_le` and
`eLpNorm_sum_haarBlockGenerator_smul_le` in `Haar.BlockShift`; the contraction
argument is shared there with arbitrary finite families of parent blocks.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N : ℕ} {p : ℝ≥0∞}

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
  have he (i : Fin N) (x : I) :
      (∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarBlockGenerator r a (j - 1) x • c i j) =
      ∑ k ∈ Finset.Ico (2 ^ r * τ i.val) (2 ^ r * τ (i.val + 1)),
        haarFun k x • (a k • c i (k / 2 ^ r)) := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_left _ (hτ i.val.le_succ)),
      ← Finset.sum_Ico_sub (f := fun j ↦ ∑ k ∈ Finset.range (2 ^ r * j),
        haarFun k x • (a k • c i (k / 2 ^ r))) (hτ i.val.le_succ)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjpos : 0 < j :=
      hτ0.trans_le ((hτ (Nat.zero_le _)).trans (Finset.mem_Ico.mp hj).1)
    rw [← Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_left _ j.le_succ)]
    have hj1 : j - 1 + 1 = j := by omega
    have hj2 : j - 1 + 2 = j + 1 := by omega
    simp only [haarBlockGenerator_def, hj1, hj2, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hdiv : k / 2 ^ r = j := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [hdiv, mul_smul, smul_comm]
  simpa only [← he] using lpDifferences_sum_Ico_haarFun_smul
    (hτ.const_mul (Nat.zero_le (2 ^ r))) (by positivity)
    (fun i k ↦ a k • c i (k / 2 ^ r)) p

/-- Randomizing a bounded Haar shift once per generation costs only the upper randomized
martingale constant. The input can have arbitrary vector coefficients in each parent cell. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le_of_randomBound
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i : Fin N, τ (i.val + 1) ≤ 2 * τ i.val) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → ℕ → E) :
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
      haarBlockGenerator r a (j - 1) x • c i j) p volume ≤
      B * eLpNorm (fun x ↦ ∑ i : Fin N, ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarFun j x • c i j) p volume := by
  exact (rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le ha _ _
    (fun i ↦ hτ0.trans_le (hτ (Nat.zero_le _))) hblock hp hp_top c).trans
    (hB.le_of_lpDifferences (lpDifferences_sum_Ico_haarFun_smul hτ hτ0 c p) hp hp_top)

/-- The scale-randomized block shift of any Bochner input is bounded by the upper
randomized constant times the full input norm. An arbitrary initial mean is permitted. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    (N : ℕ) {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i : Fin N, τ (i.val + 1) ≤ 2 * τ i.val) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) :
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
    (fun i ↦ hτ0.trans_le (hτ (Nat.zero_le _))) hblock hp hp_top
    (fun _ ↦ haarCoeff f)
  rw [rademacherELpNorm_congr_ae _ p volume hd] at hb
  exact hb.trans (hu.trans (mul_le_mul' le_rfl (eLpNorm_condExp_le_eLpNorm f hp)))

/-- The deterministic sum of generation blocks of an arbitrary input is bounded by the
product of the one-sided randomized constants, with no centering loss. -/
theorem eLpNorm_sum_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    (N : ℕ) {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ0 : 0 < τ 0)
    (hblock : ∀ i : Fin N, τ (i.val + 1) ≤ 2 * τ i.val) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) :
    eLpNorm (fun x ↦ ∑ i : Fin N,
      ∑ j ∈ Finset.Ico (τ i.val) (τ (i.val + 1)),
        haarBlockGenerator r a (j - 1) x • haarCoeff f j) p volume ≤
      (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hl := hA.le_of_lpDifferences
    (lpDifferences_sum_Ico_haarBlockGenerator_smul hτ hτ0 r a
      (fun _ : Fin N ↦ haarCoeff f) p) hp hp_top
  have hu := rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_haarCoeff_le
    (r := r) N hτ hτ0 hblock ha hB hp hp_top hf
  exact hl.trans (by
    simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

end TauCeti.unitInterval
