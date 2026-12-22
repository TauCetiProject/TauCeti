/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.LeafDistribution
public import TauCeti.Probability.Martingale.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Averages on a finite tree

Assign vectors to the leaves of a finite uniform tree. Averaging over the block containing
a leaf gives a martingale for the tree filtration. Each average lies in the convex hull of
the vectors in its block. For a binary tree, each parent is the midpoint of its children.
These facts turn geometric separation of consecutive blocks into lower bounds on martingale
jumps.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 306–307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The average of the vectors in the block of leaves containing `ω`, after revealing
`j` digits in the uniform `b`-ary tree of depth `n`. The process is constant after depth `n`.
Only the values of `x` at indices below `b ^ n` are used. -/
def treeAverage (x : ℕ → E) (b n j : ℕ) (ω : Fin (b ^ n)) : E :=
  (b ^ (n - j) : ℝ)⁻¹ • ∑ i ∈ Ico
    (ω.val / b ^ (n - j) * b ^ (n - j))
    ((ω.val / b ^ (n - j) + 1) * b ^ (n - j)), x i

/-- The block formula for a tree average. -/
theorem treeAverage_def (x : ℕ → E) (b n j : ℕ) (ω : Fin (b ^ n)) :
    treeAverage x b n j ω = (b ^ (n - j) : ℝ)⁻¹ • ∑ i ∈ Ico
      (ω.val / b ^ (n - j) * b ^ (n - j))
      ((ω.val / b ^ (n - j) + 1) * b ^ (n - j)), x i := (rfl)

/-- Leaves in the same block have the same average. -/
theorem treeAverage_eq_of_div_eq (x : ℕ → E) (b n j : ℕ) {ω ω' : Fin (b ^ n)}
    (h : ω.val / b ^ (n - j) = ω'.val / b ^ (n - j)) :
    treeAverage x b n j ω = treeAverage x b n j ω' := by
  rw [treeAverage_def, treeAverage_def, h]

/-- A tree average is the corresponding linear combination of the leaf distribution. -/
theorem treeAverage_eq_sum_leafDistribution (x : ℕ → E) (b n j : ℕ)
    (ω : Fin (b ^ n)) :
    treeAverage x b n j ω =
      ∑ i ∈ range (b ^ n), leafDistribution b n j ω i • x i := by
  classical
  have hd : b ^ (n - j) ∣ b ^ n := pow_dvd_pow b (Nat.sub_le n j)
  have hm : 0 < b ^ (n - j) := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt ω.isLt)
  have hq : (ω.val / b ^ (n - j) + 1) * b ^ (n - j) ≤ b ^ n := by
    obtain ⟨k, hk⟩ := hd
    have hlt : ω.val / b ^ (n - j) < k := by
      apply (Nat.div_lt_iff_lt_mul hm).2
      simpa [hk, mul_comm] using ω.isLt
    calc
      _ ≤ k * b ^ (n - j) := Nat.mul_le_mul_right _ hlt
      _ = b ^ n := by nlinarith [hk]
  have hs : {i ∈ range (b ^ n) | i / b ^ (n - j) = ω.val / b ^ (n - j)} =
      Ico (ω.val / b ^ (n - j) * b ^ (n - j))
        ((ω.val / b ^ (n - j) + 1) * b ^ (n - j)) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hm]
    simp only [add_mul, one_mul] at *
    omega
  simp only [leafDistribution_apply, ite_smul, zero_smul]
  rw [← sum_filter, hs, treeAverage_def, smul_sum]

/-- After all digits are revealed, a tree average is its assigned leaf vector. -/
@[simp]
theorem treeAverage_of_le (x : ℕ → E) {b n j : ℕ} (hj : n ≤ j)
    (ω : Fin (b ^ n)) : treeAverage x b n j ω = x ω := by
  simp [treeAverage_def, Nat.sub_eq_zero_of_le hj]

/-- Every tree average belongs to the convex hull of the vectors in its block. -/
theorem treeAverage_mem_convexHull (x : ℕ → E) (b n j : ℕ) (ω : Fin (b ^ n)) :
    treeAverage x b n j ω ∈ convexHull ℝ (x '' Set.Ico
      (ω.val / b ^ (n - j) * b ^ (n - j))
      ((ω.val / b ^ (n - j) + 1) * b ^ (n - j))) := by
  have hd : b ^ (n - j) ∣ b ^ n := pow_dvd_pow b (Nat.sub_le n j)
  have hm : 0 < b ^ (n - j) := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt ω.isLt)
  have h := (convex_convexHull ℝ (x '' Set.Ico
    (ω.val / b ^ (n - j) * b ^ (n - j))
    ((ω.val / b ^ (n - j) + 1) * b ^ (n - j)))).centerMass_mem
    (t := Ico (ω.val / b ^ (n - j) * b ^ (n - j))
      ((ω.val / b ^ (n - j) + 1) * b ^ (n - j))) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (by
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have he : (ω.val / b ^ (n - j) + 1) * b ^ (n - j) -
          ω.val / b ^ (n - j) * b ^ (n - j) = b ^ (n - j) := by simp [add_mul]
      rw [he]
      exact_mod_cast hm)
    (fun i hi ↦ subset_convexHull ℝ _ ⟨i, Finset.mem_Ico.mp hi, rfl⟩)
  simpa [centerMass, treeAverage_def, add_mul, Nat.cast_pow] using h

/-- A binary parent average is the midpoint of the two child averages. The hypotheses
specify the left and right children by their block indices. -/
theorem treeAverage_binary_eq_midpoint (x : ℕ → E) {n j : ℕ} (hj : j < n)
    (ω ω₀ ω₁ : Fin (2 ^ n))
    (h₀ : ω₀.val / 2 ^ (n - (j + 1)) = 2 * (ω.val / 2 ^ (n - j)))
    (h₁ : ω₁.val / 2 ^ (n - (j + 1)) = 2 * (ω.val / 2 ^ (n - j)) + 1) :
    treeAverage x 2 n j ω =
      midpoint ℝ (treeAverage x 2 n (j + 1) ω₀) (treeAverage x 2 n (j + 1) ω₁) := by
  rw [midpoint_eq_smul_add]
  have he : n - j = n - (j + 1) + 1 := by omega
  have hp : (2 : ℕ) ^ (n - j) = 2 ^ (n - (j + 1)) * 2 := by rw [he, pow_succ]
  simp only [treeAverage_def, h₀, h₁]
  have hs : ∑ i ∈ Ico (ω.val / 2 ^ (n - j) * 2 ^ (n - j))
      ((ω.val / 2 ^ (n - j) + 1) * 2 ^ (n - j)), x i =
      (∑ i ∈ Ico (2 * (ω.val / 2 ^ (n - j)) * 2 ^ (n - (j + 1)))
        ((2 * (ω.val / 2 ^ (n - j)) + 1) * 2 ^ (n - (j + 1))), x i) +
      ∑ i ∈ Ico ((2 * (ω.val / 2 ^ (n - j)) + 1) * 2 ^ (n - (j + 1)))
        ((2 * (ω.val / 2 ^ (n - j)) + 1 + 1) * 2 ^ (n - (j + 1))), x i := by
    have hl : ω.val / 2 ^ (n - j) * 2 ^ (n - j) =
        2 * (ω.val / 2 ^ (n - j)) * 2 ^ (n - (j + 1)) := by rw [hp]; ring
    have hr : (ω.val / 2 ^ (n - j) + 1) * 2 ^ (n - j) =
        (2 * (ω.val / 2 ^ (n - j)) + 1 + 1) * 2 ^ (n - (j + 1)) := by rw [hp]; ring
    rw [hl, hr]
    exact (sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))).symm
  rw [hs]
  have hc : (2 : ℝ) ^ (n - j) = 2 ^ (n - (j + 1)) * 2 := by rw [he, pow_succ]
  norm_num only [Nat.cast_ofNat]
  rw [hc, mul_inv_rev, mul_smul, smul_add]
  simp only [invOf_eq_inv]

end Algebra

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common norm bound on the vectors in a block also bounds its average. -/
theorem norm_treeAverage_le (x : ℕ → E) (b n j : ℕ) (ω : Fin (b ^ n)) {C : ℝ}
    (hx : ∀ i ∈ Set.Ico (ω.val / b ^ (n - j) * b ^ (n - j))
      ((ω.val / b ^ (n - j) + 1) * b ^ (n - j)), ‖x i‖ ≤ C) :
    ‖treeAverage x b n j ω‖ ≤ C := by
  have hsub : convexHull ℝ (x '' Set.Ico (ω.val / b ^ (n - j) * b ^ (n - j))
      ((ω.val / b ^ (n - j) + 1) * b ^ (n - j))) ⊆ Metric.closedBall (0 : E) C := by
    apply convexHull_min _ (convex_closedBall (0 : E) C)
    rintro _ ⟨i, hi, rfl⟩
    simpa using hx i hi
  simpa using hsub (treeAverage_mem_convexHull x b n j ω)

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averages of arbitrary Banach-valued leaf vectors form a martingale on the uniform
tree. -/
theorem martingale_treeAverage [CompleteSpace E] (x : ℕ → E) (b n : ℕ) :
    Martingale (treeAverage x b n) (treeFiltration b n) (uniformOn Set.univ) := by
  let T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] E :=
    ∑ i ∈ range (b ^ n), (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i).smulRight (x i)
  have h := T.martingale_comp (martingale_leafDistribution b n)
  have hT (z : lp (fun _ : ℕ ↦ ℝ) 1) : T z = ∑ i ∈ range (b ^ n), z i • x i := by
    simp [T, lp.evalCLM]
  simpa only [hT, ← treeAverage_eq_sum_leafDistribution] using h

end Normed

end TauCeti
