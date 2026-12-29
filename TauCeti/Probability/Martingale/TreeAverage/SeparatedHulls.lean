/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TreeAverage.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.SeparatedHulls
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Bounded binary martingales from separated convex hulls

If the initial and tail convex hulls of a sequence stay at least `δ` apart, averages of
consecutive equal-size blocks form binary martingales whose jumps have norm at least `δ / 2`.
Unit-ball sequences give martingales bounded by one, at every prescribed finite depth.
In particular, every nonreflexive real or complex Banach space admits such martingales with a
single positive jump bound independent of depth. Convex hulls and averages use real scalars,
also in the complex case.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 306–307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_children_ge {x : ℕ → E} {δ : ℝ}
    (hsep : ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
      ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b)
    {n j q : ℕ} (ω₀ ω₁ : Fin (2 ^ n))
    (h₀ : ω₀.val / 2 ^ (n - j) = 2 * q)
    (h₁ : ω₁.val / 2 ^ (n - j) = 2 * q + 1) :
    δ ≤ dist (treeAverage x 2 n j ω₀) (treeAverage x 2 n j ω₁) := by
  let k := (2 * q + 1) * 2 ^ (n - j) - 1
  apply hsep k
  · apply (convexHull_mono (Set.image_mono ?_)) (treeAverage_mem_convexHull x 2 n j ω₀)
    rw [h₀]
    intro i hi
    dsimp [k]
    exact Nat.le_sub_one_of_lt hi.2
  · apply (convexHull_mono (Set.image_mono ?_)) (treeAverage_mem_convexHull x 2 n j ω₁)
    rw [h₁]
    intro i hi
    have hk : 0 < (2 * q + 1) * 2 ^ (n - j) := by positivity
    dsimp [k]
    exact lt_of_lt_of_le (Nat.sub_lt hk (by omega)) hi.1

/-- Each parent average is the midpoint of the given child average and another
next-level average at distance at least `δ` from it, provided the initial and tail
convex hulls are separated by `δ`. -/
theorem exists_treeAverage_eq_midpoint_of_separated_convexHulls {x : ℕ → E} {δ : ℝ}
    (hsep : ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
      ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b)
    {n j : ℕ} (hj : j < n) (ω : Fin (2 ^ n)) :
    ∃ ω' : Fin (2 ^ n),
      treeAverage x 2 n j ω =
        midpoint ℝ (treeAverage x 2 n (j + 1) ω) (treeAverage x 2 n (j + 1) ω') ∧
      δ ≤ dist (treeAverage x 2 n (j + 1) ω) (treeAverage x 2 n (j + 1) ω') := by
  let m := 2 ^ (n - (j + 1))
  let q := ω.val / 2 ^ (n - j)
  have hm : 0 < m := by dsimp [m]; positivity
  have hp : 2 ^ (n - j) = m * 2 := by
    dsimp [m]
    rw [← pow_succ]
    congr 1
    omega
  have hd : 2 ^ (n - j) ∣ 2 ^ n := pow_dvd_pow 2 (Nat.sub_le n j)
  have hq : q < 2 ^ n / 2 ^ (n - j) := Nat.div_lt_div_of_lt_of_dvd hd ω.isLt
  have hbound : (q + 1) * (m * 2) ≤ 2 ^ n := by
    rw [← hp]
    exact (Nat.mul_le_mul_right _ hq).trans_eq (Nat.div_mul_cancel hd)
  let ω₀ : Fin (2 ^ n) := ⟨2 * q * m, by nlinarith⟩
  let ω₁ : Fin (2 ^ n) := ⟨(2 * q + 1) * m, by nlinarith⟩
  have h₀ : ω₀.val / m = 2 * q := by dsimp [ω₀]; exact Nat.mul_div_cancel _ hm
  have h₁ : ω₁.val / m = 2 * q + 1 := by dsimp [ω₁]; exact Nat.mul_div_cancel _ hm
  have hparent := treeAverage_binary_eq_midpoint x hj ω ω₀ ω₁ h₀ h₁
  have hdist := dist_children_ge hsep ω₀ ω₁ h₀ h₁
  have hdiv : (ω.val / m) / 2 = q := by rw [Nat.div_div_eq_div_mul, ← hp]
  have hval : treeAverage x 2 n (j + 1) ω = treeAverage x 2 n (j + 1) ω₀ ∨
      treeAverage x 2 n (j + 1) ω = treeAverage x 2 n (j + 1) ω₁ := by
    have hcases : ω.val / m = 2 * q ∨ ω.val / m = 2 * q + 1 := by omega
    rcases hcases with h | h
    · exact Or.inl (treeAverage_eq_of_div_eq x 2 n (j + 1) (h.trans h₀.symm))
    · exact Or.inr (treeAverage_eq_of_div_eq x 2 n (j + 1) (h.trans h₁.symm))
  rcases hval with h | h
  · exact ⟨ω₁, by rw [h, hparent], by rwa [h]⟩
  · exact ⟨ω₀, by rw [h, hparent, midpoint_comm], by rwa [h, dist_comm]⟩

/-- Separation of the initial and tail convex hulls by `δ` forces every binary-tree
average jump to have norm at least `δ / 2`, at every leaf and every time before the depth. -/
theorem le_norm_treeAverage_succ_sub_of_separated_convexHulls {x : ℕ → E} {δ : ℝ}
    (hsep : ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
      ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b)
    {n j : ℕ} (hj : j < n) (ω : Fin (2 ^ n)) :
    δ / 2 ≤ ‖treeAverage x 2 n (j + 1) ω - treeAverage x 2 n j ω‖ := by
  obtain ⟨ω', hmid, hdist⟩ := exists_treeAverage_eq_midpoint_of_separated_convexHulls hsep hj ω
  rw [hmid, ← dist_eq_norm, dist_left_midpoint]
  norm_num
  linarith

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonreflexive real or complex Banach space admits unit-ball binary martingales of
arbitrarily large finite depth with one fixed positive lower bound on every jump. -/
theorem exists_bounded_binary_martingale_of_not_surjective_inclusionInDoubleDual
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (hE : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ n : ℕ, ∃ f : ℕ → Fin (2 ^ n) → E,
      Martingale f (treeFiltration 2 n) (uniformOn univ) ∧
      (∀ j ω, ‖f j ω‖ ≤ 1) ∧
      ∀ j < n, ∀ ω, θ ≤ ‖f (j + 1) ω - f j ω‖ := by
  obtain ⟨δ, x, hδ, hx, hsep⟩ :=
    exists_seq_separated_convexHulls_of_not_surjective_inclusionInDoubleDual hE
  refine ⟨δ / 2, half_pos hδ, fun n ↦ ⟨treeAverage x 2 n, martingale_treeAverage x 2 n, ?_, ?_⟩⟩
  · exact fun j ω ↦ norm_treeAverage_le x 2 n j ω (fun i _ ↦ hx i)
  · exact fun j hj ω ↦ le_norm_treeAverage_succ_sub_of_separated_convexHulls hsep hj ω

end TauCeti
