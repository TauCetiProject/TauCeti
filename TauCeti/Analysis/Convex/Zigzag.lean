/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Zigzag concavity and finite mean-zero increments

A function of two vector variables is zigzag-concave when its restriction to every affine
slice `(x + z, y + c • z)`, for a scalar `c` of norm one, is real-concave. This is the
concavity used in Burkholder certificates for martingale transform inequalities.

`zigzagConcave_iff_sum_le` characterizes this property by Jensen's inequality for every finite
mean-zero increment with arbitrary probability weights. In particular, the weights need not
be dyadic. No regularity of the function is needed for this finite characterization.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 329–332.
-/

public section

namespace TauCeti

open scoped BigOperators
open Set

variable {𝕂 E : Type*} [NormedField 𝕂] [AddCommGroup E] [Module ℝ E] [Module 𝕂 E] {U : E → E → ℝ}

/-- A function is zigzag-concave if `z ↦ U (x + z) (y + c • z)` is real-concave for every
base point `(x, y)` and every scalar `c` of norm one. -/
def ZigzagConcave (𝕂 : Type*) [NormedField 𝕂] [Module 𝕂 E] (U : E → E → ℝ) : Prop :=
  ∀ (x y : E) (c : 𝕂), ‖c‖ = 1 → ConcaveOn ℝ univ (fun z ↦ U (x + z) (y + c • z))

/-- Zigzag concavity is equivalent to real concavity on every affine slice in a scalar
direction of norm one. -/
theorem zigzagConcave_iff : ZigzagConcave 𝕂 U ↔
    ∀ (x y : E) (c : 𝕂), ‖c‖ = 1 → ConcaveOn ℝ univ (fun z ↦ U (x + z) (y + c • z)) :=
  Iff.rfl

/-- Every affine slice of a zigzag-concave function in a scalar direction of norm one is
real-concave. -/
theorem ZigzagConcave.concaveOn (hU : ZigzagConcave 𝕂 U) (x y : E) {c : 𝕂}
    (hc : ‖c‖ = 1) : ConcaveOn ℝ univ (fun z ↦ U (x + z) (y + c • z)) :=
  hU x y c hc

/-- If a zigzag-concave function is nonpositive at the base point, it is nonpositive
at one endpoint of any zigzag segment through that point. -/
theorem ZigzagConcave.exists_nonpos_move (hU : ZigzagConcave 𝕂 U) {x y : E}
    (hxy : U x y ≤ 0) {c : 𝕂} (hc : ‖c‖ = 1) (v : E) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ∃ u : ℝ, (u = -a ∨ u = d) ∧ U (x + u • v) (y + c • (u • v)) ≤ 0 := by
  have h := (hU.concaveOn x y hc).comp_linearMap (LinearMap.toSpanSingleton ℝ E v)
  have hmin := h.min_le_of_mem_Icc (by simp) (by simp)
    (show (0 : ℝ) ∈ Icc (-a) d from ⟨neg_nonpos.mpr ha, hd⟩)
  simp only [Function.comp_apply, LinearMap.toSpanSingleton_apply, zero_smul, smul_zero,
    add_zero] at hmin
  rcases min_le_iff.mp (hmin.trans hxy) with h | h
  · exact ⟨-a, .inl rfl, h⟩
  · exact ⟨d, .inr rfl, h⟩

/-- Jensen's inequality for a zigzag-concave function and a finitely supported mean-zero
increment, with arbitrary probability weights. -/
theorem ZigzagConcave.sum_le (hU : ZigzagConcave 𝕂 U) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (z : ι → E) (hw : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hz : ∑ i ∈ s, w i • z i = 0) (x y : E) {c : 𝕂} (hc : ‖c‖ = 1) :
    ∑ i ∈ s, w i * U (x + z i) (y + c • z i) ≤ U x y := by
  simpa only [smul_eq_mul, hz, smul_zero, add_zero] using
    (hU.concaveOn x y hc).le_map_sum (p := z) hw hw₁ (fun _ _ ↦ mem_univ _)

/-- Two-point mean-zero tests already imply zigzag concavity. They allow unequal masses;
tests with only two equal masses would give midpoint concavity instead. -/
theorem zigzagConcave_of_two_point (hU : ∀ (x y z₁ z₂ : E) (c : 𝕂) (a b : ℝ),
    ‖c‖ = 1 → 0 ≤ a → 0 ≤ b → a + b = 1 → a • z₁ + b • z₂ = 0 →
    a * U (x + z₁) (y + c • z₁) + b * U (x + z₂) (y + c • z₂) ≤ U x y) :
    ZigzagConcave 𝕂 U := by
  intro x y c hc
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let m := a • z₁ + b • z₂
  have hm : a • (z₁ - m) + b • (z₂ - m) = 0 := by
    calc
      _ = (a • z₁ + b • z₂) - (a • m + b • m) := by simp only [smul_sub]; abel
      _ = 0 := by rw [← add_smul, hab, one_smul]; exact sub_self _
  have h := hU (x + m) (y + c • m) (z₁ - m) (z₂ - m) c a b hc ha hb hab hm
  simpa only [smul_sub, add_sub_cancel_left, add_add_sub_cancel, smul_eq_mul] using h

/-- Zigzag concavity is equivalent to Jensen's inequality for finite mean-zero increments.
It suffices to test the finite types `Fin n`; the forward implication also applies to an
arbitrary finite subset through `ZigzagConcave.sum_le`. -/
theorem zigzagConcave_iff_sum_le : ZigzagConcave 𝕂 U ↔
    ∀ (n : ℕ) (w : Fin n → ℝ) (z : Fin n → E), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → ∑ i, w i • z i = 0 → ∀ (x y : E) (c : 𝕂), ‖c‖ = 1 →
      ∑ i, w i * U (x + z i) (y + c • z i) ≤ U x y := by
  constructor
  · intro h n w z hw hw₁ hz x y c hc
    exact h.sum_le Finset.univ w z (fun i _ ↦ hw i) hw₁ hz x y hc
  · intro h
    apply zigzagConcave_of_two_point
    intro x y z₁ z₂ c a b hc ha hb hab hz
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h 2 ![a, b] ![z₁, z₂] (by intro i; fin_cases i <;> assumption)
        (by simpa using hab) (by simpa using hz) x y c hc

end TauCeti
