/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.ODE.LinearMultistep.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.QuadraticBounds

/-!
# G-stability of one-leg methods

The one-leg method of a linear multistep method `m` with `k` steps advances a sequence `Y` by
`∑ j, α j • Y (n + j) = h • f r (∑ j, β j • Y (n + j))`: the field is evaluated once, at the
`β`-weighted combination of the window, instead of being combined from `k + 1` evaluations.

For a real `k × k` matrix `G`, `LinearMultistepMethod.IsGStableWith` says that `G` is positive
definite and that for every real `y 0, …, y k` the `G`-form of the new window
`(y 1, …, y k)` exceeds that of the old window `(y 0, …, y (k - 1))` by at most
`2 (∑ j, β j y j) (∑ j, α j y j)`. Positive definiteness makes
`∑ i, ∑ j, G i j * ⟪e i, e j⟫_ℝ` the square of a norm on windows `e` of vectors in a real inner
product space, the `G`-norm.

* `LinearMultistepMethod.IsGStableWith.sum_mul_inner_sub_le` is the same inequality for windows of
  vectors in a real inner product space, with products replaced by inner products. It follows from
  the scalar one by the Schur product theorem, in the form of
  `Matrix.sum_mul_inner_nonneg_of_quadratic_nonneg`.
* `LinearMultistepMethod.gNorm_le_of_isGStableWith`: a G-stable one-leg method is contractive in
  the `G`-norm on dissipative fields, those with `⟪f r u - f r v, u - v⟫_ℝ ≤ 0`, for every step
  `h ≥ 0`. If two sequences satisfy the one-leg equation at index `n` with the same `r` and `h`,
  the `G`-form of the window of their differences at `n + 1` is at most that at `n`.

## References

* G. Dahlquist, *G-stability is equivalent to A-stability*, BIT **18** (1978), 384–401.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, equation (96) and Definition 17 with the argument following it.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- A linear multistep method `m` with `k` steps is G-stable with the real `k × k` matrix `G`
when `G` is positive definite and, for all real `y 0, …, y k`,
`∑ i, ∑ j, G i j y (i + 1) y (j + 1) - ∑ i, ∑ j, G i j y i y j ≤
2 (∑ j, β j y j) (∑ j, α j y j)`. -/
structure IsGStableWith (G : Matrix (Fin k) (Fin k) ℝ) : Prop where
  /-- The matrix `G` is positive definite. -/
  posDef : G.PosDef
  /-- The `G`-form of the new window exceeds that of the old one by at most
  `2 (∑ j, β j y j) (∑ j, α j y j)`. -/
  sum_mul_sub_le : ∀ y : Fin (k + 1) → ℝ,
    ∑ i, ∑ j, G i j * y i.succ * y j.succ - ∑ i, ∑ j, G i j * y i.castSucc * y j.castSucc ≤
      2 * (∑ j, m.β j * y j) * (∑ j, m.α j * y j)

/-- G-stability with `G` unfolds to positive definiteness of `G` and the scalar inequality. -/
theorem isGStableWith_iff {G : Matrix (Fin k) (Fin k) ℝ} :
    m.IsGStableWith G ↔ G.PosDef ∧ ∀ y : Fin (k + 1) → ℝ,
      ∑ i, ∑ j, G i j * y i.succ * y j.succ - ∑ i, ∑ j, G i j * y i.castSucc * y j.castSucc ≤
        2 * (∑ j, m.β j * y j) * (∑ j, m.α j * y j) :=
  ⟨fun h ↦ ⟨h.posDef, h.sum_mul_sub_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {m}

/-- The G-stability inequality passes from real numbers to vectors of a real inner product space:
for every window `e 0, …, e k`,
`∑ i, ∑ j, G i j ⟪e (i + 1), e (j + 1)⟫_ℝ - ∑ i, ∑ j, G i j ⟪e i, e j⟫_ℝ ≤
2 ⟪∑ j, β j • e j, ∑ j, α j • e j⟫_ℝ`. -/
theorem IsGStableWith.sum_mul_inner_sub_le {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {G : Matrix (Fin k) (Fin k) ℝ} (hG : m.IsGStableWith G)
    (e : Fin (k + 1) → F) :
    ∑ i, ∑ j, G i j * ⟪e i.succ, e j.succ⟫_ℝ -
        ∑ i, ∑ j, G i j * ⟪e i.castSucc, e j.castSucc⟫_ℝ ≤
      2 * ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ := by
  -- The difference of the two sides is the form of `S` on the window, where `S` is
  -- `2 β αᵀ` minus `G` placed at the successor indices plus `G` placed at the cast indices.
  set S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun a b ↦
    2 * m.β a * m.α b -
      (Fin.cons 0 fun i ↦ Fin.cons 0 (G i) : Fin (k + 1) → Fin (k + 1) → ℝ) a b +
      (Fin.snoc (fun i ↦ Fin.snoc (G i) 0) 0 : Fin (k + 1) → Fin (k + 1) → ℝ) a b
  have hS (p : Fin (k + 1) → Fin (k + 1) → ℝ) :
      ∑ a, ∑ b, S a b * p a b =
        2 * ∑ a, ∑ b, m.β a * m.α b * p a b - ∑ i, ∑ j, G i j * p i.succ j.succ +
          ∑ i, ∑ j, G i j * p i.castSucc j.castSucc := by
    have hcons : ∑ a, ∑ b,
        (Fin.cons 0 fun i ↦ Fin.cons 0 (G i) : Fin (k + 1) → Fin (k + 1) → ℝ) a b * p a b =
          ∑ i, ∑ j, G i j * p i.succ j.succ := by
      simp [Fin.sum_univ_succ]
    have hsnoc : ∑ a, ∑ b,
        (Fin.snoc (fun i ↦ Fin.snoc (G i) 0) 0 : Fin (k + 1) → Fin (k + 1) → ℝ) a b * p a b =
          ∑ i, ∑ j, G i j * p i.castSucc j.castSucc := by
      simp [Fin.sum_univ_castSucc]
    rw [← hcons, ← hsnoc, Finset.mul_sum]
    simp only [S, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hquad : ∀ y : Fin (k + 1) → ℝ, 0 ≤ ∑ a, ∑ b, S a b * y a * y b := by
    intro y
    have h := hS fun a b ↦ y a * y b
    simp only [← mul_assoc] at h
    rw [h]
    have hprod : ∑ a, ∑ b, m.β a * m.α b * y a * y b =
        (∑ j, m.β j * y j) * ∑ j, m.α j * y j := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    linarith [hG.sum_mul_sub_le y]
  have hinner : ∑ a, ∑ b, m.β a * m.α b * ⟪e a, e b⟫_ℝ =
      ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ := by
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have h := S.sum_mul_inner_nonneg_of_quadratic_nonneg hquad e
  rw [hS fun a b ↦ ⟪e a, e b⟫_ℝ, hinner] at h
  linarith

/-- **Contractivity of G-stable one-leg methods.** If `m` is G-stable with `G`, the field `f` is
dissipative (`⟪f r u - f r v, u - v⟫_ℝ ≤ 0` for all `r`, `u`, `v`), `h ≥ 0`, and the sequences
`Y` and `Y'` both satisfy the one-leg equation
`∑ j, α j • Y (n + j) = h • f r (∑ j, β j • Y (n + j))` at index `n` with the same `r` and `h`,
then the `G`-form of the window of differences `Y - Y'` at `n + 1` is at most that at `n`. -/
theorem gNorm_le_of_isGStableWith {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {G : Matrix (Fin k) (Fin k) ℝ} (hG : m.IsGStableWith G) {f : ℝ → F → F}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0) {r h : ℝ} (hh : 0 ≤ h) {Y Y' : ℕ → F} {n : ℕ}
    (hY : ∑ j, m.α j • Y (n + j) = h • f r (∑ j, m.β j • Y (n + j)))
    (hY' : ∑ j, m.α j • Y' (n + j) = h • f r (∑ j, m.β j • Y' (n + j))) :
    ∑ i : Fin k, ∑ j : Fin k,
        G i j * ⟪Y (n + 1 + i) - Y' (n + 1 + i), Y (n + 1 + j) - Y' (n + 1 + j)⟫_ℝ ≤
      ∑ i : Fin k, ∑ j : Fin k, G i j * ⟪Y (n + i) - Y' (n + i), Y (n + j) - Y' (n + j)⟫_ℝ := by
  set e : Fin (k + 1) → F := fun j ↦ Y (n + j) - Y' (n + j)
  have hα : ∑ j, m.α j • e j =
      h • (f r (∑ j, m.β j • Y (n + j)) - f r (∑ j, m.β j • Y' (n + j))) := by
    simp only [e, smul_sub, Finset.sum_sub_distrib, hY, hY']
  have hβ : ∑ j, m.β j • e j = ∑ j, m.β j • Y (n + j) - ∑ j, m.β j • Y' (n + j) := by
    simp only [e, smul_sub, Finset.sum_sub_distrib]
  have hright : ⟪∑ j, m.β j • e j, ∑ j, m.α j • e j⟫_ℝ ≤ 0 := by
    rw [hα, hβ, real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hh (hf _ _ _)
  have h := hG.sum_mul_inner_sub_le e
  simp only [e, Fin.val_succ, Fin.val_castSucc, ← add_assoc, Nat.add_right_comm n _ 1] at h
  linarith

end LinearMultistepMethod

end TauCeti
