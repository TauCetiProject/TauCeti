/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.PosDef
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Quadratic termination of Broyden's class

Let `A` be a symmetric positive definite `n × n` matrix and `b` a vector, so that the quadratic
`q x = xᵀ A x / 2 - bᵀ x` has the unique minimizer `A⁻¹ b`. Run the quasi-Newton method with exact
line searches on `q` (`Matrix.quadraticSeq`) from a point `x₀` and a positive definite matrix `H₀`,
updating with members of Broyden's class whose parameters `φ k` are nonnegative. Then the
method reaches `A⁻¹ b` in at most `n` steps, and if it does not reach it before step `n`, the
matrix after `n` steps is `A⁻¹`. This is Broyden's quadratic termination theorem.

Write `g_k = A x_k - b` for the gradient of `q` at `x_k` and `s_k = x_(k+1) - x_k` for the
steps. By induction on `k`, every `H_k` is positive definite, and for every `j < k`,

* `H_k A s_j = s_j`: the matrix `H_k` keeps the inverse secant equations of all earlier steps;
* `g_kᵀ s_j = 0`: the gradient is orthogonal to all earlier steps.

The exact line search makes the new gradient orthogonal to the last step. The two relations at
step `k` make the next step `A`-conjugate to every earlier step, `s_kᵀ A s_j = 0`, which is what
lets the update of Broyden's class keep the earlier inverse secant equations
(`Matrix.broydenInvUpdate_mulVec_of_dotProduct_eq_zero`). If none of `g_0, …, g_(n-1)` vanishes,
the `n` steps are nonzero and pairwise `A`-conjugate, hence a basis; `g_n` is orthogonal to all of
them, so `g_n = 0`, and `H_n A` fixes all of them, so `H_n A = 1`.

The statements hold over any linearly ordered field with a star operation, such as `ℝ`, as in
`TauCeti.LinearAlgebra.Matrix.QuasiNewton.PosDef`.

## Main results

* `Matrix.quadraticSeq_terminates`: quadratic termination of Broyden's class with exact line
  searches.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Theorem 8.1, with the exact step (8.4) and Broyden's class (8.6).
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-! ### One exact step -/

section Step

variable {A H : Matrix ι ι 𝕜} {φ : 𝕜} {b x g d s : ι → 𝕜}

omit [DecidableEq ι] in
/-- The gradient `g + A s` after an exact line-search step `s` along `d` from a point with
gradient `g` is orthogonal to the step. -/
private theorem add_mulVec_dotProduct_eq_zero (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) :
    (g + A *ᵥ s) ⬝ᵥ s = 0 := by
  subst hs
  simp only [mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (A *ᵥ d) d]
  rcases eq_or_ne (d ⬝ᵥ (A *ᵥ d)) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- One exact step keeps an earlier relation: if `H A u = u` and `gᵀ u = 0`, then the step is
`A`-conjugate to `u`, the updated matrix still sends `A u` to `u`, and the new gradient is still
orthogonal to `u`. -/
private theorem step_preserves (hA : A.IsSymm) (hH : H.IsSymm) (hg : g = A *ᵥ x - b)
    (hd : d = H *ᵥ g) (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) {u : ι → 𝕜}
    (hu : H *ᵥ (A *ᵥ u) = u) (hgu : g ⬝ᵥ u = 0) :
    s ⬝ᵥ (A *ᵥ u) = 0 ∧ broydenInvUpdate φ H s (A *ᵥ s) *ᵥ (A *ᵥ u) = u ∧
      (A *ᵥ (x + s) - b) ⬝ᵥ u = 0 := by
  have hdu : d ⬝ᵥ (A *ᵥ u) = 0 := by
    rw [hd, dotProduct_comm, hH.dotProduct_mulVec_comm, hu, hgu]
  have hconj : s ⬝ᵥ (A *ᵥ u) = 0 := by rw [hs, smul_dotProduct, hdu, smul_zero]
  have hconj' : A *ᵥ s ⬝ᵥ u = 0 := by
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm, hconj]
  refine ⟨hconj, broydenInvUpdate_mulVec_of_dotProduct_eq_zero φ H hu hconj hconj', ?_⟩
  rw [mulVec_add, ← sub_add_eq_add_sub, ← hg, add_dotProduct, hgu, hconj', add_zero]

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜] [TrivialStar 𝕜]

omit [DecidableEq ι] in
/-- From a positive definite `H`, the exact step along `d = H g` is nonzero if the gradient `g`
is. -/
private theorem step_ne_zero (hA : A.PosDef) (hH : H.PosDef) (hd : d = H *ᵥ g)
    (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) (hg0 : g ≠ 0) : s ≠ 0 := by
  -- `gᵀ H g > 0` and `dᵀ A d > 0` make the step a nonzero multiple of `d = H g ≠ 0`.
  have hd0 : d ≠ 0 := hd ▸ fun h ↦ hg0 (hH.mulVec_injective (by rw [h, mulVec_zero]))
  have hgd : 0 < g ⬝ᵥ d := by simpa [hd] using hH.dotProduct_mulVec_pos hg0
  have hdAd : 0 < d ⬝ᵥ (A *ᵥ d) := by simpa using hA.dotProduct_mulVec_pos hd0
  rw [hs]
  exact smul_ne_zero (neg_ne_zero.2 (div_pos hgd hdAd).ne') hd0

/-- One exact step from a positive definite `H`, with `0 ≤ φ`: the updated matrix is positive
definite and satisfies the inverse secant equation of the step, and the new gradient is
orthogonal to the step. -/
private theorem step_posDef (hA : A.PosDef) (hH : H.PosDef) (hφ : 0 ≤ φ) (hg : g = A *ᵥ x - b)
    (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) :
    (broydenInvUpdate φ H s (A *ᵥ s)).PosDef ∧
      broydenInvUpdate φ H s (A *ᵥ s) *ᵥ (A *ᵥ s) = s ∧ (A *ᵥ (x + s) - b) ⬝ᵥ s = 0 := by
  have horth : (A *ᵥ (x + s) - b) ⬝ᵥ s = 0 := by
    rw [mulVec_add, ← sub_add_eq_add_sub, ← hg]
    exact add_mulVec_dotProduct_eq_zero hs
  rcases eq_or_ne s 0 with h0 | h0
  · simp [h0, hH]
  -- For `s ≠ 0`, the curvature `sᵀ A s` is positive, so the update is positive definite.
  have hsAs : 0 < s ⬝ᵥ (A *ᵥ s) := by simpa using hA.dotProduct_mulVec_pos h0
  have hAs : A *ᵥ s ≠ 0 := fun h ↦ h0 (hA.mulVec_injective (by rw [h, mulVec_zero]))
  have hyHy : 0 < A *ᵥ s ⬝ᵥ (H *ᵥ (A *ᵥ s)) := by simpa using hH.dotProduct_mulVec_pos hAs
  exact ⟨(broydenInvUpdate_posDef_iff H hH hφ hsAs.ne').2 hsAs,
    broydenInvUpdate_mulVec φ H hsAs.ne' hyHy.ne', horth⟩

end Step

/-! ### The invariants along the sequence -/

section Sequence

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜] [TrivialStar 𝕜]
  {A H₀ : Matrix ι ι 𝕜} {b x₀ : ι → 𝕜} {φ : ℕ → 𝕜}

/-- The invariants of the sequence at step `k`: `H_k` is positive definite, and for every
`j < k`, `H_k A s_j = s_j` and `g_kᵀ s_j = 0`, where `s_j = x_(j+1) - x_j` and
`g_k = A x_k - b`. -/
private theorem quadraticSeq_invariant (hA : A.PosDef) (hH₀ : H₀.PosDef) (k : ℕ)
    (hφ : ∀ j < k, 0 ≤ φ j) :
    (quadraticSeq A b φ x₀ H₀ k).2.PosDef ∧ ∀ j < k,
      (quadraticSeq A b φ x₀ H₀ k).2 *ᵥ (A *ᵥ ((quadraticSeq A b φ x₀ H₀ (j + 1)).1 -
        (quadraticSeq A b φ x₀ H₀ j).1)) = (quadraticSeq A b φ x₀ H₀ (j + 1)).1 -
        (quadraticSeq A b φ x₀ H₀ j).1 ∧
      (A *ᵥ (quadraticSeq A b φ x₀ H₀ k).1 - b) ⬝ᵥ ((quadraticSeq A b φ x₀ H₀ (j + 1)).1 -
        (quadraticSeq A b φ x₀ H₀ j).1) = 0 := by
  induction k with
  | zero => exact ⟨by rwa [quadraticSeq_zero], by simp⟩
  | succ k ih =>
    obtain ⟨hH, hrel⟩ := ih fun j hj ↦ hφ j (by omega)
    set p := quadraticSeq A b φ x₀ H₀ k with hp
    have hHs : p.2.IsSymm := hH.isHermitian.isSymm
    have hstep := quadraticStep_def A b (φ k) p rfl rfl rfl
    set s := -(((A *ᵥ p.1 - b) ⬝ᵥ (p.2 *ᵥ (A *ᵥ p.1 - b))) /
      ((p.2 *ᵥ (A *ᵥ p.1 - b)) ⬝ᵥ (A *ᵥ (p.2 *ᵥ (A *ᵥ p.1 - b))))) •
      (p.2 *ᵥ (A *ᵥ p.1 - b)) with hs
    have hsucc : quadraticSeq A b φ x₀ H₀ (k + 1) =
        (p.1 + s, broydenInvUpdate (φ k) p.2 s (A *ᵥ s)) := by
      rw [quadraticSeq_succ, hstep]
    obtain ⟨hpos, hsec, horth⟩ := step_posDef hA hH (hφ k (by omega)) rfl hs
    refine ⟨hsucc ▸ hpos, fun j hj ↦ ?_⟩
    rw [hsucc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨hu, hgu⟩ := hrel j hj
      obtain ⟨-, h₁, h₂⟩ :=
        step_preserves (φ := φ k) hA.isHermitian.isSymm hHs rfl rfl hs hu hgu
      exact ⟨h₁, h₂⟩
    · rw [hsucc, add_sub_cancel_left]
      exact ⟨hsec, horth⟩

/-- The steps of the sequence are pairwise `A`-conjugate: `s_iᵀ A s_j = 0` for `j < i`. -/
private theorem quadraticSeq_conj (hA : A.PosDef) (hH₀ : H₀.PosDef) {i j : ℕ} (hji : j < i)
    (hφ : ∀ k < i, 0 ≤ φ k) :
    ((quadraticSeq A b φ x₀ H₀ (i + 1)).1 - (quadraticSeq A b φ x₀ H₀ i).1) ⬝ᵥ
      (A *ᵥ ((quadraticSeq A b φ x₀ H₀ (j + 1)).1 - (quadraticSeq A b φ x₀ H₀ j).1)) = 0 := by
  obtain ⟨hH, hrel⟩ := quadraticSeq_invariant (b := b) (x₀ := x₀) hA hH₀ i hφ
  obtain ⟨hu, hgu⟩ := hrel j hji
  set p := quadraticSeq A b φ x₀ H₀ i
  rw [quadraticSeq_succ, quadraticStep_def A b (φ i) p rfl rfl rfl, add_sub_cancel_left]
  exact (step_preserves (φ := φ i) hA.isHermitian.isSymm hH.isHermitian.isSymm rfl rfl rfl hu
    hgu).1

/-- A nonzero gradient gives a nonzero step. -/
private theorem quadraticSeq_step_ne_zero (hA : A.PosDef) (hH₀ : H₀.PosDef) {k : ℕ}
    (hφ : ∀ j < k, 0 ≤ φ j) (hg : A *ᵥ (quadraticSeq A b φ x₀ H₀ k).1 - b ≠ 0) :
    (quadraticSeq A b φ x₀ H₀ (k + 1)).1 - (quadraticSeq A b φ x₀ H₀ k).1 ≠ 0 := by
  obtain ⟨hH, -⟩ := quadraticSeq_invariant (b := b) (x₀ := x₀) hA hH₀ k hφ
  set p := quadraticSeq A b φ x₀ H₀ k
  rw [quadraticSeq_succ, quadraticStep_def A b (φ k) p rfl rfl rfl, add_sub_cancel_left]
  exact step_ne_zero hA hH rfl rfl hg

end Sequence

/-! ### Termination -/

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜]

/-- **Quadratic termination of Broyden's class.** Let `A` and `H₀` be positive definite and let
the parameters `φ k` of the first `n` steps be nonnegative, where `n` is the dimension. The
quasi-Newton method with exact line searches on `x ↦ xᵀ A x / 2 - bᵀ x`, starting from
`(x₀, H₀)`, reaches the minimizer `A⁻¹ b` at some step `l ≤ n`; and if it does not reach it at any
step `k < n`, the matrix after `n` steps is `A⁻¹`. -/
theorem quadraticSeq_terminates {A H₀ : Matrix ι ι 𝕜} (hA : A.PosDef) (hH₀ : H₀.PosDef)
    (b x₀ : ι → 𝕜) {φ : ℕ → 𝕜} (hφ : ∀ k < Fintype.card ι, 0 ≤ φ k) :
    (∃ l ≤ Fintype.card ι, (quadraticSeq A b φ x₀ H₀ l).1 = A⁻¹ *ᵥ b) ∧
      ((∀ k < Fintype.card ι, (quadraticSeq A b φ x₀ H₀ k).1 ≠ A⁻¹ *ᵥ b) →
        (quadraticSeq A b φ x₀ H₀ (Fintype.card ι)).2 = A⁻¹) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have := hA.trivialStar
  set n := Fintype.card ι
  set p := quadraticSeq A b φ x₀ H₀
  -- The minimizer is the point where the gradient vanishes.
  have hmin (x : ι → 𝕜) : x = A⁻¹ *ᵥ b ↔ A *ᵥ x - b = 0 := by
    rw [← sub_eq_zero, ← hA.mulVec_injective.eq_iff, mulVec_zero,
      mulVec_sub_nonsing_inv_mulVec hA.isUnit, neg_sub]
  by_cases hreach : ∃ k < n, A *ᵥ (p k).1 - b = 0
  · obtain ⟨k, hk, hgk⟩ := hreach
    exact ⟨⟨k, hk.le, (hmin _).2 hgk⟩, fun h ↦ absurd ((hmin _).2 hgk) (h k hk)⟩
  simp only [not_exists, not_and] at hreach
  -- The first `n` steps are nonzero and pairwise `A`-conjugate, hence span the space.
  set v : Fin n → ι → 𝕜 := fun j ↦ (p (j + 1)).1 - (p j).1
  have hφ' (j : Fin n) : ∀ k < (j : ℕ), 0 ≤ φ k := fun k hk ↦ hφ k (hk.trans j.isLt)
  have hv (j : Fin n) : v j ≠ 0 := quadraticSeq_step_ne_zero hA hH₀ (hφ' j) (hreach j j.isLt)
  have hconj (i j : Fin n) (hij : i ≠ j) : v i ⬝ᵥ (A *ᵥ v j) = 0 := by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · rw [hA.isHermitian.isSymm.dotProduct_mulVec_comm]
      exact quadraticSeq_conj hA hH₀ h (hφ' j)
    · exact quadraticSeq_conj hA hH₀ h (hφ' i)
  have hspan : Submodule.span 𝕜 (Set.range v) = ⊤ :=
    (LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := toBilin' A)
      (LinearMap.BilinForm.iIsOrtho_def.2 fun i j hij ↦ (toBilin'_apply' A _ _).trans
        (hconj i j hij)) fun j ↦ by simpa [toBilin'_apply'] using
          (hA.dotProduct_mulVec_pos (hv j)).ne').span_eq_top_of_card_eq_finrank' (by simp [n])
  obtain ⟨-, hrel⟩ := quadraticSeq_invariant (b := b) (x₀ := x₀) hA hH₀ n hφ
  -- `g_n` is orthogonal to all the steps, so it vanishes.
  have hgn : dotProductBilin 𝕜 𝕜 (A *ᵥ (p n).1 - b) = 0 :=
    LinearMap.ext_on_range hspan fun j ↦ by
      rw [dotProductBilin_apply_apply, LinearMap.zero_apply]
      exact (hrel j j.isLt).2
  refine ⟨⟨n, le_rfl, (hmin _).2 (dotProduct_eq_zero_iff.1 fun w ↦ by
    simpa using LinearMap.congr_fun hgn w)⟩, fun _ ↦ ?_⟩
  -- `H_n A` fixes all the steps, so it is the identity.
  have hHA : ((p n).2 * A).mulVecLin = (1 : Matrix ι ι 𝕜).mulVecLin :=
    LinearMap.ext_on_range hspan fun j ↦ by
      rw [mulVecLin_apply, mulVecLin_apply, one_mulVec, ← mulVec_mulVec]
      exact (hrel j j.isLt).1
  exact (inv_eq_left_inv (ext_iff_mulVec.2 (LinearMap.congr_fun hHA))).symm

end Matrix
