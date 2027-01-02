/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.NewtonSchulz
public import TauCeti.Analysis.Matrix.Stiefel.Skew.Basic
public import TauCeti.Analysis.Optimization.SmoothOnOpBall

/-!
# Skew descent with one Newton–Schulz step

At a matrix `Y`, form the skew part `S` of `gradf Y * Yᵀ`. Take a step along `-S * Y` and
apply one cubic Newton–Schulz correction. Start from `Y₀ᵀ * Y₀ = 1`. Subsequent iterates
need not have orthonormal columns.

* For any bounded field, the iteration stays in the operator-norm unit ball and the
  Frobenius norm of the Gram defect stays at most `4 * (η * G) ^ 4` for `0 ≤ η * G ≤ 1/2`
  and nonnegative step size.
* For a smooth objective on the operator-norm unit ball, use the potential
  `f Y + (L + G) * ‖1 - Yᵀ * Y‖`. At any `Y` in the ball with `‖1 - Yᵀ * Y‖ ≤ 1 / 8`,
  one step decreases this potential by at least `η / 2 * ‖S‖ ^ 2` when `0 ≤ η` and
  `3 * η * (L + G) ≤ 1`. Starting from orthonormal columns, the sum of these decreases
  is bounded by `f Y₀ - f Y_K`. A uniform lower bound on the objective over the ball
  makes the resulting bound independent of the horizon.

## References

* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel
  manifold with one Newton–Schulz iteration*, arXiv:2608.22774 (iteration).
-/

public section

open Matrix TauCeti Finset
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

namespace TauCeti

variable [DecidableEq n]

/-- Starting from `Y₀`, take steps of size `η` along the skew direction of the field `g`.
The update is `Y_{k+1} = Ψ (Y_k - η S_k Y_k)`, where `S_k = Y_k.stiefelSkew (g Y_k)`
and `Ψ` is the cubic correction `Matrix.newtonSchulz`. -/
noncomputable def skewDescentSeq (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ)
    (Y₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  (fun Y : Matrix m n ℝ => newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y)))^[k] Y₀

variable (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ) (Y₀ : Matrix m n ℝ)

@[simp]
theorem skewDescentSeq_zero : skewDescentSeq g η Y₀ 0 = Y₀ := (rfl)

/-- The step from the current iterate. -/
theorem skewDescentSeq_succ (k : ℕ) :
    skewDescentSeq g η Y₀ (k + 1) =
      let Y := skewDescentSeq g η Y₀ k
      newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y)) := (rfl)

variable {g η Y₀} {G L : ℝ} {Y : Matrix m n ℝ}

private theorem skew_step_bounds (hY : Y ∈ opUnitBall m n) (hη : 0 ≤ η)
    (hg : ‖g Y‖ ≤ G) (hs : η * G ≤ 1 / 2) :
    let Z := (-η) • (Y.stiefelSkew (g Y) * Y)
    let Y' := newtonSchulz (Y + Z)
    ‖Z‖ ≤ η * ‖Y.stiefelSkew (g Y)‖ ∧ ‖Z‖ ≤ η * G ∧
      ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 ≤ 1 ∧ Y' ∈ opUnitBall m n ∧
      ‖1 - Y'ᵀ * Y'‖ ≤ (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) ^ 2 := by
  intro Z Y'
  have hstep : ‖Z‖ ≤ η * ‖Y.stiefelSkew (g Y)‖ := by
    unfold Z
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_of_mem_opUnitBall_right hY _) hη
  have hz : ‖Z‖ ≤ η * G := hstep.trans
    (mul_le_mul_of_nonneg_left ((frobenius_norm_stiefelSkew_le hY _).trans hg) hη)
  have hop := mem_opUnitBall.mp (mem_opUnitBall_of_frobenius_norm_le_one
    (hz.trans (hs.trans (by norm_num))))
  have hz' : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
  have ht := Y.transpose_mul_smul_stiefelSkew_mul_add_transpose_mul_eq_zero (g Y) (-η)
  have hy := mem_opUnitBall.mp hY
  exact ⟨hstep, hz, hz', mem_opUnitBall.mpr
    (opNorm_newtonSchulz_add_le_one_of_tangent ht hy (hz'.trans (by norm_num))),
    frobenius_norm_one_sub_transpose_newtonSchulz_add_mul_self_le_of_tangent
      ht hy (hz'.trans (by norm_num))⟩

/-- Start with orthonormal columns and a field bounded by `G` on the operator-norm unit
ball. If `0 ≤ η` and `η * G ≤ 1 / 2`, every iterate lies in that ball and its Gram defect
satisfies `‖1 - Yₖᵀ * Yₖ‖ ≤ 4 * (η * G) ^ 4` in Frobenius norm. The columns need not
remain orthonormal. -/
theorem skewDescentSeq_mem_opUnitBall_and_defect_le (hg : ∀ X ∈ opUnitBall m n, ‖g X‖ ≤ G)
    (hη : 0 ≤ η) (hs : η * G ≤ 1 / 2) (h₀ : Y₀ᵀ * Y₀ = 1) (k : ℕ) :
    skewDescentSeq g η Y₀ k ∈ opUnitBall m n ∧
      ‖1 - (skewDescentSeq g η Y₀ k)ᵀ * skewDescentSeq g η Y₀ k‖ ≤ 4 * (η * G) ^ 4 := by
  induction k with
  | zero =>
    rw [skewDescentSeq_zero, h₀, sub_self, norm_zero]
    exact ⟨mem_opUnitBall_of_transpose_mul_self_eq_one h₀, by positivity⟩
  | succ k ih =>
    let X := skewDescentSeq g η Y₀ k
    let Z := (-η) • (X.stiefelSkew (g X) * X)
    obtain ⟨_, hz, _, hx', hdef⟩ := skew_step_bounds (g := g) ih.1 hη (hg X ih.1) hs
    rw [skewDescentSeq_succ]
    refine ⟨hx', hdef.trans ?_⟩
    have hs' : (η * G) ^ 2 ≤ 1 / 4 := by
      nlinarith [pow_le_pow_left₀ ((norm_nonneg _).trans hz) hs 2]
    have hb : ‖1 - Xᵀ * X‖ + ‖Z‖ ^ 2 ≤ 2 * (η * G) ^ 2 := by
      have hi : ‖1 - Xᵀ * X‖ ≤ 4 * (η * G) ^ 4 := ih.2
      nlinarith only [hi, pow_le_pow_left₀ (norm_nonneg _) hz 2,
        mul_le_mul_of_nonneg_right hs' (sq_nonneg (η * G))]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)

private theorem defect_budget {d z : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 8)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) :
    (d + z ^ 2) ^ 2 ≤ (d + z ^ 2) / 4 := by
  have hu : d + z ^ 2 ≤ 1 / 4 := by
    linarith only [hd', pow_le_pow_left₀ hz hz' 2]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ d + z ^ 2)]

private theorem potential_arithmetic {d d' z b a σ : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hL : 0 ≤ L) (hG : 0 ≤ G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (hstep : z ≤ η * σ) (hmove : a ≤ z + b)
    (hc : b ≤ 3 / 4 * (d + z ^ 2)) (hnext : d' ≤ (d + z ^ 2) ^ 2)
    (hu : (d + z ^ 2) ^ 2 ≤ (d + z ^ 2) / 4) :
    L / 2 * a ^ 2 + G * b + (L + G) * d' ≤ (L + G) * d + η / 2 * σ ^ 2 := by
  have hb' : b ≤ d + z ^ 2 := by linarith only [hd, hc, sq_nonneg z]
  have hb2 := (pow_le_pow_left₀ hb hb' 2).trans hu
  have ha2 : a ^ 2 ≤ 2 * z ^ 2 + (d + z ^ 2) / 2 := by
    linarith only [hb2, pow_le_pow_left₀ ha hmove 2, sq_nonneg (z - b)]
  have hcost : 3 / 2 * (L + G) * z ^ 2 ≤ η / 2 * σ ^ 2 := by
    calc
      _ ≤ 3 / 2 * (L + G) * (η * σ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hstep 2) (by positivity)
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ η * σ ^ 2)]
  linarith only [hcost, mul_le_mul_of_nonneg_left ha2 hL, mul_le_mul_of_nonneg_left hc hG,
    mul_le_mul_of_nonneg_left (hnext.trans hu) (add_nonneg hL hG),
    mul_nonneg hL hd, mul_nonneg hG (sq_nonneg z)]

namespace SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ}

/-- **One-step potential decrease.** At a point of the operator-norm unit ball with
Frobenius Gram defect at most `1 / 8`, suppose `0 ≤ η` and `3 * η * (L + G) ≤ 1`.
One step decreases `f Y + (L + G) * ‖1 - Yᵀ * Y‖` by at least `η / 2 * ‖S‖ ^ 2`,
where `S = Y.stiefelSkew (g Y)`. -/
theorem skew_step_potential_le (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (hY : Y ∈ opUnitBall m n)
    (hd : ‖1 - Yᵀ * Y‖ ≤ 1 / 8) :
    let Y' := newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y))
    f Y' + (L + G) * ‖1 - Y'ᵀ * Y'‖ + η / 2 * ‖Y.stiefelSkew (g Y)‖ ^ 2 ≤
      f Y + (L + G) * ‖1 - Yᵀ * Y‖ := by
  intro Y'
  by_cases hL : 0 ≤ L
  · let Z := (-η) • (Y.stiefelSkew (g Y) * Y)
    have hs' : η * G ≤ 1 / 3 := by linarith [mul_nonneg hη hL]
    obtain ⟨hstep, hz, hz', hy', hd'⟩ :=
      skew_step_bounds (g := g) hY hη (hf.norm_le Y hY) (hs'.trans (by norm_num))
    have hu := defect_budget (norm_nonneg _) hd (norm_nonneg Z) (hz.trans hs')
    have ht := Y.transpose_mul_smul_stiefelSkew_mul_add_transpose_mul_eq_zero (g Y) (-η)
    have hc := frobenius_norm_newtonSchulz_add_sub_sub_le_of_tangent ht hY
      (hz'.trans (by norm_num))
    have hmove : ‖Y' - Y‖ ≤ ‖Z‖ + ‖Y' - Y - Z‖ := by
      simpa only [add_sub_cancel] using norm_add_le Z (Y' - Y - Z)
    have hx := potential_arithmetic (norm_nonneg _) (norm_nonneg Z) (norm_nonneg _)
      (norm_nonneg _) hL hf.bound_nonneg hη hs hstep hmove hc hd' hu
    have h := hf.le_add_trace_add_add hY hy' Z
    rw [← frobenius_real_inner_eq_trace_transpose_mul, real_inner_smul_right,
      frobenius_real_inner_stiefelSkew_mul] at h
    dsimp only [Y', Z] at *
    linarith only [h, hx]
  · have hzero (X : Matrix m n ℝ) : X = 0 := by
      by_contra h
      exact hL (hf.lipschitz_nonneg h)
    rw [hzero Y', hzero Y, hzero (g 0)]
    simp [stiefelSkew_def]

/-- Starting with orthonormal columns, if `0 ≤ η` and `3 * η * (L + G) ≤ 1`, every iterate
lies in the operator-norm unit ball with `‖1 - Yₖᵀ * Yₖ‖ ≤ 4 * (η * G) ^ 4` in Frobenius norm.
The columns need not remain orthonormal. -/
theorem skewDescentSeq_mem_opUnitBall_and_defect_le (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (h₀ : Y₀ᵀ * Y₀ = 1) (k : ℕ) :
    skewDescentSeq g η Y₀ k ∈ opUnitBall m n ∧
      ‖1 - (skewDescentSeq g η Y₀ k)ᵀ * skewDescentSeq g η Y₀ k‖ ≤ 4 * (η * G) ^ 4 := by
  rcases eq_or_ne (skewDescentSeq g η Y₀ k) Y₀ with he | he
  · rw [he, h₀, sub_self, norm_zero]
    exact ⟨mem_opUnitBall_of_transpose_mul_self_eq_one h₀, by positivity⟩
  have hL := hf.lipschitz_nonneg (sub_ne_zero.mpr he)
  exact TauCeti.skewDescentSeq_mem_opUnitBall_and_defect_le hf.norm_le hη
    (by linarith [mul_nonneg hη hL]) h₀ k

/-- **Rate of skew descent.** From orthonormal columns, if `0 ≤ η` and `3 * η * (L + G) ≤ 1`,
then `η / 2 * ∑ k < K, ‖S_k‖² ≤ f Y₀ - f Y_K`, where `S_k = Y_k.stiefelSkew (g Y_k)`. -/
theorem mul_sum_sq_norm_stiefelSkew_le (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (h₀ : Y₀ᵀ * Y₀ = 1) (K : ℕ) :
    η / 2 * ∑ k ∈ range K,
      ‖(skewDescentSeq g η Y₀ k).stiefelSkew (g (skewDescentSeq g η Y₀ k))‖ ^ 2 ≤
      f Y₀ - f (skewDescentSeq g η Y₀ K) := by
  let X := skewDescentSeq g η Y₀
  let F (k : ℕ) := f (X k) + (L + G) * ‖1 - (X k)ᵀ * X k‖
  have hstep (k : ℕ) : η / 2 * ‖(X k).stiefelSkew (g (X k))‖ ^ 2 ≤ F k - F (k + 1) := by
    obtain ⟨hy, hd⟩ := hf.skewDescentSeq_mem_opUnitBall_and_defect_le hη hs h₀ k
    rw [le_sub_iff_add_le, add_comm]
    dsimp only [F, X]
    rw [skewDescentSeq_succ]
    apply hf.skew_step_potential_le hη hs hy
    rcases eq_or_ne (skewDescentSeq g η Y₀ k) Y₀ with he | he
    · rw [he, h₀, sub_self, norm_zero]
      norm_num
    have hL := hf.lipschitz_nonneg (sub_ne_zero.mpr he)
    have hG : η * G ≤ 1 / 3 := by linarith only [hs, mul_nonneg hη hL]
    exact hd.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hη hf.bound_nonneg) hG 4) (by norm_num : (0 : ℝ) ≤ 4)).trans
        (by norm_num))
  have hini : F 0 = f Y₀ := by simp [F, X, h₀]
  have hfin : f (X K) ≤ F K := by
    dsimp only [F]
    rcases eq_or_ne (X K) Y₀ with he | he
    · simp [he, h₀]
    exact le_add_of_nonneg_right (mul_nonneg
      (add_nonneg (hf.lipschitz_nonneg (sub_ne_zero.mpr he)) hf.bound_nonneg) (norm_nonneg _))
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun k _ => hstep k)).trans ?_
  rw [sum_range_sub', hini]
  exact sub_le_sub_left hfin _

end SmoothOnOpBall

end TauCeti
