/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.NewtonSchulz
public import TauCeti.Analysis.Optimization.SmoothOnOpBall
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Skew descent with one Newton–Schulz step

At a matrix `Y`, form the skew part `S` of `gradf Y * Yᵀ`. Take a step along `-S * Y` and
apply just one cubic Newton–Schulz correction. The resulting columns need not be orthonormal.

* For any bounded field, the iteration stays in the operator-norm unit ball and the
  Frobenius norm of the Gram defect stays at most `4 * (η * G) ^ 4` for `0 ≤ η * G ≤ 1/2`
  and nonnegative step size.
* For a smooth objective, charge the defect to the potential
  `f Y + (L + G) * ‖1 - Yᵀ * Y‖`. One step decreases this potential by at least
  `η / 2 * ‖S‖ ^ 2` when `η > 0` and `3 * η * (L + G) ≤ 1`.
  Summing gives a bound on the squared skew norms that is independent of the horizon.

## References

* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel
  manifold with one Newton–Schulz iteration*, arXiv:2608.22774 (iteration).
-/

public section

open Matrix TauCeti Finset
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

namespace Matrix

/-- The skew generator associated with the gradient `G` at `Y`. -/
noncomputable def stiefelSkew (Y G : Matrix m n ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (G * Yᵀ - (G * Yᵀ)ᵀ)

omit [Fintype m] in
/-- Formula for the skew generator. -/
theorem stiefelSkew_def (Y G : Matrix m n ℝ) :
    Y.stiefelSkew G = (1 / 2 : ℝ) • (G * Yᵀ - (G * Yᵀ)ᵀ) := (rfl)

omit [Fintype m] in
/-- The generator is skew-symmetric even away from the Stiefel manifold. -/
@[simp]
theorem transpose_stiefelSkew (Y G : Matrix m n ℝ) :
    (Y.stiefelSkew G)ᵀ = -Y.stiefelSkew G := by
  rw [stiefelSkew_def, transpose_smul, transpose_sub, transpose_transpose,
    ← neg_sub, smul_neg]

/-- The skew generator gives a tangent direction at every matrix. -/
theorem transpose_mul_stiefelSkew_mul_add (Y G : Matrix m n ℝ) (a : ℝ) :
    Yᵀ * (a • (Y.stiefelSkew G * Y)) + (a • (Y.stiefelSkew G * Y))ᵀ * Y = 0 := by
  rw [Matrix.mul_smul, transpose_smul, transpose_mul, transpose_stiefelSkew,
    Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, smul_neg,
    add_neg_cancel]

/-- The linear term along the skew direction is the squared norm of its generator. -/
theorem frobenius_inner_stiefelSkew_mul (Y G : Matrix m n ℝ) :
    ⟪G, Y.stiefelSkew G * Y⟫_ℝ = ‖Y.stiefelSkew G‖ ^ 2 := by
  have h := frobenius_norm_half_smul_sub_conjTranspose_sq (G * Yᵀ)
  rw [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] at h
  rw [← frobenius_inner_mul_conjTranspose_left, conjTranspose_eq_transpose_of_trivial,
    stiefelSkew_def, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, h]
  ring

variable [DecidableEq n] {Y : Matrix m n ℝ}

/-- A contraction on the left does not increase the Frobenius norm. -/
theorem frobenius_norm_mul_le_of_mem_opUnitBall (hY : Y ∈ opUnitBall m n)
    (X : Matrix n p ℝ) : ‖Y * X‖ ≤ ‖X‖ := by
  have hy := mem_opUnitBall.mp hY
  have hs : ‖(toEuclideanLin Y).toContinuousLinearMap‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h : ((1 : Matrix n n ℝ)ᴴ * 1 - Yᴴ * Y).PosSemidef := by
    simpa using (norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef
      (by norm_num)).mp hs
  simpa using frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub X h

/-- A contraction on the right does not increase the Frobenius norm. -/
theorem frobenius_norm_mul_le_of_mem_opUnitBall_right (hY : Y ∈ opUnitBall m n)
    (X : Matrix p m ℝ) : ‖X * Y‖ ≤ ‖X‖ := by
  classical
  have ht : Yᵀ ∈ opUnitBall n m := by
    rw [mem_opUnitBall, norm_toContinuousLinearMap_toEuclideanLin, l2_opNorm_transpose,
      ← norm_toContinuousLinearMap_toEuclideanLin]
    exact mem_opUnitBall.mp hY
  simpa only [← transpose_mul, frobenius_norm_transpose] using
    frobenius_norm_mul_le_of_mem_opUnitBall ht Xᵀ

/-- The skew generator on the operator-norm unit ball is bounded by the gradient. -/
theorem frobenius_norm_stiefelSkew_le (hY : Y ∈ opUnitBall m n) (G : Matrix m n ℝ) :
    ‖Y.stiefelSkew G‖ ≤ ‖G‖ := by
  have h : ‖Y.stiefelSkew G‖ ^ 2 ≤ ‖G‖ * ‖Y.stiefelSkew G‖ := by
    rw [← frobenius_inner_stiefelSkew_mul]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (frobenius_norm_mul_le_of_mem_opUnitBall_right hY _) (norm_nonneg _))
  nlinarith [norm_nonneg G]

/-- The cubic correction is controlled by the original defect and the squared step length. -/
theorem frobenius_norm_newtonSchulz_add_sub_sub_le {Z : Matrix m n ℝ}
    (hYZ : Yᵀ * Z + Zᵀ * Y = 0) (hY : Y ∈ opUnitBall m n) (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖newtonSchulz (Y + Z) - Y - Z‖ ≤ 3 / 4 * (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) := by
  let E := 1 - (Y + Z)ᵀ * (Y + Z)
  have hE : ‖E‖ ≤ ‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2 := by
    dsimp [E]
    rw [Y.transpose_add_mul_self_eq_add_of_tangent hYZ, ← sub_sub, sq]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    simpa only [frobenius_norm_transpose] using frobenius_norm_mul Zᵀ Z
  have hb : ‖(Y + Z) * E‖ ≤ 3 / 2 * ‖E‖ := by
    rw [Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h := add_le_add (frobenius_norm_mul_le_of_mem_opUnitBall hY E)
      (frobenius_norm_mul Z E)
    linarith [mul_le_mul_of_nonneg_right hZ (norm_nonneg E)]
  rw [newtonSchulz_eq_add_half_defect, ← sub_add_eq_sub_sub, add_sub_cancel_left,
    norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg (by norm_num)]
  change (2 : ℝ)⁻¹ * ‖(Y + Z) * E‖ ≤ _
  linarith

end Matrix

namespace TauCeti

variable [DecidableEq n]

/-- Skew descent with one cubic Newton–Schulz correction per step. -/
noncomputable def skewDescentSeq (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ)
    (Y₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  Nat.rec Y₀ (fun _ Y => newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y))) k

variable (g : Matrix m n ℝ → Matrix m n ℝ) (η : ℝ) (Y₀ : Matrix m n ℝ)

@[simp]
theorem skewDescentSeq_zero : skewDescentSeq g η Y₀ 0 = Y₀ := (rfl)

/-- The step from the current iterate. -/
theorem skewDescentSeq_succ (k : ℕ) :
    skewDescentSeq g η Y₀ (k + 1) =
      let Y := skewDescentSeq g η Y₀ k
      newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y)) := (rfl)

variable {g η Y₀} {G L : ℝ} {Y : Matrix m n ℝ}

private theorem norm_skew_step_le (hY : Y ∈ opUnitBall m n) (hη : 0 ≤ η) :
    ‖(-η) • (Y.stiefelSkew (g Y) * Y)‖ ≤ η * ‖Y.stiefelSkew (g Y)‖ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_of_mem_opUnitBall_right hY _) hη

private theorem mem_and_defect_of_step {Z : Matrix m n ℝ} (hY : Y ∈ opUnitBall m n)
    (hYZ : Yᵀ * Z + Zᵀ * Y = 0) (hZ : ‖Z‖ ≤ 1 / 2) :
    newtonSchulz (Y + Z) ∈ opUnitBall m n ∧
      ‖1 - (newtonSchulz (Y + Z))ᵀ * newtonSchulz (Y + Z)‖ ≤
        (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) ^ 2 := by
  have hop := mem_opUnitBall.mp (mem_opUnitBall_of_frobenius_norm_le_one
    (hZ.trans (by norm_num)))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hop 2
  exact ⟨mem_opUnitBall.mpr (opNorm_newtonSchulz_add_le_one_of_tangent hYZ
    (mem_opUnitBall.mp hY) (by linarith)),
    frobenius_norm_one_sub_transpose_newtonSchulz_add_mul_self_le_of_tangent hYZ
      (mem_opUnitBall.mp hY) (by linarith)⟩

/-- **Feasibility of the iterates.** No objective or smoothness is needed. A uniform bound
on the field on the operator-norm unit ball suffices. -/
theorem skewDescentSeq_mem_and_defect (hg : ∀ X ∈ opUnitBall m n, ‖g X‖ ≤ G)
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
    have hz : ‖Z‖ ≤ η * G := (norm_skew_step_le ih.1 hη).trans
      (mul_le_mul_of_nonneg_left ((frobenius_norm_stiefelSkew_le ih.1 _).trans (hg X ih.1)) hη)
    have h := mem_and_defect_of_step ih.1 (X.transpose_mul_stiefelSkew_mul_add (g X) (-η))
      (hz.trans hs)
    refine ⟨h.1, h.2.trans ?_⟩
    have hs' : (η * G) ^ 2 ≤ 1 / 4 := by
      nlinarith [pow_le_pow_left₀ ((norm_nonneg _).trans hz) hs 2]
    have hb : ‖1 - Xᵀ * X‖ + ‖Z‖ ^ 2 ≤ 2 * (η * G) ^ 2 := by
      have hi : ‖1 - Xᵀ * X‖ ≤ 4 * (η * G) ^ 4 := ih.2
      nlinarith only [hi, pow_le_pow_left₀ (norm_nonneg _) hz 2,
        mul_le_mul_of_nonneg_right hs' (sq_nonneg (η * G))]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)

private theorem defect_budget {d z σ : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 4 * (η * G) ^ 4)
    (hη : 0 ≤ η) (hs : η * G ≤ 1 / 3) (hz : 0 ≤ z) (hzσ : z ≤ η * σ) (hσ : σ ≤ G) :
    z ≤ 1 / 2 ∧ (d + z ^ 2) ^ 2 ≤ (d + z ^ 2) / 4 := by
  have h := hzσ.trans (mul_le_mul_of_nonneg_left hσ hη)
  have hb := pow_le_pow_left₀ (hz.trans h) hs 4
  have hc := pow_le_pow_left₀ hz (h.trans hs) 2
  have hu : d + z ^ 2 ≤ 1 / 4 := by linarith only [hd', hb, hc]
  exact ⟨by linarith [h], by
    linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ d + z ^ 2)]⟩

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

/-- **One-step potential decrease.** The current Gram defect pays for the next
Newton–Schulz correction, so the objective itself need not decrease at every step. -/
theorem skew_step_potential_le (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (hY : Y ∈ opUnitBall m n)
    (hd : ‖1 - Yᵀ * Y‖ ≤ 4 * (η * G) ^ 4) :
    let Y' := newtonSchulz (Y + (-η) • (Y.stiefelSkew (g Y) * Y))
    f Y' + (L + G) * ‖1 - Y'ᵀ * Y'‖ + η / 2 * ‖Y.stiefelSkew (g Y)‖ ^ 2 ≤
      f Y + (L + G) * ‖1 - Yᵀ * Y‖ := by
  intro Y'
  by_cases hL : 0 ≤ L
  · let Z := (-η) • (Y.stiefelSkew (g Y) * Y)
    have hstep := norm_skew_step_le (g := g) hY hη
    have hs' : η * G ≤ 1 / 3 := by linarith [mul_nonneg hη hL]
    obtain ⟨hz, hu⟩ := defect_budget (norm_nonneg _) hd hη hs' (norm_nonneg Z) hstep
      ((frobenius_norm_stiefelSkew_le hY _).trans (hf.norm_le Y hY))
    have ht := Y.transpose_mul_stiefelSkew_mul_add (g Y) (-η)
    obtain ⟨hy', hd'⟩ := mem_and_defect_of_step hY ht hz
    have hc := frobenius_norm_newtonSchulz_add_sub_sub_le ht hY hz
    have hmove : ‖Y' - Y‖ ≤ ‖Z‖ + ‖Y' - Y - Z‖ := by
      simpa only [add_sub_cancel] using norm_add_le Z (Y' - Y - Z)
    have hx := potential_arithmetic (norm_nonneg _) (norm_nonneg Z) (norm_nonneg _)
      (norm_nonneg _) hL hf.bound_nonneg hη hs hstep hmove hc hd' hu
    have h := hf.le_add_trace_add_add hY hy' Z
    rw [← frobenius_real_inner_eq_trace_transpose_mul, real_inner_smul_right,
      frobenius_inner_stiefelSkew_mul] at h
    dsimp only [Y', Z] at *
    linarith only [h, hx]
  · have hzero (X : Matrix m n ℝ) : X = 0 := by
      by_contra h
      exact hL (hf.lipschitz_nonneg h)
    rw [hzero Y', hzero Y, hzero (g 0)]
    simp [stiefelSkew_def]

/-- The step-size condition for descent implies feasibility for all iterates. -/
theorem skewDescentSeq_mem_and_defect (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (h₀ : Y₀ᵀ * Y₀ = 1) (k : ℕ) :
    skewDescentSeq g η Y₀ k ∈ opUnitBall m n ∧
      ‖1 - (skewDescentSeq g η Y₀ k)ᵀ * skewDescentSeq g η Y₀ k‖ ≤ 4 * (η * G) ^ 4 := by
  rcases eq_or_ne (skewDescentSeq g η Y₀ k) Y₀ with he | he
  · rw [he, h₀, sub_self, norm_zero]
    exact ⟨mem_opUnitBall_of_transpose_mul_self_eq_one h₀, by positivity⟩
  have hL := hf.lipschitz_nonneg (sub_ne_zero.mpr he)
  exact TauCeti.skewDescentSeq_mem_and_defect hf.norm_le hη
    (by linarith [mul_nonneg hη hL]) h₀ k

/-- **Rate of skew descent.** Even though the iterates need not lie on the manifold,
the total squared skew norm is bounded in terms of the actual objective drop. -/
theorem mul_sum_sq_norm_stiefelSkew_le (hf : SmoothOnOpBall f g L G) (hη : 0 ≤ η)
    (hs : η * (3 * (L + G)) ≤ 1) (h₀ : Y₀ᵀ * Y₀ = 1) (K : ℕ) :
    η / 2 * ∑ k ∈ range K,
      ‖(skewDescentSeq g η Y₀ k).stiefelSkew (g (skewDescentSeq g η Y₀ k))‖ ^ 2 ≤
      f Y₀ - f (skewDescentSeq g η Y₀ K) := by
  let X := skewDescentSeq g η Y₀
  let F (k : ℕ) := f (X k) + (L + G) * ‖1 - (X k)ᵀ * X k‖
  have hstep (k : ℕ) : η / 2 * ‖(X k).stiefelSkew (g (X k))‖ ^ 2 ≤ F k - F (k + 1) := by
    obtain ⟨hy, hd⟩ := hf.skewDescentSeq_mem_and_defect hη hs h₀ k
    rw [le_sub_iff_add_le, add_comm]
    exact hf.skew_step_potential_le hη hs hy hd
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
