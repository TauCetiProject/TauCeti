/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# The restricted isometry property

A matrix `A` acting on `EuclideanSpace ℝ ι` has the restricted isometry property of order `s`
with constant `δ` when `(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`, that is,
every `x` with `hammingNorm (WithLp.ofLp x) ≤ s` (Foucart–Rauhut, Def 6.1).

## Main definitions

* `Matrix.HasRIP A s δ`: `(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`.

## Main results

* `Matrix.HasRIP.mono`: the restricted isometry property passes to smaller orders and larger
  constants.
* `Matrix.toEuclideanLin_injOn_of_forall_mul_norm_sq_le`: a positive lower bound
  `c ‖x‖² ≤ ‖A x‖²` on `2s`-sparse vectors makes `A` injective on `s`-sparse vectors.
* `Matrix.HasRIP.injOn`: with a constant `δ < 1` at order `2s`, the matrix is injective on
  `s`-sparse vectors (Foucart–Rauhut, Thm 2.13).
* `Matrix.HasRIP.nonneg`: a restricted isometry constant of positive order is nonnegative.
* `Matrix.HasRIP.abs_inner_le`: restricted orthogonality, `|⟪A x, A y⟫| ≤ δ ‖x‖ ‖y‖` for
  `s`-sparse `x`, `y` with disjoint supports under the restricted isometry property of order
  `2s` (Foucart–Rauhut, Prop 6.3).
* `Matrix.HasRIP.one_sub_mul_norm_le`: if `u + ∑ₖ wₖ` is in the kernel, with `u` and the `wₖ`
  `s`-sparse and `u` disjoint from every `wₖ`, then `(1 - δ) ‖u‖ ≤ δ ∑ₖ ‖wₖ‖`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 2.13 (p. 49), Def 6.1 (p. 133) and Prop 6.3 (p. 135).

The definition is adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Nonparametric/Basic.lean`. The proof of `Matrix.HasRIP.abs_inner_le` is adapted from
`abs_inner_apply_le_of_hasRestrictedIsometry` in `CKSD/Nonparametric/SparseRecovery/Basic.lean`,
and `Matrix.HasRIP.one_sub_mul_norm_le` isolates a step of the proof of
`hasNullspaceProperty_of_hasRestrictedIsometry` in
`CKSD/Nonparametric/SparseRecovery/Nullspace.lean`; the other proofs are new.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- The matrix `A` has the restricted isometry property of order `s` with constant `δ`:
`(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`. The constant is a parameter, not
the least admissible constant. -/
def HasRIP (A : Matrix m ι ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ s →
    (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 ∧ ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2

/-- The restricted isometry property is the two-sided bound on every `s`-sparse vector. -/
theorem hasRIP_def (A : Matrix m ι ℝ) (s : ℕ) (δ : ℝ) :
    A.HasRIP s δ ↔ ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ s →
      (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 ∧
        ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- A matrix with a lower bound `c ‖x‖² ≤ ‖A x‖²`, `c > 0`, on every `2s`-sparse vector is
injective on `s`-sparse vectors. -/
theorem toEuclideanLin_injOn_of_forall_mul_norm_sq_le (A : Matrix m ι ℝ) {s : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hA : ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ 2 * s →
      c * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2) :
    Set.InjOn (toEuclideanLin A) {x | hammingNorm (WithLp.ofLp x) ≤ s} := by
  intro x hx y hy hxy
  have hsparse : hammingNorm (WithLp.ofLp (x - y)) ≤ 2 * s := by
    rw [WithLp.ofLp_sub, two_mul]
    exact (TauCeti.hammingNorm_sub_le _ _).trans (add_le_add hx hy)
  have h := hA _ hsparse
  rw [map_sub, hxy, sub_self, norm_zero] at h
  have hsq : ‖x - y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x - y‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))

namespace HasRIP

variable {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}

/-- The lower restricted isometry bound `(1 - δ)‖x‖² ≤ ‖A x‖²` on an `s`-sparse vector. -/
theorem le_norm_sq (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 :=
  (hA x hx).1

/-- The upper restricted isometry bound `‖A x‖² ≤ (1 + δ)‖x‖²` on an `s`-sparse vector. -/
theorem norm_sq_le (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 :=
  (hA x hx).2

/-- The restricted isometry property passes to smaller orders and larger constants. -/
theorem mono (hA : A.HasRIP s δ) {s' : ℕ} {δ' : ℝ} (hs : s' ≤ s) (hδ : δ ≤ δ') :
    A.HasRIP s' δ' := by
  intro x hx
  have h := hA x (hx.trans hs)
  constructor <;> nlinarith [h.1, h.2, sq_nonneg ‖x‖]

/-- A matrix with the restricted isometry property of order `2s` and constant `δ < 1` is
injective on `s`-sparse vectors. -/
theorem injOn (hA : A.HasRIP (2 * s) δ) (hδ : δ < 1) :
    Set.InjOn (toEuclideanLin A) {x | hammingNorm (WithLp.ofLp x) ≤ s} :=
  A.toEuclideanLin_injOn_of_forall_mul_norm_sq_le (sub_pos.2 hδ) fun _ hx ↦ hA.le_norm_sq hx

/-- A restricted isometry constant of positive order is nonnegative. -/
theorem nonneg [Nonempty ι] (hA : A.HasRIP s δ) (hs : 1 ≤ s) : 0 ≤ δ := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hx : hammingNorm (WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) ≤ s := by
    refine le_trans ?_ hs
    rw [hammingNorm]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_singleton j).le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra h
    exact hi (by simp [Ne.symm (Finset.mem_singleton.not.1 h)])
  have h := hA _ hx
  simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at h
  linarith [h.1, h.2]

/-- **Restricted orthogonality.** If `A` has the restricted isometry property of order `2 s` with
constant `δ`, then `|⟪A x, A y⟫| ≤ δ ‖x‖ ‖y‖` for `s`-sparse `x` and `y` with disjoint
supports. -/
theorem abs_inner_le (hA : A.HasRIP (2 * s) δ) {x y : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) (hy : hammingNorm (WithLp.ofLp y) ≤ s)
    (hxy : ∀ j, x j = 0 ∨ y j = 0) :
    |⟪toEuclideanLin A x, toEuclideanLin A y⟫| ≤ δ * ‖x‖ * ‖y‖ := by
  have hinner : ⟪x, y⟫ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hxy j with h | h <;> simp [h]
  have hsp (a b : ℝ) : hammingNorm (WithLp.ofLp (a • x + b • y)) ≤ 2 * s := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, two_mul]
    exact (TauCeti.hammingNorm_add_le _ _).trans (add_le_add
      (hammingNorm_smul_le_hammingNorm.trans hx) (hammingNorm_smul_le_hammingNorm.trans hy))
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx0
  · rw [eq_comm, norm_eq_zero] at hx0; simp [hx0]
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0
  · rw [eq_comm, norm_eq_zero] at hy0; simp [hy0]
  set α := Real.sqrt ‖x‖
  set β := Real.sqrt ‖y‖
  have hα : 0 < α := Real.sqrt_pos.mpr hx0
  have hβ : 0 < β := Real.sqrt_pos.mpr hy0
  have hα2 : α ^ 2 = ‖x‖ := Real.sq_sqrt hx0.le
  have hβ2 : β ^ 2 = ‖y‖ := Real.sq_sqrt hy0.le
  set a := β / α
  set b := α / β
  have hab : a * b = 1 := by
    simp only [a, b]; field_simp
  have h1 := (hA (a • x + b • y) (hsp a b)).2
  have h2 := (hA (a • x + (-b) • y) (hsp a (-b))).1
  have h3 := (hA (a • x + b • y) (hsp a b)).1
  have h4 := (hA (a • x + (-b) • y) (hsp a (-b))).2
  simp only [map_add, map_smul, norm_add_sq_real, inner_smul_left, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hinner, RCLike.conj_to_real] at h1 h2 h3 h4
  have ha2 : a ^ 2 * ‖x‖ ^ 2 = ‖x‖ * ‖y‖ := by
    simp only [a]; rw [div_pow, hβ2, ← hα2]; field_simp
  have hb2 : b ^ 2 * ‖y‖ ^ 2 = ‖x‖ * ‖y‖ := by
    simp only [b]; rw [div_pow, hα2, ← hβ2]; field_simp
  have e : a * (b * ⟪toEuclideanLin A x, toEuclideanLin A y⟫) =
      ⟪toEuclideanLin A x, toEuclideanLin A y⟫ := by rw [← mul_assoc, hab, one_mul]
  have key : 4 * ⟪toEuclideanLin A x, toEuclideanLin A y⟫ ≤
      2 * δ * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) := by
    nlinarith
  have key' : -(4 * ⟪toEuclideanLin A x, toEuclideanLin A y⟫) ≤
      2 * δ * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) := by
    nlinarith
  rw [ha2, hb2] at key key'
  rw [abs_le]
  constructor <;> nlinarith

/-- **The restricted isometry step of the block argument.** Let `A` have the restricted isometry
property of order `2 s` with constant `δ`, and let `u + ∑_{k ∈ K} w k` lie in the kernel of
`A`, where `u` and every `w k` are `s`-sparse and `u` has support disjoint from every `w k`.
Then `(1 - δ) ‖u‖ ≤ δ ∑_{k ∈ K} ‖w k‖`. -/
theorem one_sub_mul_norm_le {κ : Type*} (hA : A.HasRIP (2 * s) δ)
    {u : EuclideanSpace ℝ ι} {w : κ → EuclideanSpace ℝ ι} {K : Finset κ}
    (hu : hammingNorm (WithLp.ofLp u) ≤ s) (hw : ∀ k ∈ K, hammingNorm (WithLp.ofLp (w k)) ≤ s)
    (huw : ∀ k ∈ K, ∀ j, u j = 0 ∨ w k j = 0)
    (h0 : toEuclideanLin A (u + ∑ k ∈ K, w k) = 0) :
    (1 - δ) * ‖u‖ ≤ δ * ∑ k ∈ K, ‖w k‖ := by
  -- `δ ‖w k‖ ≥ 0`: a nonzero `s`-sparse vector forces `δ ≥ 0`.
  have hX : 0 ≤ δ * ∑ k ∈ K, ‖w k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have h := hA (w k) ((hw k hk).trans (by omega))
    rcases (norm_nonneg (w k)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
    · nlinarith [h.1, h.2, mul_pos h0 h0]
  -- `0 = ⟪A u, A (u + ∑ w k)⟫ ≥ ‖A u‖² - δ ‖u‖ ∑ ‖w k‖`.
  have hinner : 0 = ‖toEuclideanLin A u‖ ^ 2 +
      ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sum, ← inner_add_right, ← map_sum, ← map_add, h0,
      inner_zero_right]
  have hb : ∑ k ∈ K, -(δ * ‖u‖ * ‖w k‖) ≤
      ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ :=
    Finset.sum_le_sum fun k hk ↦ (abs_le.1 (hA.abs_inner_le hu (hw k hk) (huw k hk))).1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hb
  have hlow := hA.le_norm_sq (hu.trans (by omega))
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hX
  · nlinarith

end HasRIP

end Matrix
