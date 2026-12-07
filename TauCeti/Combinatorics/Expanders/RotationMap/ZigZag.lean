/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

/-!
# The zig-zag product of rotation maps

Let `R : V × P → V × P` be a rotation map whose ports `P` are the vertices of a second rotation
map `S : P × Q → P × Q`. The zig-zag product `TauCeti.zigZag R S` is a rotation map on the
vertices `V × P`, one cloud `{v} × P` for each vertex `v` of `R`, with ports `Q × Q`. Along the
port `(i, j)` it takes a step of `S` inside the cloud along `i`, the step of `R` between clouds
determined by the current position in the cloud, and a second step of `S` inside the new cloud
along `j`; the two arrival ports inside the clouds are returned in reverse order. It is
involutive when `R` and `S` are (`TauCeti.zigZag_involutive`).

Its normalized adjacency matrix factors as `B A B`, where `B = 1 ⊗ₖ normAdj S` acts by
`normAdj S` inside each cloud (`TauCeti.one_kronecker_normAdj_mulVec`) and `A` is the permutation
matrix of `R` on `V × P` (`Equiv.Perm.normAdj_zigZag`). This factorization is the starting point
of the Reingold–Vadhan–Wigderson analysis of the spectral parameter of the product.

The function `TauCeti.zigZagBound`,
`f(a, b) = (1 - b²) a / 2 + √((1 - b²)² a² + 4 b²) / 2`, is the bound of the zig-zag theorem
for the spectral parameter of `zigZag R S` in terms of `a = λ(R)` and `b = λ(S)`. We record that
it is the larger root of `x² = (1 - b²) a x + b²` (`TauCeti.zigZagBound_sq` and
`TauCeti.le_zigZagBound_of_sq_le`), its monotonicity in both variables, its values on the
boundary of the unit square, and the two simpler bounds `f(a, b) ≤ a + b` and
`f(a, b) ≤ 1 - (1 - b²)(1 - a)/2`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), Definition 3.1, §4.1 and
  Theorem 4.3. [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43 (2006), Definition 9.3 and Theorem 9.1.
-/

public section

open scoped BigOperators Matrix Kronecker

namespace TauCeti

variable {V P Q : Type*}

/-- The zig-zag product of `R` (vertices `V`, ports `P`) and `S` (vertices `P`, ports `Q`).
From `(v, k)` along the port `(i, j)`: step from `k` along `i` by `S` to `k'` with arrival
port `i'`, move by `R` from `(v, k')` to `(w, ℓ')`, then step from `ℓ'` along `j` by `S` to `ℓ`
with arrival port `j'`; the result is `((w, ℓ), (j', i'))`. -/
def zigZag (R : V × P → V × P) (S : P × Q → P × Q) :
    (V × P) × (Q × Q) → (V × P) × (Q × Q) :=
  fun x ↦
    let a := S (x.1.2, x.2.1)
    let b := R (x.1.1, a.1)
    let c := S (b.2, x.2.2)
    ((b.1, c.1), (c.2, a.2))

/-- The zig-zag product takes a step of `S` along `i`, a step of `R`, and a step of `S`
along `j`, and returns the arrival ports of the two steps of `S` in reverse order. -/
@[simp] theorem zigZag_apply (R : V × P → V × P) (S : P × Q → P × Q) (v : V) (k : P)
    (i j : Q) :
    zigZag R S ((v, k), (i, j)) =
      let a := S (k, i)
      let b := R (v, a.1)
      let c := S (b.2, j)
      ((b.1, c.1), (c.2, a.2)) := (rfl)

/-- The zig-zag product of two involutive rotation maps is involutive: following the reversed
ports retraces the three steps in the opposite order. -/
theorem zigZag_involutive {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    Function.Involutive (zigZag R S) := by
  rintro ⟨⟨v, k⟩, i, j⟩
  simp only [zigZag_apply, Prod.mk.eta, hR _, hS _]

/-- The function `f(a, b) = (1 - b²) a / 2 + √((1 - b²)² a² + 4 b²) / 2` of the zig-zag
theorem, which bounds the spectral parameter of `zigZag R S` in terms of `a = λ(R)` and
`b = λ(S)`. -/
noncomputable def zigZagBound (a b : ℝ) : ℝ :=
  (1 - b ^ 2) * a / 2 + √((1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2) / 2

/-- The defining formula of `zigZagBound`. -/
theorem zigZagBound_def (a b : ℝ) :
    zigZagBound a b = (1 - b ^ 2) * a / 2 + √((1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2) / 2 := (rfl)

/-- The value `zigZagBound a b` is a root of `x² = (1 - b²) a x + b²`. -/
theorem zigZagBound_sq (a b : ℝ) :
    zigZagBound a b ^ 2 = (1 - b ^ 2) * a * zigZagBound a b + b ^ 2 := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ (1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2)
  rw [zigZagBound_def]
  linear_combination h / 4

/-- Every real `x` with `x² ≤ (1 - b²) a x + b²` is at most `zigZagBound a b`, which is the
larger root of the corresponding quadratic equation. -/
theorem le_zigZagBound_of_sq_le {a b x : ℝ} (h : x ^ 2 ≤ (1 - b ^ 2) * a * x + b ^ 2) :
    x ≤ zigZagBound a b := by
  have hsq : (2 * x - (1 - b ^ 2) * a) ^ 2 ≤ (1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2 := by
    linear_combination 4 * h
  have := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  rw [zigZagBound_def]
  linarith

/-- The value `zigZagBound a b` is nonnegative for all real `a` and `b`. -/
theorem zigZagBound_nonneg (a b : ℝ) : 0 ≤ zigZagBound a b := by
  have h : |(1 - b ^ 2) * a| ≤ √((1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  rw [zigZagBound_def]
  linarith [neg_abs_le ((1 - b ^ 2) * a)]

/-- For `|b| ≤ 1`, the value `zigZagBound a b` is monotone in `a`. -/
theorem zigZagBound_monotone_left {b : ℝ} (hb : |b| ≤ 1) : Monotone fun a ↦ zigZagBound a b := by
  intro a a' haa'
  have hc : 0 ≤ 1 - b ^ 2 := sub_nonneg.mpr (sq_le_one_iff_abs_le_one b |>.mpr hb)
  have hf := zigZagBound_nonneg a b
  refine le_zigZagBound_of_sq_le ?_
  rw [zigZagBound_sq]
  have : (1 - b ^ 2) * a * zigZagBound a b ≤ (1 - b ^ 2) * a' * zigZagBound a b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haa' hc) hf
  linarith

/-- For `|a| ≤ 1`, `zigZagBound a b ≤ 1 - (1 - b²)(1 - a)/2`; no condition on `b` is needed. -/
theorem zigZagBound_le_one_sub {a : ℝ} (b : ℝ) (ha : |a| ≤ 1) :
    zigZagBound a b ≤ 1 - (1 - b ^ 2) * (1 - a) / 2 := by
  have ha2 : a ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one a |>.mpr ha
  have h : √((1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2) ≤ 1 + b ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (1 - b ^ 2)]
  rw [zigZagBound_def]
  linarith

/-- For `|a| ≤ 1` and `|b| ≤ 1`, `zigZagBound a b ≤ 1`. -/
theorem zigZagBound_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : zigZagBound a b ≤ 1 := by
  have hc : 0 ≤ 1 - b ^ 2 := sub_nonneg.mpr (sq_le_one_iff_abs_le_one b |>.mpr hb)
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr (abs_le.mp ha).2
  have := zigZagBound_le_one_sub b ha
  nlinarith [mul_nonneg hc h1a]

/-- For `|a| ≤ 1`, the value `zigZagBound a b` is monotone in `b` on `[0, 1]`. -/
theorem zigZagBound_monotoneOn_right {a : ℝ} (ha : |a| ≤ 1) :
    MonotoneOn (zigZagBound a) (Set.Icc 0 1) := by
  rintro b ⟨hb0, hb1⟩ b' - hbb'
  have hf0 := zigZagBound_nonneg a b
  have hf1 := zigZagBound_le_one ha (abs_le.mpr ⟨by linarith, hb1⟩)
  have hax : a * zigZagBound a b ≤ 1 := by
    nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
  have hsq : b ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ hb0 hbb' 2
  refine le_zigZagBound_of_sq_le ?_
  rw [zigZagBound_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hax)]

/-- For nonnegative `a` and `b`, `zigZagBound a b ≤ a + b`. -/
theorem zigZagBound_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : zigZagBound a b ≤ a + b := by
  have h : √((1 - b ^ 2) ^ 2 * a ^ 2 + 4 * b ^ 2) ≤ (1 + b ^ 2) * a + 2 * b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (by positivity : (0 : ℝ) ≤ 1 + b ^ 2),
      mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  rw [zigZagBound_def]
  linarith

/-- For `b = 0` and `a ≥ 0`, the bound is `a`. -/
@[simp] theorem zigZagBound_zero_right {a : ℝ} (ha : 0 ≤ a) : zigZagBound a 0 = a := by
  rw [zigZagBound_def]
  simp [Real.sqrt_sq ha]

/-- For `a = 0`, the bound is `|b|`. -/
@[simp] theorem zigZagBound_zero_left (b : ℝ) : zigZagBound 0 b = |b| := by
  have h : √(4 * b ^ 2) = 2 * |b| := by
    rw [show (4 : ℝ) * b ^ 2 = (2 * |b|) ^ 2 by rw [mul_pow, sq_abs]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [zigZagBound_def]
  simp [h]

/-- For `a = 1`, the bound is `1`. -/
@[simp] theorem zigZagBound_one_left (b : ℝ) : zigZagBound 1 b = 1 := by
  have h : √((1 - b ^ 2) ^ 2 * 1 ^ 2 + 4 * b ^ 2) = 1 + b ^ 2 := by
    rw [show (1 - b ^ 2) ^ 2 * 1 ^ 2 + 4 * b ^ 2 = (1 + b ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [zigZagBound_def, h]
  ring

/-- For `b = 1`, the bound is `1`. -/
@[simp] theorem zigZagBound_one_right (a : ℝ) : zigZagBound a 1 = 1 := by
  have h : √((1 - 1 ^ 2) ^ 2 * a ^ 2 + 4 * 1 ^ 2) = 2 := by
    rw [show (1 - 1 ^ 2 : ℝ) ^ 2 * a ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq zero_le_two]
  rw [zigZagBound_def, h]
  ring

/-- The matrix `1 ⊗ₖ normAdj S` acts by `normAdj S` inside each cloud `{v} × P`: it averages
a function over the `S`-neighbours of the position in the cloud. -/
theorem one_kronecker_normAdj_mulVec [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    [Fintype Q] (S : P × Q → P × Q) (h : V × P → ℝ) :
    ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *ᵥ h =
      fun x ↦ (Fintype.card Q : ℝ)⁻¹ * ∑ i : Q, h (x.1, (S (x.2, i)).1) := by
  funext ⟨v, k⟩
  have hS := congrFun (adjCount_mulVec (S := ℝ) S fun k ↦ h (v, k)) k
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply] at hS
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
    Fintype.sum_eq_single v fun w hw ↦ by simp [Matrix.one_apply_ne' hw]]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, normAdj_apply,
    div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, hS]

end TauCeti

namespace Equiv.Perm

variable {V P Q : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Q]

/-- The normalized adjacency matrix of the zig-zag product of a permutation `R` of `V × P`
with any `S : P × Q → P × Q` is `B A B`, where `B = 1 ⊗ₖ normAdj S` acts by `normAdj S`
inside each cloud `{v} × P` and `A` is the permutation matrix of `R`
(Reingold–Vadhan–Wigderson, §4.1). Neither involutivity nor nonempty ports is needed. -/
theorem normAdj_zigZag (R : Equiv.Perm (V × P)) (S : P × Q → P × Q) :
    TauCeti.normAdj (TauCeti.zigZag R S) =
      ((1 : Matrix V V ℝ) ⊗ₖ TauCeti.normAdj S) * R.permMatrix ℝ *
        ((1 : Matrix V V ℝ) ⊗ₖ TauCeti.normAdj S) := by
  rw [Matrix.ext_iff_mulVec]
  intro h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec,
    TauCeti.one_kronecker_normAdj_mulVec, TauCeti.one_kronecker_normAdj_mulVec,
    TauCeti.normAdj_eq_inv_card_smul_map_adjCount, Matrix.smul_mulVec,
    TauCeti.adjCount_mulVec]
  funext ⟨v, k⟩
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Fintype.card_prod, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type, Finset.mul_sum, TauCeti.zigZag_apply, mul_assoc]

end Equiv.Perm
