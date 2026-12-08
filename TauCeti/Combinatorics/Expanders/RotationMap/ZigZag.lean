/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral

import Mathlib.Algebra.Order.Star.Real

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

The zig-zag theorem `TauCeti.secondEigenvalue_zigZag_le` states that for involutive `R` and `S`
the spectral parameter of `zigZag R S` is at most `f(λ(R), λ(S))`. With the bounds on `f` it
gives `λ(zigZag R S) ≤ λ(R) + λ(S)` (`TauCeti.secondEigenvalue_zigZag_le_add`),
`λ(zigZag R S) ≤ 1 - (1 - λ(S)²)(1 - λ(R))/2` (`TauCeti.secondEigenvalue_zigZag_le_one_sub`),
and hence that the product of two graphs with `λ < 1` has `λ < 1`
(`TauCeti.secondEigenvalue_zigZag_lt_one`).

## Implementation notes

The proof of the zig-zag theorem follows Reingold–Vadhan–Wigderson, §4. For `α` of coordinate
sum zero, the quadratic form of `B A B` at `α` is that of the involution `R` at
`y = B α = u + z`, where `u` is the average of `α` over each cloud, on which `R` acts through
`normAdj R`, and `z` is `B` applied to the remainder, which `B` shrinks by `λ(S)`. Instead of
their optimization over angles, two Cauchy–Schwarz inequalities for the eigenspace projections
`x ↦ x ± x ∘ R` are combined with explicit weights, which reduces the bound to the quadratic
equation satisfied by `f`.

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

/-- On the cloud `{v} × P`, the matrix `1 ⊗ₖ normAdj S` acts as `normAdj S`. -/
theorem one_kronecker_normAdj_mulVec_apply [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq P] [Fintype Q] (S : P × Q → P × Q) (h : V × P → ℝ) (v : V) (k : P) :
    (((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *ᵥ h) (v, k) = (normAdj S *ᵥ fun k' ↦ h (v, k')) k := by
  rw [one_kronecker_normAdj_mulVec, normAdj_eq_inv_card_smul_map_adjCount, Matrix.smul_mulVec,
    adjCount_mulVec, Pi.smul_apply, smul_eq_mul]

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

namespace TauCeti

/-- The case `b > 0` of `add_two_mul_add_le_zigZagBound`, where the constraint `p ≤ 1` is not
needed. -/
private theorem add_two_mul_add_le_zigZagBound_of_pos {p u z w t a b : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1) (hu : u ≤ a * p) (hpu : 0 ≤ p + u)
    (hpu' : 0 ≤ p - u) (hzw : 0 ≤ z + w) (hzw' : 0 ≤ z - w) (hz : z ≤ b ^ 2 * (1 - p))
    (h₁ : t ^ 2 ≤ (p + u) * (z + w)) (h₂ : t ^ 2 ≤ (p - u) * (z - w)) :
    u + 2 * t + w ≤ zigZagBound a b := by
  have hF0 := zigZagBound_nonneg a b
  have hFsq := zigZagBound_sq a b
  -- `2 θ t ≤ μ A + ν B` when `t² ≤ A B` and `θ² ≤ μ ν`, all of `A, B, μ, ν` nonnegative
  have amgm {A B t θ μ ν : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : t ^ 2 ≤ A * B) (hμ : 0 ≤ μ)
      (hν : 0 ≤ ν) (hθ : θ ^ 2 = μ * ν) : 2 * θ * t ≤ μ * A + ν * B := by
    have h : (2 * θ * t) ^ 2 ≤ (μ * A + ν * B) ^ 2 := by
      nlinarith [sq_nonneg (μ * A - ν * B), mul_le_mul_of_nonneg_left ht (sq_nonneg θ),
        mul_nonneg hA hB]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (by positivity))
  set F := zigZagBound a b
  have hk : 0 ≤ 1 - b ^ 2 := sub_nonneg.2 (pow_le_one₀ hb0.le hb1)
  have hbF : b ≤ F := by nlinarith [mul_nonneg (mul_nonneg hk ha) hF0]
  have hb2F : b ^ 2 ≤ F := by nlinarith
  set D := F + a * b ^ 2 with hDdef
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  -- The weights `θ + θ' = 1` split `2 t`, and `μ`, `ν` are the matching AM–GM coefficients.
  set θ := (F - b ^ 2) * (1 - a) / (2 * D)
  set θ' := (F + b ^ 2) * (1 + a) / (2 * D)
  set μ₁ := b ^ 2 * (F - b ^ 2) * (1 - a) ^ 2 / (2 * D ^ 2)
  set μ₂ := b ^ 2 * (F + b ^ 2) * (1 + a) ^ 2 / (2 * D ^ 2)
  set ν₁ := (F - b ^ 2) / (2 * b ^ 2)
  set ν₂ := (F + b ^ 2) / (2 * b ^ 2)
  have e₁ := amgm (θ := θ) (μ := μ₁) (ν := ν₁) hpu hzw h₁ (by positivity)
    (div_nonneg (by linarith) (by positivity)) (by simp only [θ, μ₁, ν₁]; field_simp)
  have e₂ := amgm (θ := θ') (μ := μ₂) (ν := ν₂) hpu' hzw' h₂ (by positivity) (by positivity)
    (by simp only [θ', μ₂, ν₂]; field_simp)
  have hθ : θ + θ' = 1 := by simp only [θ, θ']; field_simp; ring
  have hν₁ : ν₂ - ν₁ = 1 := by simp only [ν₁, ν₂]; field_simp; ring
  have hν₂ : (ν₁ + ν₂) * b ^ 2 = F := by simp only [ν₁, ν₂]; field_simp; ring
  -- the defining equation of `F` makes the final coefficient of `p` vanish
  have hμ : a + (1 + a) * μ₁ + (1 - a) * μ₂ = F := by
    have hDne : D ≠ 0 := hD.ne'
    simp only [μ₁, μ₂]
    field_simp
    rw [hDdef]
    linear_combination (-(2 : ℝ)) * D * hFsq
  have hμ₂ : μ₂ ≤ 1 := by
    have h1 : (F + b ^ 2) * (1 + a) ≤ 2 * D := by nlinarith
    simp only [μ₂]
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul h1 h1 (by positivity) (by positivity)]
  have hμ₁ : 0 ≤ μ₁ := by positivity
  have hu' := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 + μ₁ - μ₂)
  have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ν₁ + ν₂)
  linear_combination e₁ + e₂ + hu' + hz' - 2 * t * hθ - w * hν₁ + (1 - p) * hν₂ + p * hμ

/-- The scalar core of the zig-zag theorem. For orthogonal vectors `x`, `y` and an isometric
involution `σ`, the numbers `p = ‖x‖²`, `u = ⟨x, σx⟩`, `z = ‖y‖²`, `w = ⟨y, σy⟩` and
`t = ⟨x, σy⟩` satisfy the hypotheses below when `|⟨x, σx⟩| ≤ a ‖x‖²` and
`‖y‖² ≤ b² (1 - ‖x‖²)`; the conclusion bounds `⟨x + y, σ(x + y)⟩ = u + 2t + w`. -/
private theorem add_two_mul_add_le_zigZagBound {p u z w t a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hp1 : p ≤ 1) (hu : u ≤ a * p)
    (hpu : 0 ≤ p + u) (hpu' : 0 ≤ p - u) (hzw : 0 ≤ z + w) (hzw' : 0 ≤ z - w)
    (hz : z ≤ b ^ 2 * (1 - p)) (h₁ : t ^ 2 ≤ (p + u) * (z + w))
    (h₂ : t ^ 2 ≤ (p - u) * (z - w)) :
    u + 2 * t + w ≤ zigZagBound a b := by
  rcases hb.eq_or_lt with rfl | hb0
  · have hz0 : z = 0 := by nlinarith
    have hw0 : w = 0 := by linarith
    have ht0 : t = 0 := by subst hz0 hw0; nlinarith
    rw [zigZagBound_zero_right ha]
    nlinarith
  exact add_two_mul_add_le_zigZagBound_of_pos ha ha1 hb0 hb1 hu hpu hpu' hzw hzw' hz h₁ h₂

/-- The abstract zig-zag estimate (Reingold–Vadhan–Wigderson, §4.2): for an involution `σ` and
orthogonal `u`, `z` with `|⟨u, σu⟩| ≤ a ‖u‖²`, `‖u‖² ≤ 1` and `‖z‖² ≤ b² (1 - ‖u‖²)`, the
quadratic form of `σ` at `u + z` is at most `zigZagBound a b` in absolute value. -/
private theorem abs_dotProduct_comp_le_zigZagBound {X : Type*} [Fintype X] {σ : X → X}
    (hσ : Function.Involutive σ) {u z : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (huz : u ⬝ᵥ z = 0) (hu : |u ⬝ᵥ (u ∘ σ)| ≤ a * (u ⬝ᵥ u))
    (hz : z ⬝ᵥ z ≤ b ^ 2 * (1 - u ⬝ᵥ u)) (hu1 : u ⬝ᵥ u ≤ 1) :
    |(u + z) ⬝ᵥ ((u + z) ∘ σ)| ≤ zigZagBound a b := by
  -- `σ` is an isometric involution, so `x ⬝ᵥ (y ∘ σ)` is symmetric in `x` and `y`
  have hcomm (x y : X → ℝ) : x ⬝ᵥ (y ∘ σ) = y ⬝ᵥ (x ∘ σ) := by
    have h := comp_equiv_symm_dotProduct x y (hσ.toPerm σ)
    rw [Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm] at h
    rw [← h, dotProduct_comm]
  -- For `ε = ±1`, `x + ε (x ∘ σ)` is twice the projection of `x` to the `ε`-eigenspace of `σ`.
  have hproj (x y : X → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) :
      (x + ε • (x ∘ σ)) ⬝ᵥ (y + ε • (y ∘ σ)) = 2 * (x ⬝ᵥ y + ε * x ⬝ᵥ (y ∘ σ)) := by
    have hσσ : (x ∘ σ) ⬝ᵥ (y ∘ σ) = x ⬝ᵥ y := comp_equiv_dotProduct_comp_equiv x y (hσ.toPerm σ)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hσσ,
      dotProduct_comm (x ∘ σ) y, hcomm y x]
    linear_combination (x ⬝ᵥ y) * hε
  have hnonneg (x : X → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) : 0 ≤ x ⬝ᵥ x + ε * x ⬝ᵥ (x ∘ σ) := by
    have h0 : 0 ≤ (x + ε • (x ∘ σ)) ⬝ᵥ (x + ε • (x ∘ σ)) := by
      simpa using dotProduct_self_star_nonneg (x + ε • (x ∘ σ))
    linarith [hproj x x hε]
  -- Cauchy–Schwarz for the two projections
  have hcs {ε : ℝ} (hε : ε ^ 2 = 1) :
      (u ⬝ᵥ (z ∘ σ)) ^ 2 ≤ (u ⬝ᵥ u + ε * u ⬝ᵥ (u ∘ σ)) * (z ⬝ᵥ z + ε * z ⬝ᵥ (z ∘ σ)) := by
    have h : ((u + ε • (u ∘ σ)) ⬝ᵥ (z + ε • (z ∘ σ))) ^ 2 ≤
        ((u + ε • (u ∘ σ)) ⬝ᵥ (u + ε • (u ∘ σ))) * ((z + ε • (z ∘ σ)) ⬝ᵥ (z + ε • (z ∘ σ))) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u + ε • (u ∘ σ)) (z + ε • (z ∘ σ))
    rw [hproj _ _ hε, hproj _ _ hε, hproj _ _ hε, huz] at h
    nlinarith
  have hexp : (u + z) ⬝ᵥ ((u + z) ∘ σ) = u ⬝ᵥ (u ∘ σ) + 2 * u ⬝ᵥ (z ∘ σ) + z ⬝ᵥ (z ∘ σ) := by
    rw [Pi.add_comp, add_dotProduct, dotProduct_add, dotProduct_add, hcomm z u]
    ring
  have hp := hnonneg u (ε := 1) (by norm_num)
  have hm := hnonneg u (ε := -1) (by norm_num)
  have hzp := hnonneg z (ε := 1) (by norm_num)
  have hzm := hnonneg z (ε := -1) (by norm_num)
  have h₁ := hcs (ε := 1) (by norm_num)
  have h₂ := hcs (ε := -1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hm hzp hzm h₁ h₂
  rw [hexp, abs_le]
  constructor
  · -- the lower bound is the upper bound for the negated form, which swaps the two projections
    have := add_two_mul_add_le_zigZagBound (u := -(u ⬝ᵥ (u ∘ σ))) (t := -(u ⬝ᵥ (z ∘ σ)))
      (w := -(z ⬝ᵥ (z ∘ σ))) ha ha1 hb hb1 hu1 (by linarith [neg_abs_le (u ⬝ᵥ (u ∘ σ))])
      (by linarith) (by linarith) (by linarith) (by linarith) hz (by rwa [neg_sq])
      (by rwa [neg_sq, sub_neg_eq_add, sub_neg_eq_add])
    linarith
  · exact add_two_mul_add_le_zigZagBound ha ha1 hb hb1 hu1 (le_of_abs_le hu) hp hm hzp hzm hz h₁ h₂

variable {V P Q : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Q]

/-- The quadratic form of the zig-zag product of two involutions is the quadratic form of the
permutation `R` at `y = (1 ⊗ₖ normAdj S) *ᵥ α`. -/
private theorem dotProduct_normAdj_zigZag_mulVec {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) (α : V × P → ℝ) :
    α ⬝ᵥ (normAdj (zigZag R S) *ᵥ α) =
      (((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *ᵥ α) ⬝ᵥ
        ((((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *ᵥ α) ∘ R) := by
  have hB : ((1 : Matrix V V ℝ) ⊗ₖ normAdj S)ᵀ = (1 : Matrix V V ℝ) ⊗ₖ normAdj S := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, (isSymm_normAdj hS).eq]
  have h := Equiv.Perm.normAdj_zigZag (hR.toPerm R) S
  rw [Function.Involutive.coe_toPerm] at h
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hB, Matrix.permMatrix_mulVec, Function.Involutive.coe_toPerm]

omit [DecidableEq P] in
/-- On a function constant on the clouds `{v} × P` with values `γ v` of sum zero, the quadratic
form of `R` is bounded by `secondEigenvalue R`. -/
private theorem abs_dotProduct_comp_fst_comp_le [Nonempty P] (R : V × P → V × P) {γ : V → ℝ}
    (hγ : ∑ v, γ v = 0) :
    |(fun x ↦ γ x.1) ⬝ᵥ ((fun x ↦ γ x.1) ∘ R)| ≤
      secondEigenvalue R * ((fun x ↦ γ x.1) ⬝ᵥ (fun x : V × P ↦ γ x.1)) := by
  have hP : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have h₁ : (fun x ↦ γ x.1) ⬝ᵥ ((fun x ↦ γ x.1) ∘ R) =
      Fintype.card P * (γ ⬝ᵥ (normAdj R *ᵥ γ)) := by
    rw [normAdj_eq_inv_card_smul_map_adjCount, Matrix.smul_mulVec, adjCount_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  have h₂ : (fun x ↦ γ x.1) ⬝ᵥ (fun x : V × P ↦ γ x.1) = Fintype.card P * (γ ⬝ᵥ γ) := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  rw [h₁, h₂, abs_mul, abs_of_pos hP, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hγ) hP.le

/-- The cloud decomposition of Reingold–Vadhan–Wigderson: for `α` of sum zero,
`(1 ⊗ₖ normAdj S) *ᵥ α = u + z`, where `u` is the cloud average of `α` and `z` is
`(1 ⊗ₖ normAdj S)` applied to the remainder, which has sum zero on every cloud. -/
private theorem exists_zigZag_decomposition [Nonempty P] [Nonempty Q] (R : V × P → V × P)
    {S : P × Q → P × Q} (hS : Function.Involutive S) {α : V × P → ℝ} (hα : ∑ x, α x = 0) :
    ∃ u z : V × P → ℝ, ((1 : Matrix V V ℝ) ⊗ₖ normAdj S) *ᵥ α = u + z ∧ u ⬝ᵥ z = 0 ∧
      |u ⬝ᵥ (u ∘ R)| ≤ secondEigenvalue R * (u ⬝ᵥ u) ∧
      z ⬝ᵥ z ≤ secondEigenvalue S ^ 2 * (α ⬝ᵥ α - u ⬝ᵥ u) ∧ u ⬝ᵥ u ≤ α ⬝ᵥ α := by
  have hP : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set B := (1 : Matrix V V ℝ) ⊗ₖ normAdj S
  -- the cloud averages `γ`, the cloud-constant part `u` and the remainder `r`
  set γ : V → ℝ := fun v ↦ (Fintype.card P : ℝ)⁻¹ * ∑ k, α (v, k) with hγ
  set u : V × P → ℝ := fun x ↦ γ x.1 with hu
  set r : V × P → ℝ := α - u with hr
  have hr0 (v : V) : ∑ k, r (v, k) = 0 := by
    simp [hr, hu, hγ, Finset.sum_sub_distrib, hP]
  have horth {h : V × P → ℝ} (hh : ∀ v, ∑ k, h (v, k) = 0) : u ⬝ᵥ h = 0 := by
    simp [hu, dotProduct, Fintype.sum_prod_type, ← Finset.mul_sum, hh]
  have hcloud (h h' : V × P → ℝ) :
      h ⬝ᵥ h' = ∑ v, (fun k ↦ h (v, k)) ⬝ᵥ fun k ↦ h' (v, k) := by
    simp only [dotProduct, Fintype.sum_prod_type]
  have hBv (h : V × P → ℝ) (v : V) :
      (fun k ↦ (B *ᵥ h) (v, k)) = normAdj S *ᵥ fun k ↦ h (v, k) :=
    funext (one_kronecker_normAdj_mulVec_apply S h v)
  have hBu : B *ᵥ u = u := by
    funext ⟨v, k⟩
    have hc : (fun _ : P ↦ γ v) = γ v • (1 : P → ℝ) := by funext; simp
    rw [one_kronecker_normAdj_mulVec_apply]
    simp only [hu, hc, Matrix.mulVec_smul, normAdj_mulVec_one]
    simp
  have hγ0 : ∑ v, γ v = 0 := by
    simp only [hγ, ← Finset.mul_sum, ← Fintype.sum_prod_type', hα, mul_zero]
  have hα' : α = u + r := by simp [hr]
  have hαα : α ⬝ᵥ α = u ⬝ᵥ u + r ⬝ᵥ r := by
    rw [hα', add_dotProduct, dotProduct_add, dotProduct_add, horth hr0, dotProduct_comm r u,
      horth hr0]
    ring
  have hzz : (B *ᵥ r) ⬝ᵥ (B *ᵥ r) ≤ secondEigenvalue S ^ 2 * (r ⬝ᵥ r) := by
    rw [hcloud, hcloud r, Finset.mul_sum]
    gcongr with v
    rw [hBv]
    exact normAdj_mulVec_dotProduct_normAdj_mulVec_le hS (hr0 v)
  refine ⟨u, B *ᵥ r, ?_, horth fun v ↦ ?_, abs_dotProduct_comp_fst_comp_le R hγ0, ?_, ?_⟩
  · rw [hα', Matrix.mulVec_add, hBu]
  · have h := sum_normAdj_mulVec_eq_zero hS (hr0 v)
    rwa [← hBv] at h
  · rwa [hαα, add_sub_cancel_left]
  · rw [hαα]
    simpa using dotProduct_self_star_nonneg r

/-- **The zig-zag theorem** (Reingold–Vadhan–Wigderson, Theorem 4.3): for involutive rotation
maps `R` and `S`, the spectral parameter of `zigZag R S` is at most
`zigZagBound (secondEigenvalue R) (secondEigenvalue S)`. No nonemptiness is needed: with no
ports in `P` or `Q` the product has no vertices or no ports. -/
theorem secondEigenvalue_zigZag_le {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    secondEigenvalue (zigZag R S) ≤ zigZagBound (secondEigenvalue R) (secondEigenvalue S) := by
  rw [secondEigenvalue_le_iff]
  intro α hα hα1
  cases isEmpty_or_nonempty Q
  · simp [zigZagBound_nonneg]
  cases isEmpty_or_nonempty P
  · simp [dotProduct, zigZagBound_nonneg]
  have hαα : α ⬝ᵥ α ≤ 1 := by simpa only [dotProduct, sq] using hα1
  obtain ⟨u, z, hBα, huz, hu, hz, hu1⟩ := exists_zigZag_decomposition R hS hα
  rw [dotProduct_normAdj_zigZag_mulVec hR hS, hBα]
  exact abs_dotProduct_comp_le_zigZagBound hR (secondEigenvalue_nonneg R)
    (secondEigenvalue_le_one hR) (secondEigenvalue_nonneg S) (secondEigenvalue_le_one hS) huz hu
    (hz.trans (by gcongr)) (hu1.trans hαα)


/-- The zig-zag theorem in the additive form: `λ(zigZag R S) ≤ λ(R) + λ(S)` for involutive `R`
and `S` (Hoory–Linial–Wigderson, Theorem 9.1 (2)). -/
theorem secondEigenvalue_zigZag_le_add {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    secondEigenvalue (zigZag R S) ≤ secondEigenvalue R + secondEigenvalue S :=
  (secondEigenvalue_zigZag_le hR hS).trans
    (zigZagBound_le_add (secondEigenvalue_nonneg R) (secondEigenvalue_nonneg S))

/-- The zig-zag theorem in the form `λ(zigZag R S) ≤ 1 - (1 - λ(S)²) (1 - λ(R)) / 2` for
involutive `R` and `S` (Hoory–Linial–Wigderson, Theorem 9.1 (3)). -/
theorem secondEigenvalue_zigZag_le_one_sub {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) :
    secondEigenvalue (zigZag R S) ≤
      1 - (1 - secondEigenvalue S ^ 2) * (1 - secondEigenvalue R) / 2 :=
  (secondEigenvalue_zigZag_le hR hS).trans (zigZagBound_le_one_sub _
    (abs_le.2 ⟨by linarith [secondEigenvalue_nonneg R], secondEigenvalue_le_one hR⟩))

/-- The zig-zag product of two involutive rotation maps with spectral parameters below `1` has
spectral parameter below `1` (Hoory–Linial–Wigderson, Theorem 9.1 (1)). -/
theorem secondEigenvalue_zigZag_lt_one {R : V × P → V × P} {S : P × Q → P × Q}
    (hR : Function.Involutive R) (hS : Function.Involutive S) (ha : secondEigenvalue R < 1)
    (hb : secondEigenvalue S < 1) : secondEigenvalue (zigZag R S) < 1 := by
  have hb2 : secondEigenvalue S ^ 2 < 1 := by
    nlinarith [secondEigenvalue_nonneg S]
  have hpos : 0 < (1 - secondEigenvalue S ^ 2) * (1 - secondEigenvalue R) :=
    mul_pos (by linarith) (by linarith)
  linarith [secondEigenvalue_zigZag_le_one_sub hR hS]

end TauCeti
