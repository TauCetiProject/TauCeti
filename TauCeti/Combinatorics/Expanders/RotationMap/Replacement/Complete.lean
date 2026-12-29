/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Complete
public import TauCeti.Combinatorics.Expanders.RotationMap.Replacement.Basic

/-!
# The replacement product of the complete graph with loops on two vertices

Let `K = Prod.swap` on `Fin 2 × Fin 2` be the complete graph with a half-loop at each of two
vertices, whose spectral parameter is `0` (`TauCeti.secondEigenvalue_prod_swap`). The replacement
product `replacement K K` is a `3`-regular graph on the four vertices `Fin 2 × Fin 2`: the vertex
`(v, k)` has the two ports `some i`, leading to `(v, i)`, and the port `none`, leading to `(k, v)`.
It is the path `(0, 0) – (0, 1) – (1, 0) – (1, 1)` with a half-loop at every vertex and a second
half-loop at each end; in this order of the vertices its adjacency matrix is

    [[2, 1, 0, 0], [1, 1, 1, 0], [0, 1, 1, 1], [0, 0, 1, 2]],

with eigenvalues `3`, `1 + √2`, `1` and `1 - √2`. So its spectral parameter is `(1 + √2)/3`
(`TauCeti.secondEigenvalue_replacement_prod_swap_fin_two`).

This example shows that the replacement-product bound
`TauCeti.secondEigenvalue_replacement_pow_three_le`, `λ(replacement R S)³ ≤ p f(λ(R), λ(S)) + 1 - p`
with `p = D²/(D + 1)³` and `f = TauCeti.zigZagBound`, cannot be replaced by the form
`p + (1 - p) f(λ(R), λ(S))` printed in Theorem 6.4 of Reingold–Vadhan–Wigderson. Here `D = 2`,
`p = 4/27` and `f(0, 0) = 0`, so the printed form would give `λ³ ≤ 4/27`, while
`λ³ = (7 + 5√2)/27`
(`TauCeti.add_mul_zigZagBound_lt_secondEigenvalue_replacement_prod_swap_fin_two_pow_three`).
Nor does the spectral-gap form `1 - (1 - λ(S)²)(1 - λ(R))/2` of the zig-zag theorem
(`TauCeti.secondEigenvalue_zigZag_le_one_sub`) hold for the replacement product: here it would
give `λ ≤ 1/2` (`TauCeti.one_sub_lt_secondEigenvalue_replacement_prod_swap_fin_two`).

## Implementation notes

The vector `x = (1 + √2, 1, -1, -1 - √2)` has coordinate sum zero and is an eigenvector for
`1 + √2` of the adjacency matrix, which gives the lower bound. For the upper bound, write a vector
`x` of coordinate sum zero as `s (1, -1, -1, 1) + (α, β, -β, -α)`; then the adjacency quadratic
form is `4s² + 4α² + 4αβ` and `xᵀx = 4s² + 2α² + 2β²`, and
`(1 + √2) xᵀx - xᵀ A x = 2 (1 + √2) ((√2 - 1) α - β)² + 4 √2 s²` while
`(1 + √2) xᵀx + xᵀ A x = (8 + 4√2) s² + 2 (α + β)² + (4 + 2√2) α² + 2√2 β²`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), Definition 6.3 and Theorem 6.4,
  p. 183. [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open Finset Matrix

namespace TauCeti

/-- The normalized adjacency matrix of `replacement Prod.swap Prod.swap` on `Fin 2 × Fin 2`
averages over the two vertices `(v, 0)`, `(v, 1)` of the cloud of `(v, k)` and the vertex
`(k, v)`. -/
private theorem normAdj_replacement_prod_swap_mulVec (x : Fin 2 × Fin 2 → ℝ) (v k : Fin 2) :
    (normAdj (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) *ᵥ x) (v, k) =
      (x (v, 0) + x (v, 1) + x (k, v)) / 3 := by
  rw [normAdj_eq_inv_card_smul_map_adjCount, smul_mulVec, adjCount_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_option, replacement_apply_none,
    replacement_apply_some, Prod.swap_prod_mk, Fin.sum_univ_two, Fintype.card_option,
    Fintype.card_fin]
  ring

/-- The eigenvector `(1 + √2, 1, -1, -1 - √2)` of `replacement Prod.swap Prod.swap` on
`Fin 2 × Fin 2`, in the order `(0, 0), (0, 1), (1, 0), (1, 1)`. -/
private noncomputable def replacementSwapEigenvector : Fin 2 × Fin 2 → ℝ :=
  fun x ↦ ![![1 + √2, 1], ![-1, -(1 + √2)]] x.1 x.2

/-- The vector `replacementSwapEigenvector` is an eigenvector of the normalized adjacency matrix
of `replacement Prod.swap Prod.swap` for `(1 + √2)/3`. -/
private theorem normAdj_replacement_prod_swap_mulVec_eigenvector :
    normAdj (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) *ᵥ
        replacementSwapEigenvector =
      ((1 + √2) / 3) • replacementSwapEigenvector := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  funext ⟨v, k⟩
  rw [normAdj_replacement_prod_swap_mulVec, Pi.smul_apply, smul_eq_mul]
  fin_cases v <;> fin_cases k <;> simp [replacementSwapEigenvector] <;> linarith

/-- The lower bound: `(1 + √2)/3` is an eigenvalue of the normalized adjacency matrix with an
eigenvector of coordinate sum zero. -/
private theorem le_secondEigenvalue_replacement_prod_swap_fin_two :
    (1 + √2) / 3 ≤
      secondEigenvalue (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) := by
  have hne : replacementSwapEigenvector ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, 1)
    simp [replacementSwapEigenvector] at h0
  have hsum : ∑ v, replacementSwapEigenvector v = 0 := by
    simp [replacementSwapEigenvector, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h := abs_le_secondEigenvalue_of_mulVec_eq_smul _ hne hsum
    normAdj_replacement_prod_swap_mulVec_eigenvector
  rwa [abs_of_pos (by positivity)] at h

/-- On the vectors `(a, b, c, d)` of coordinate sum zero, the adjacency quadratic form of
`replacement Prod.swap Prod.swap` is at most `1 + √2` times the squared norm in absolute value. -/
private theorem abs_quadForm_replacement_prod_swap_le {a b c d : ℝ} (h : a + b + c + d = 0) :
    |a * (2 * a + b) + b * (a + b + c) + c * (b + c + d) + d * (c + 2 * d)| ≤
      (1 + √2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain rfl : d = -(a + b + c) := by linear_combination h
  -- The coordinates of `(a, b, c, d) = s (1, -1, -1, 1) + (α, β, -β, -α)`.
  set s := (a - b - c - (a + b + c)) / 4
  set α := (a + (a + b + c)) / 2
  set β := (b - c) / 2
  have hup : (1 + √2) * (a ^ 2 + b ^ 2 + c ^ 2 + (-(a + b + c)) ^ 2) -
      (a * (2 * a + b) + b * (a + b + c) + c * (b + c + -(a + b + c)) +
        -(a + b + c) * (c + 2 * -(a + b + c))) =
      2 * (1 + √2) * ((√2 - 1) * α - β) ^ 2 + 4 * √2 * s ^ 2 := by
    linear_combination (4 * α * β - 2 * (√2 - 1) * α ^ 2) * hr
  have hup0 : 0 ≤ 2 * (1 + √2) * ((√2 - 1) * α - β) ^ 2 + 4 * √2 * s ^ 2 := by positivity
  have hlow : (1 + √2) * (a ^ 2 + b ^ 2 + c ^ 2 + (-(a + b + c)) ^ 2) +
      (a * (2 * a + b) + b * (a + b + c) + c * (b + c + -(a + b + c)) +
        -(a + b + c) * (c + 2 * -(a + b + c))) =
      (8 + 4 * √2) * s ^ 2 + 2 * (α + β) ^ 2 + (4 + 2 * √2) * α ^ 2 + 2 * √2 * β ^ 2 := by
    ring
  have hlow0 : 0 ≤ (8 + 4 * √2) * s ^ 2 + 2 * (α + β) ^ 2 + (4 + 2 * √2) * α ^ 2 +
      2 * √2 * β ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The upper bound: the absolute adjacency quadratic form is at most `(1 + √2)/3` on the vectors
of coordinate sum zero and norm at most one. -/
private theorem secondEigenvalue_replacement_prod_swap_fin_two_le :
    secondEigenvalue (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) ≤
      (1 + √2) / 3 := by
  rw [secondEigenvalue_le_iff]
  intro x hx hx1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hx hx1
  have key := abs_quadForm_replacement_prod_swap_le
    (show x (0, 0) + x (0, 1) + x (1, 0) + x (1, 1) = 0 by linarith)
  have hq : x ⬝ᵥ (normAdj (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) *ᵥ
      x) = (x (0, 0) * (2 * x (0, 0) + x (0, 1)) + x (0, 1) * (x (0, 0) + x (0, 1) + x (1, 0)) +
        x (1, 0) * (x (0, 1) + x (1, 0) + x (1, 1)) + x (1, 1) * (x (1, 0) + 2 * x (1, 1))) /
        3 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      normAdj_replacement_prod_swap_mulVec]
    ring
  rw [hq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h2 : 0 ≤ 1 + √2 := by positivity
  gcongr
  exact key.trans (by nlinarith)

/-- The spectral parameter of the replacement product of the complete graph with a half-loop at
each of two vertices with itself is `(1 + √2)/3`. -/
theorem secondEigenvalue_replacement_prod_swap_fin_two :
    secondEigenvalue (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) =
      (1 + √2) / 3 :=
  le_antisymm secondEigenvalue_replacement_prod_swap_fin_two_le
    le_secondEigenvalue_replacement_prod_swap_fin_two

/-- The replacement-product bound of Reingold–Vadhan–Wigderson, Theorem 6.4, fails as printed,
with the weights `p = D²/(D + 1)³` and `1 - p` exchanged: for `R = S = Prod.swap` on
`Fin 2 × Fin 2`, `p + (1 - p) f(λ(R), λ(S)) = 4/27` is smaller than
`λ(replacement R S)³ = (7 + 5√2)/27`.
The correct orientation is `secondEigenvalue_replacement_pow_three_le`. -/
theorem add_mul_zigZagBound_lt_secondEigenvalue_replacement_prod_swap_fin_two_pow_three :
    (Fintype.card (Fin 2) : ℝ) ^ 2 / ((Fintype.card (Fin 2) : ℝ) + 1) ^ 3 +
        (1 - (Fintype.card (Fin 2) : ℝ) ^ 2 / ((Fintype.card (Fin 2) : ℝ) + 1) ^ 3) *
          zigZagBound (secondEigenvalue (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2))
            (secondEigenvalue (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2)) <
      secondEigenvalue (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) ^ 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  rw [secondEigenvalue_replacement_prod_swap_fin_two, secondEigenvalue_prod_swap,
    zigZagBound_zero_left, abs_zero, Fintype.card_fin]
  nlinarith

/-- The spectral-gap form `1 - (1 - λ(S)²)(1 - λ(R))/2` of the zig-zag theorem does not bound the
spectral parameter of the replacement product: for `R = S = Prod.swap` on `Fin 2 × Fin 2` it is
`1/2`, while `λ(replacement R S) = (1 + √2)/3`. -/
theorem one_sub_lt_secondEigenvalue_replacement_prod_swap_fin_two :
    1 - (1 - secondEigenvalue (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) ^ 2) *
        (1 - secondEigenvalue (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2)) / 2 <
      secondEigenvalue (replacement (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) Prod.swap) := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  rw [secondEigenvalue_replacement_prod_swap_fin_two, secondEigenvalue_prod_swap]
  linarith

end TauCeti
