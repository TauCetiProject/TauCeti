/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Wronskian of a symmetric square

For functions `f`, `g` of one variable that are `C²` at `x`, the Wronskian of `f²`, `f g` and
`g²`, the determinant of the matrix of their values and first two derivatives at `x`, is twice
the cube of the Wronskian `f g' - f' g` of `f` and `g`. This is a polynomial identity in the
values of `f`, `g` and their first two derivatives; no differential equation is involved.

Independently of this identity, if `f` and `g` are differentiable at a point where
`f g' - f' g` does not vanish, then `f²`, `f g` and `g²` are linearly independent, over any
nontrivially normed field and in every characteristic.

For two solutions `f`, `g` of a second-order equation `w'' = q w`, the products `f²`, `f g`, `g²`
solve the symmetric-square equation, and the identity computes the Wronskian of these product
solutions; for Airy's equation this is DLMF 9.11.2. That the products span all solutions is a
separate statement, proved for entire solutions of Airy's equation in
`TauCeti.Analysis.SpecialFunctions.Airy.ProductEquation`.

## Main results

* `TauCeti.det_iteratedDeriv_sq_mul_sq`: `𝒲{f², f g, g²} = 2 (f g' - f' g)³`.
* `TauCeti.linearIndependent_sq_mul_sq`: if `f`, `g` are differentiable at a point where
  `f g' - f' g ≠ 0`, then `f²`, `f g` and `g²` are linearly independent.

## References

* NIST Digital Library of Mathematical Functions, 9.11.2, <https://dlmf.nist.gov/9.11.E2>.

The determinant identity generalizes `airy_product_wronskian` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Products.lean`, which proves the case
of Airy functions; the linear independence is new.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {x : 𝕜}

/-- For `f`, `g` that are `C²` at `x`, the Wronskian of `f²`, `f g` and `g²` at `x`, the
determinant of the matrix of their values and first two derivatives, is
`2 (f g' - f' g)³`. -/
theorem det_iteratedDeriv_sq_mul_sq (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    (Matrix.of fun i j : Fin 3 => iteratedDeriv i
      (![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] j) x).det =
      2 * (f x * deriv g x - deriv f x * g x) ^ 3 := by
  have hf1 := hf.of_le one_le_two
  have hg1 := hg.of_le one_le_two
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, iteratedDeriv_zero, sq, iteratedDeriv_fun_mul hf hf, iteratedDeriv_fun_mul hf hg,
    iteratedDeriv_fun_mul hg hg, iteratedDeriv_fun_mul hf1 hf1, iteratedDeriv_fun_mul hf1 hg1,
    iteratedDeriv_fun_mul hg1 hg1, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_self_right, Nat.cast_one,
    Nat.cast_ofNat, zero_add, Nat.reduceAdd, tsub_zero, tsub_self, Nat.add_one_sub_one]
  ring

/-- If `f`, `g` are differentiable at `x` and their Wronskian `f g' - f' g` does not vanish at
`x`, then `f²`, `f g` and `g²` are linearly independent. This holds in every characteristic.

The proof does not use the determinant identity: a relation `a f² + b f g + c g² = 0` is a
quadratic form `Q` vanishing along the curve `t ↦ (f t, g t)`. Evaluating and differentiating at
`x` give `Q(v) = 0` and `B(v, w) = 0`, where `v = (f x, g x)`, `w = (f' x, g' x)` and `B` is the
polar form of `Q`; writing `(f t, g t)` in the basis `v`, `w` then gives `Q(w) = 0` at a point
`t` where the `w`-coordinate does not vanish, and so `Q = 0`. -/
theorem linearIndependent_sq_mul_sq (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (hW : f x * deriv g x - deriv f x * g x ≠ 0) :
    LinearIndependent 𝕜 ![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have ht (t : 𝕜) : c 0 * f t ^ 2 + c 1 * (f t * g t) + c 2 * g t ^ 2 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hc t
  -- `Q(v) = 0` and `B(v, w) = 0`
  have h0 := ht x
  have h1 : c 0 * (2 * f x * deriv f x) + c 1 * (deriv f x * g x + f x * deriv g x) +
      c 2 * (2 * g x * deriv g x) = 0 := by
    have hd : HasDerivAt (fun t => c 0 * (f t * f t) + c 1 * (f t * g t) + c 2 * (g t * g t))
        _ x := (((hf.hasDerivAt.mul hf.hasDerivAt).const_mul (c 0)).add
      ((hf.hasDerivAt.mul hg.hasDerivAt).const_mul (c 1))).add
      ((hg.hasDerivAt.mul hg.hasDerivAt).const_mul (c 2))
    have hφ : (fun t => c 0 * (f t * f t) + c 1 * (f t * g t) + c 2 * (g t * g t)) =
        fun _ => 0 := funext fun t => by simpa [sq] using ht t
    rw [hφ] at hd
    linear_combination -(hasDerivAt_const x (0 : 𝕜)).unique hd
  -- a point where the `w`-coordinate `f x g t - g x f t` of `(f t, g t)` does not vanish
  obtain ⟨t, hDt⟩ : ∃ t, f x * g t - g x * f t ≠ 0 := by
    by_contra! hD
    have hd : HasDerivAt (fun t => f x * g t - g x * f t) _ x :=
      (hg.hasDerivAt.const_mul (f x)).sub (hf.hasDerivAt.const_mul (g x))
    rw [show (fun t => f x * g t - g x * f t) = fun _ => 0 from funext hD] at hd
    exact hW (by linear_combination ((hasDerivAt_const x (0 : 𝕜)).unique hd).symm)
  -- `Q(w) = 0`
  have h2 : c 0 * deriv f x ^ 2 + c 1 * (deriv f x * deriv g x) + c 2 * deriv g x ^ 2 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hDt)
    linear_combination (f x * deriv g x - deriv f x * g x) ^ 2 * ht t -
      (f t * deriv g x - g t * deriv f x) ^ 2 * h0 -
      (f t * deriv g x - g t * deriv f x) * (f x * g t - g x * f t) * h1
  have hW2 := pow_ne_zero 2 hW
  have ha : c 0 = 0 := (mul_eq_zero.mp (by
    linear_combination deriv g x ^ 2 * h0 - deriv g x * g x * h1 + g x ^ 2 * h2 :
      (f x * deriv g x - deriv f x * g x) ^ 2 * c 0 = 0)).resolve_left hW2
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by
    linear_combination deriv f x ^ 2 * h0 - deriv f x * f x * h1 + f x ^ 2 * h2 :
      (f x * deriv g x - deriv f x * g x) ^ 2 * c 2 = 0)).resolve_left hW2
  have hb : c 1 = 0 := (mul_eq_zero.mp (by
    linear_combination -2 * deriv g x * deriv f x * h0 +
      (deriv g x * f x + deriv f x * g x) * h1 - 2 * f x * g x * h2 :
      (f x * deriv g x - deriv f x * g x) ^ 2 * c 1 = 0)).resolve_left hW2
  intro i
  fin_cases i
  exacts [ha, hb, hc2]

end TauCeti
