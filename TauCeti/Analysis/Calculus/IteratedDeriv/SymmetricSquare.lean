/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Wronskian of a symmetric square

For functions `f`, `g` of one variable that are `C²` at `x`, with values in a normed commutative
algebra, the Wronskian of `f²`, `f g` and `g²`, the determinant of the matrix of their values and
first two derivatives at `x`, is twice the cube of the Wronskian `f g' - f' g` of `f` and `g`.
This is a polynomial identity in the values of `f`, `g` and their first two derivatives, through
the second-order product rule `(f g)'' = f'' g + 2 f' g' + f g''`; no differential equation is
involved.

When `f`, `g` take values in the scalar field `𝕜`, `2 ≠ 0` in `𝕜` and `f g' - f' g ≠ 0` at
`x`, the matrix is invertible, so a linear combination of `f²`, `f g` and `g²` takes any
prescribed value and first two derivatives at `x`.

Independently of this identity, if `f` and `g` take values in a normed field and are
differentiable at a point where `f g' - f' g` does not vanish, then `f²`, `f g` and `g²` are
linearly independent, in every characteristic.

For two solutions `f`, `g` of a second-order equation `w'' = q w` with differentiable `q`, the
products `f²`, `f g`, `g²` solve the symmetric-square equation `w''' - 4 q w' - 2 q' w = 0`, and
the identity computes the Wronskian of these product solutions; for Airy's equation this is
DLMF 9.11.2. That the products span all solutions is a separate statement, proved in
`TauCeti.Analysis.SpecialFunctions.Airy.ProductEquation` for entire solutions of Airy's equation
whose Wronskian at the origin is nonzero.

## Main results

* `TauCeti.det_iteratedDeriv_sq_mul_sq`: `𝒲{f², f g, g²} = 2 (f g' - f' g)³`, through the
  second-order product rule `TauCeti.iteratedDeriv_two_fun_mul`.
* `TauCeti.exists_iteratedDeriv_sq_mul_sq_combination_eq`: for `f g : 𝕜 → 𝕜`, if `2 ≠ 0`, `f`,
  `g` are `C²` at `x` and `f g' - f' g ≠ 0` there, a combination of `f²`, `f g` and `g²` takes
  any prescribed value and first two derivatives at `x`.
* `TauCeti.linearIndependent_sq_mul_sq`: if `f`, `g` are differentiable at a point where
  `f g' - f' g ≠ 0`, then `f²`, `f g` and `g²` are linearly independent.

## References

* NIST Digital Library of Mathematical Functions, 9.11.2, <https://dlmf.nist.gov/9.11.E2>.

The determinant identity generalizes `airy_product_wronskian` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Products.lean`, which proves the case
of Airy functions; the linear independence is new.
-/

public section

open scoped Matrix

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x : 𝕜}

section CommRing

variable {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}

/-- For `f`, `g` that are `C²` at `x`, the Wronskian of `f²`, `f g` and `g²` at `x`, the
determinant of the matrix of their values and first two derivatives, is
`2 (f g' - f' g)³`. -/
theorem det_iteratedDeriv_sq_mul_sq (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    (Matrix.of fun i j : Fin 3 => iteratedDeriv i
      (![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] j) x).det =
      2 * (f x * deriv g x - deriv f x * g x) ^ 3 := by
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one, sq, iteratedDeriv_two_fun_mul hf hf,
    iteratedDeriv_two_fun_mul hf hg, iteratedDeriv_two_fun_mul hg hg, deriv_fun_mul hf1 hf1,
    deriv_fun_mul hf1 hg1, deriv_fun_mul hg1 hg1]
  ring

end CommRing

/-- **Matching initial values.** Suppose `2 ≠ 0` in `𝕜`. If `f g : 𝕜 → 𝕜` are `C²` at `x` and
their Wronskian `f g' - f' g` does not vanish at `x`, then for every prescribed value, first and
second derivative at `x`, given as `v : Fin 3 → 𝕜`, some linear combination of `f²`, `f g` and
`g²` takes them at `x`. -/
theorem exists_iteratedDeriv_sq_mul_sq_combination_eq [NeZero (2 : 𝕜)] {f g : 𝕜 → 𝕜}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x)
    (hW : f x * deriv g x - deriv f x * g x ≠ 0) (v : Fin 3 → 𝕜) :
    ∃ a b c : 𝕜, ∀ i : Fin 3,
      iteratedDeriv i (fun t => a * f t ^ 2 + b * (f t * g t) + c * g t ^ 2) x = v i := by
  set u : Fin 3 → 𝕜 → 𝕜 := ![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] with hu_def
  have hu (j : Fin 3) : ContDiffAt 𝕜 2 (u j) x := by
    fin_cases j <;>
      simp only [hu_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  have hM : (Matrix.of fun i j : Fin 3 => iteratedDeriv i (u j) x).det ≠ 0 := by
    rw [det_iteratedDeriv_sq_mul_sq hf hg]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hW)
  -- the coefficients solve the linear system given by the nonsingular Wronskian matrix at `x`
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hM.isUnit) v
  have hcomb : (fun t => c 0 * f t ^ 2 + c 1 * (f t * g t) + c 2 * g t ^ 2) = ∑ j, c j • u j :=
    funext fun t => by simp [hu_def, Fin.sum_univ_three]
  refine ⟨c 0, c 1, c 2, fun i => ?_⟩
  rw [hcomb, iteratedDeriv_sum (f := fun j => c j • u j) fun j _ =>
    ((hu j).of_le (by exact_mod_cast i.is_le)).const_smul (c j), ← hc, Matrix.mulVec_eq_sum]
  simp only [iteratedDeriv_const_smul_field, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.transpose_apply, Matrix.of_apply,
    mul_comm]

/-- If `f`, `g` are differentiable at `x` and their Wronskian `f g' - f' g` does not vanish at
`x`, then `f²`, `f g` and `g²` are linearly independent. This holds in every characteristic. -/
theorem linearIndependent_sq_mul_sq {K : Type*} [NormedField K] [NormedAlgebra 𝕜 K]
    {f g : 𝕜 → K} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x)
    (hW : f x * deriv g x - deriv f x * g x ≠ 0) :
    LinearIndependent K ![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  -- a relation `a f² + b f g + c g² = 0` is a quadratic form `Q` vanishing along `(f, g)`
  have ht (t : 𝕜) : c 0 * f t ^ 2 + c 1 * (f t * g t) + c 2 * g t ^ 2 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun hc t
  -- differentiating at `x`: `B(v, w) = 0` for `v = (f x, g x)`, `w = (f' x, g' x)`
  have h1 : c 0 * (2 * f x * deriv f x) + c 1 * (deriv f x * g x + f x * deriv g x) +
      c 2 * (2 * g x * deriv g x) = 0 := by
    have hd : HasDerivAt (fun t => c 0 * (f t * f t) + c 1 * (f t * g t) + c 2 * (g t * g t))
        _ x := (((hf.hasDerivAt.mul hf.hasDerivAt).const_mul (c 0)).add
      ((hf.hasDerivAt.mul hg.hasDerivAt).const_mul (c 1))).add
      ((hg.hasDerivAt.mul hg.hasDerivAt).const_mul (c 2))
    have hφ : (fun t => c 0 * (f t * f t) + c 1 * (f t * g t) + c 2 * (g t * g t)) =
        fun _ => 0 := funext fun t => by simpa [sq] using ht t
    rw [hφ] at hd
    linear_combination -(hasDerivAt_const x (0 : K)).unique hd
  -- a point `t` where the numerator `f x g t - g x f t` of the `w`-coordinate of `(f t, g t)`
  -- does not vanish
  obtain ⟨t, hDt⟩ : ∃ t, f x * g t - g x * f t ≠ 0 := by
    by_contra! hD
    have hD' : (fun t => f x * g t - g x * f t) = fun _ => 0 := funext hD
    have hd : HasDerivAt (fun t => f x * g t - g x * f t) _ x :=
      (hg.hasDerivAt.const_mul (f x)).sub (hf.hasDerivAt.const_mul (g x))
    rw [hD'] at hd
    exact hW (by linear_combination ((hasDerivAt_const x (0 : K)).unique hd).symm)
  -- the relations at `x`, for the derivative at `x`, and at `t` form a nonsingular system
  let M : Matrix (Fin 3) (Fin 3) K :=
    !![f x ^ 2, f x * g x, g x ^ 2;
      2 * f x * deriv f x, deriv f x * g x + f x * deriv g x, 2 * g x * deriv g x;
      f t ^ 2, f t * g t, g t ^ 2]
  have hM : M.det = (f x * deriv g x - deriv f x * g x) * (f x * g t - g x * f t) ^ 2 := by
    simp [M, Matrix.det_fin_three]
    ring
  have hMc : M *ᵥ c = 0 := by
    ext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using ht x
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h1
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using ht t
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hM ▸ mul_ne_zero hW (pow_ne_zero 2 hDt)) hMc)

end TauCeti
