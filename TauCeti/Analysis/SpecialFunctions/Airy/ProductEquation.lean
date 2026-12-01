/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.SymmetricSquare
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.SpecialFunctions.Airy.Equation

/-!
# The product equation of Airy's equation

If `f` and `g` are entire solutions of Airy's equation `w'' = z w`, then their product
`w = f g` solves the third-order linear equation

$$w''' - 4 z w' - 2 w = 0$$

(DLMF 9.11.1). Differentiating this equation `n` times gives
`w^{(n+3)}(z) = 4 z w^{(n+1)}(z) + (4 n + 2) w^{(n)}(z)`, so at the origin the derivatives of
an entire solution satisfy `w^{(n+3)}(0) = (4 n + 2) w^{(n)}(0)`. An entire solution is
therefore determined by `w(0)`, `w'(0)` and `w''(0)`: its Taylor series at the origin is fixed
by them.

The Wronskian of `f²`, `f g` and `g²`, the determinant of the matrix of their values and first
two derivatives, is `2 𝒲³`, where `𝒲 = f g' - f' g`
(`TauCeti.det_iteratedDeriv_sq_mul_sq`). For `Ai` and `Bi`, with `𝒲 = 1/π`, it is `2/π³`
(DLMF 9.11.2). When `𝒲 ≠ 0` at the origin this matrix is invertible there, so a combination of
`f²`, `f g` and `g²` matches any prescribed `w(0)`, `w'(0)` and `w''(0)`. Writing the product
equation as a `TauCeti.LinearEquation` on `ℂ`, whose solutions form a vector space and are
determined by their initial values, and with the linear independence of `f²`, `f g`, `g²`
(`TauCeti.linearIndependent_sq_mul_sq`), these three functions form a basis of the entire
solutions of the product equation.

## Main results

* `TauCeti.productEquation_mul_of_airy_ode`: the product of two entire solutions of Airy's
  equation solves `w''' - 4 z w' - 2 w = 0` (DLMF 9.11.1).
* `TauCeti.iteratedDeriv_add_three_of_productEquation`: the differentiated equation
  `w^{(n+3)}(z) = 4 z w^{(n+1)}(z) + (4 n + 2) w^{(n)}(z)`.
* `TauCeti.eq_of_productEquation`: two entire solutions with the same `w(0)`, `w'(0)` and
  `w''(0)` are equal.
* `TauCeti.wronskian_airyAi_sq_airyAi_mul_airyBi_airyBi_sq`: the Wronskian of `Ai²`, `Ai Bi`
  and `Bi²` is `2/π³` (DLMF 9.11.2).
* `TauCeti.exists_iterate_deriv_product_combination_eq`: for entire `f`, `g` with `𝒲 ≠ 0` at
  the origin, a combination of `f²`, `f g` and `g²` takes any prescribed `w(0)`, `w'(0)`,
  `w''(0)`.
* `TauCeti.exists_eq_product_combination_of_productEquation`: for entire solutions `f`, `g` of
  Airy's equation with `𝒲 ≠ 0` at the origin, every entire solution of the product equation is
  a combination of `f²`, `f g` and `g²`.
* `TauCeti.linearIndependent_airyAi_sq_airyAi_mul_airyBi_airyBi_sq`,
  `TauCeti.exists_eq_airy_product_combination_of_productEquation`: `Ai²`, `Ai Bi` and `Bi²`
  form a basis of the entire solutions of the product equation.

## References

* NIST Digital Library of Mathematical Functions, §9.11(i), <https://dlmf.nist.gov/9.11.i>.

The proof of DLMF 9.11.1 is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMFMathlib/Analysis/ODE/SymmetricSquare.lean`
and `DLMF/Airy/Products.lean`, and that of DLMF 9.11.2 from `airy_product_wronskian` in
`DLMF/Airy/Products.lean`; the uniqueness and basis proofs are new.
-/

public section

open scoped Real

namespace TauCeti

/-- If `f` and `g` are entire solutions of Airy's equation `w'' = z w`, then their product
`w = f g` satisfies `w''' - 4 z w' - 2 w = 0` (DLMF 9.11.1). -/
theorem productEquation_mul_of_airy_ode {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfe : ∀ z, deriv^[2] f z = z * f z)
    (hge : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    deriv^[3] (fun t => f t * g t) z - 4 * z * deriv (fun t => f t * g t) z -
      2 * (f z * g z) = 0 := by
  have hf' := hasDerivAt_deriv_of_airy_ode hf hfe
  have hg' := hasDerivAt_deriv_of_airy_ode hg hge
  have hd1 : deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
    funext fun t => ((hf t).hasDerivAt.mul (hg t).hasDerivAt).deriv
  have hd2 : deriv (deriv fun t => f t * g t) =
      fun t => 2 * t * (f t * g t) + 2 * (deriv f t * deriv g t) := by
    rw [hd1]
    funext t
    exact (((hf' t).mul (hg t).hasDerivAt).add ((hf t).hasDerivAt.mul (hg' t))).deriv.trans
      (by ring)
  have hd3 : deriv (fun t => 2 * t * (f t * g t) + 2 * (deriv f t * deriv g t)) z =
      2 * (f z * g z) + 4 * z * (deriv f z * g z + f z * deriv g z) :=
    ((((hasDerivAt_id' z).const_mul 2).mul ((hf z).hasDerivAt.mul (hg z).hasDerivAt)).add
      (((hf' z).mul (hg' z)).const_mul 2)).deriv.trans (by rw [Pi.mul_apply]; ring)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, hd2, hd1,
    hd3]
  ring

/-- Differentiating `w''' - 4 z w' - 2 w = 0` `n` times: for an entire solution `w`,
`w^{(n+3)}(z) = 4 z w^{(n+1)}(z) + (4 n + 2) w^{(n)}(z)`. -/
theorem iteratedDeriv_add_three_of_productEquation {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hwe : ∀ z, deriv^[3] w z - 4 * z * deriv w z - 2 * w z = 0) (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 3) w z =
      4 * z * iteratedDeriv (n + 1) w z + (4 * n + 2) * iteratedDeriv n w z := by
  induction n generalizing z with
  | zero =>
    simp only [zero_add, iteratedDeriv_eq_iterate, Function.iterate_one,
      Function.iterate_zero_apply, Nat.cast_zero]
    linear_combination hwe z
  | succ n ih =>
    have hd (k : ℕ) (t : ℂ) : HasDerivAt (iteratedDeriv k w) (iteratedDeriv (k + 1) w t) t := by
      rw [iteratedDeriv_succ]
      exact ((hw.contDiff.differentiable_iteratedDeriv' k) t).hasDerivAt
    rw [Nat.add_right_comm n 1 3, iteratedDeriv_succ, funext ih]
    refine ((((hasDerivAt_id z).const_mul 4).mul (hd (n + 1) z)).add
      ((hd n z).const_mul (4 * (n : ℂ) + 2))).deriv.trans ?_
    simp only [id, Nat.cast_add, Nat.cast_one]
    ring

/-- An entire solution of `w''' - 4 z w' - 2 w = 0` is determined by `w(0)`, `w'(0)` and
`w''(0)` (DLMF §9.11(i)). -/
theorem eq_of_productEquation {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfe : ∀ z, deriv^[3] f z - 4 * z * deriv f z - 2 * f z = 0)
    (hge : ∀ z, deriv^[3] g z - 4 * z * deriv g z - 2 * g z = 0)
    (h₀ : f 0 = g 0) (h₁ : deriv f 0 = deriv g 0) (h₂ : deriv^[2] f 0 = deriv^[2] g 0) :
    f = g := by
  have hsub (n : ℕ) (z : ℂ) : deriv^[n] (f - g) z = deriv^[n] f z - deriv^[n] g z := by
    simp only [← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt
  have hw := hf.sub hg
  have hwe (z : ℂ) : deriv^[3] (f - g) z - 4 * z * deriv (f - g) z - 2 * (f - g) z = 0 := by
    rw [hsub, ← Function.iterate_one deriv, hsub, Function.iterate_one, Pi.sub_apply]
    linear_combination hfe z - hge z
  have h0 (n : ℕ) : iteratedDeriv n (f - g) 0 = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [h₀]
      | 1, _ => rw [iteratedDeriv_eq_iterate, hsub, Function.iterate_one, h₁, sub_self]
      | 2, _ => rw [iteratedDeriv_eq_iterate, hsub, h₂, sub_self]
      | n + 3, ih =>
        rw [iteratedDeriv_add_three_of_productEquation hw hwe, ih n (by omega)]
        ring
  funext z
  rw [← sub_eq_zero, ← Pi.sub_apply, ← Complex.taylorSeries_eq_of_entire' 0 z hw]
  simp [h0]

/-- **The Wronskian** of `Ai²`, `Ai Bi` and `Bi²`, the determinant of the matrix of their values
and first two derivatives, is `2/π³` (DLMF 9.11.2). -/
@[simp]
theorem wronskian_airyAi_sq_airyAi_mul_airyBi_airyBi_sq (z : ℂ) :
    (Matrix.of fun i j : Fin 3 => iteratedDeriv i
      (![fun t => airyAi t ^ 2, fun t => airyAi t * airyBi t, fun t => airyBi t ^ 2] j) z).det =
      2 / π ^ 3 := by
  rw [det_iteratedDeriv_sq_mul_sq differentiable_airyAi.contDiff.contDiffAt
    differentiable_airyBi.contDiff.contDiffAt, wronskian_airyAi_airyBi]
  ring

/-- **Matching initial values.** If `f` and `g` are entire with nonzero Wronskian `f g' - f' g` at
the origin, then for every prescribed `w(0)`, `w'(0)`, `w''(0)`, given as `v : Fin 3 → ℂ`, some
linear combination of `f²`, `f g` and `g²` takes these initial values. -/
theorem exists_iterate_deriv_product_combination_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hW : f 0 * deriv g 0 - deriv f 0 * g 0 ≠ 0) (v : Fin 3 → ℂ) :
    ∃ a b c : ℂ, ∀ i : Fin 3,
      deriv^[i] (fun z => a * f z ^ 2 + b * (f z * g z) + c * g z ^ 2) 0 = v i := by
  set u : Fin 3 → ℂ → ℂ := ![fun t => f t ^ 2, fun t => f t * g t, fun t => g t ^ 2] with hu_def
  have hu (j : Fin 3) : Differentiable ℂ (u j) := by
    fin_cases j <;>
      simp only [hu_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  have hM : (Matrix.of fun i j : Fin 3 => iteratedDeriv i (u j) 0).det ≠ 0 := by
    rw [det_iteratedDeriv_sq_mul_sq hf.contDiff.contDiffAt hg.contDiff.contDiffAt]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hW)
  -- the coefficients solve the linear system given by the nonsingular Wronskian matrix at `0`
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hM.isUnit) v
  have hcomb : (fun z => c 0 * f z ^ 2 + c 1 * (f z * g z) + c 2 * g z ^ 2) = ∑ j, c j • u j :=
    funext fun z => by simp [hu_def, Fin.sum_univ_three]
  refine ⟨c 0, c 1, c 2, fun i => ?_⟩
  rw [← iteratedDeriv_eq_iterate, hcomb,
    iteratedDeriv_sum fun j _ => ((hu j).const_smul (c j)).contDiff.contDiffAt, ← hc,
    Matrix.mulVec_eq_sum]
  simp only [iteratedDeriv_const_smul_field, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.transpose_apply, Matrix.of_apply,
    mul_comm]

/-- If `f` and `g` are entire solutions of Airy's equation with nonzero Wronskian
`f g' - f' g` at the origin, then every entire solution of `w''' - 4 z w' - 2 w = 0` is a linear
combination of `f²`, `f g` and `g²`. -/
theorem exists_eq_product_combination_of_productEquation {f g w : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hfe : ∀ z, deriv^[2] f z = z * f z)
    (hge : ∀ z, deriv^[2] g z = z * g z) (hW : f 0 * deriv g 0 - deriv f 0 * g 0 ≠ 0)
    (hw : Differentiable ℂ w) (hwe : ∀ z, deriv^[3] w z - 4 * z * deriv w z - 2 * w z = 0) :
    ∃ a b c : ℂ, w = fun z => a * f z ^ 2 + b * (f z * g z) + c * g z ^ 2 := by
  -- the product equation as a monic linear equation `y''' - 4 z y' - 2 y = 0` on `ℂ`
  let E : LinearEquation ⊤ 3 :=
    ⟨three_pos, ![HolomorphicFunctions.of ⊤ (fun _ => -2) (differentiableOn_const _),
      HolomorphicFunctions.of ⊤ (fun z => -4 * z) (by fun_prop), 0]⟩
  have hE {y : ℂ → ℂ} (hy : Differentiable ℂ y)
      (hye : ∀ z, deriv^[3] y z - 4 * z * deriv y z - 2 * y z = 0) : E.IsSolution y := by
    refine (E.isSolution_iff y).mpr
      ⟨hy.differentiableOn.analyticOnNhd (TopologicalSpace.Opens.isOpen ⊤), fun z hz => ?_⟩
    simp only [E, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
      Fin.val_two, HolomorphicFunctions.extend_of _ hz, HolomorphicFunctions.extend_zero,
      Pi.zero_apply, zero_mul, add_zero, iteratedDeriv_eq_iterate, Function.iterate_zero_apply,
      Function.iterate_one]
    linear_combination hye z
  have hprod {p q : ℂ → ℂ} (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
      (hpe : ∀ z, deriv^[2] p z = z * p z) (hqe : ∀ z, deriv^[2] q z = z * q z) :
      E.IsSolution fun t => p t * q t :=
    hE (hp.mul hq) (productEquation_mul_of_airy_ode hp hq hpe hqe)
  obtain ⟨a, b, c, h⟩ := exists_iterate_deriv_product_combination_eq hf hg hW
    ![w 0, deriv w 0, deriv^[2] w 0]
  -- the combination solves `E`, since the solutions of `E` form a vector space
  have hsum : E.IsSolution fun z => a * f z ^ 2 + b * (f z * g z) + c * g z ^ 2 := by
    have hcomb : (fun z => a * f z ^ 2 + b * (f z * g z) + c * g z ^ 2) =
        a • (fun t => f t * f t) + b • (fun t => f t * g t) + c • (fun t => g t * g t) :=
      funext fun z => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
    rw [hcomb]
    exact (((hprod hf hf hfe hfe).const_smul a).add ((hprod hf hg hfe hge).const_smul b)).add
      ((hprod hg hg hge hge).const_smul c)
  -- both solve `E` and have the same initial values at `0`
  refine ⟨a, b, c, funext fun z => (hE hw hwe).eqOn_of_isPreconnected hsum
    (by simpa using isPreconnected_univ) (a := 0) trivial (fun j hj => ?_) (Set.mem_univ z)⟩
  have hj' := h ⟨j, hj⟩
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, hj']
  interval_cases j <;> simp

/-- `Ai²`, `Ai Bi` and `Bi²` are linearly independent. -/
theorem linearIndependent_airyAi_sq_airyAi_mul_airyBi_airyBi_sq :
    LinearIndependent ℂ
      ![fun t => airyAi t ^ 2, fun t => airyAi t * airyBi t, fun t => airyBi t ^ 2] :=
  linearIndependent_sq_mul_sq (differentiable_airyAi 0) (differentiable_airyBi 0)
    (by rw [wronskian_airyAi_airyBi]; simp [Real.pi_ne_zero])

/-- **The basis of the product equation**: every entire solution of `w''' - 4 z w' - 2 w = 0`
(DLMF 9.11.1) is a linear combination of `Ai²`, `Ai Bi` and `Bi²`. With their linear
independence, `TauCeti.linearIndependent_airyAi_sq_airyAi_mul_airyBi_airyBi_sq`, they form a
basis of the entire solutions. -/
theorem exists_eq_airy_product_combination_of_productEquation {w : ℂ → ℂ}
    (hw : Differentiable ℂ w) (hwe : ∀ z, deriv^[3] w z - 4 * z * deriv w z - 2 * w z = 0) :
    ∃ a b c : ℂ, w = fun z => a * airyAi z ^ 2 + b * (airyAi z * airyBi z) + c * airyBi z ^ 2 :=
  exists_eq_product_combination_of_productEquation differentiable_airyAi differentiable_airyBi
    airyAi_ode airyBi_ode (by rw [wronskian_airyAi_airyBi]; simp [Real.pi_ne_zero]) hw hwe

end TauCeti
