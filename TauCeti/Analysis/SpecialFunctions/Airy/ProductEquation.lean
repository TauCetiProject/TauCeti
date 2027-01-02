/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.IteratedDeriv.SymmetricSquare
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Field.AtInfinity
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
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
`f²`, `f g` and `g²` matches any prescribed `w(0)`, `w'(0)` and `w''(0)`
(`TauCeti.exists_iteratedDeriv_sq_mul_sq_combination_eq`). Writing the product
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
* `TauCeti.exists_eq_product_combination_of_productEquation`: for entire solutions `f`, `g` of
  Airy's equation with `𝒲 ≠ 0` at the origin, every entire solution of the product equation is
  a combination of `f²`, `f g` and `g²`.
* `TauCeti.linearIndependent_airyAi_sq_airyAi_mul_airyBi_airyBi_sq`,
  `TauCeti.exists_eq_airy_product_combination_of_productEquation`: `Ai²`, `Ai Bi` and `Bi²`
  form a basis of the entire solutions of the product equation.
* `TauCeti.productEquation_firstIntegral_eq`: for a solution on `ℝ` or `ℂ`, the first integral
  `2 w w'' - w' ^ 2 - 4 x w ^ 2` is constant.
* `TauCeti.productEquation_firstIntegral_eq_zero`,
  `TauCeti.eq_zero_of_productEquation_of_tendsto`: for a real solution on `ℝ` with `x w → 0` at
  `+∞`, the first integral vanishes; if also `w 0 = 0`, then `w = 0`.
* `TauCeti.tendsto_deriv_of_productEquation`: for a real solution on `ℝ`, `w → 0` at `+∞` implies
  `w' → 0`.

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
  obtain ⟨a, b, c, h⟩ := exists_iteratedDeriv_sq_mul_sq_combination_eq hf.contDiff.contDiffAt
    hg.contDiff.contDiffAt hW ![w 0, deriv w 0, iteratedDeriv 2 w 0]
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
  rw [h ⟨j, hj⟩]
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

/-! ### The first integral -/

/-- **The first integral of the product equation.** For a solution `w` of `w''' = 4 x w' + 2 w`
(DLMF 9.11.1) on `ℝ` or `ℂ`, with derivatives `w₁ = w'` and `w₂ = w''`, the quadratic expression
`2 w w'' - w' ^ 2 - 4 x w ^ 2` takes equal values at any two points. -/
theorem productEquation_firstIntegral_eq {𝕜 : Type*} [RCLike 𝕜] {w w₁ w₂ : 𝕜 → 𝕜}
    (h₀ : ∀ x, HasDerivAt w (w₁ x) x) (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x) (x y : 𝕜) :
    2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x =
      2 * w y * w₂ y - w₁ y ^ 2 - 4 * (y * w y) * w y := by
  have hd (z : 𝕜) : HasDerivAt
      (fun x ↦ 2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x) 0 z := by
    refine ((((h₀ z).const_mul 2).fun_mul (h₂ z)).fun_sub ((h₁ z).fun_pow 2)).fun_sub
      ((((hasDerivAt_id z).fun_mul (h₀ z)).const_mul 4).fun_mul (h₀ z)) |>.congr_deriv ?_
    simp only [id]
    ring
  exact is_const_of_deriv_eq_zero (fun z ↦ (hd z).differentiableAt) (fun z ↦ (hd z).deriv) x y

/-! ### Real solutions that decrease at infinity -/

section Decay

open Filter Set
open scoped Matrix Topology

/-- If a real solution `w` of the product equation tends to zero at `+∞`, then for `ε > 0` the
derivative `w₁ = w'` is eventually at most `ε`: it is small somewhere in every interval of length
one, and at a local maximum of `w₁` the equation gives `4 x w₁ + 2 w ≤ 0`. -/
private theorem eventually_deriv_le_of_productEquation {w w₁ w₂ : ℝ → ℝ}
    (h₀ : ∀ x, HasDerivAt w (w₁ x) x) (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x) (l₀ : Tendsto w atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, w₁ x ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (l₀.eventually (Ioo_mem_nhds (neg_neg_of_pos (half_pos hε)) (half_pos hε)))
  -- the mean value theorem on an interval of length one
  have hs (a : ℝ) (ha : N ≤ a) : ∃ ξ ∈ Ioo a (a + 1), w₁ ξ ≤ ε := by
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope w w₁ (lt_add_one a)
      (fun x _ ↦ (h₀ x).continuousAt.continuousWithinAt) fun x _ ↦ h₀ x
    rw [add_sub_cancel_left, div_one] at h
    exact ⟨ξ, hξ, by linarith [(hN a ha).1, (hN (a + 1) (by linarith)).2]⟩
  filter_upwards [eventually_ge_atTop (max N 1 + 1)] with x hx
  have hNx : N ≤ x - 1 := by linarith [le_max_left N 1]
  have h1x : 1 ≤ x - 1 := by linarith [le_max_right N 1]
  obtain ⟨a, ha, hwa⟩ := hs (x - 1) hNx
  obtain ⟨b, hb, hwb⟩ := hs x (by linarith)
  rw [sub_add_cancel] at ha
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (ha.2.trans hb.1).le)
    (f := w₁) fun y _ ↦ (h₁ y).continuousAt.continuousWithinAt
  refine (hmax ⟨ha.2.le, hb.1.le⟩).trans (le_of_not_gt fun hlt ↦ ?_)
  have hma : a < m := hm.1.lt_of_ne fun h ↦ hlt.not_ge (h ▸ hwa)
  have hmb : m < b := hm.2.lt_of_ne fun h ↦ hlt.not_ge (h ▸ hwb)
  have h := deriv_deriv_nonpos_of_isLocalMax (h₁ m).continuousAt
    (hmax.isLocalMax (Icc_mem_nhds hma hmb))
  rw [funext fun y ↦ (h₁ y).deriv, (h₂ m).deriv] at h
  nlinarith [(hN m (by linarith [ha.1])).1, ha.1]

/-- For a real solution `w` of `w''' = 4 x w' + 2 w` (DLMF 9.11.1) on `ℝ`, with derivatives
`w₁ = w'` and `w₂ = w''`: if `w` tends to zero at `+∞`, then so does `w'`. -/
theorem tendsto_deriv_of_productEquation {w w₁ w₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt w (w₁ x) x)
    (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x) (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x)
    (l₀ : Tendsto w atTop (𝓝 0)) : Tendsto w₁ atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [eventually_deriv_le_of_productEquation h₀ h₁ h₂ l₀ (half_pos hε),
    eventually_deriv_le_of_productEquation (fun x ↦ (h₀ x).fun_neg) (fun x ↦ (h₁ x).fun_neg)
      (fun x ↦ (h₂ x).fun_neg.congr_deriv (by ring)) (by simpa using l₀.neg) (half_pos hε)]
    with x hx hx'
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor <;> linarith

/-- For a real solution `w` of `w''' = 4 x w' + 2 w` (DLMF 9.11.1) on `ℝ`, with derivatives
`w₁ = w'` and `w₂ = w''`, the first integral `2 w w'' - w' ^ 2 - 4 x w ^ 2`, which is constant by
`TauCeti.productEquation_firstIntegral_eq`, is zero if `x w` tends to zero at `+∞`. -/
theorem productEquation_firstIntegral_eq_zero {w w₁ w₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt w (w₁ x) x)
    (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x) (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x)
    (lx : Tendsto (fun x ↦ x * w x) atTop (𝓝 0)) (x : ℝ) :
    2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x = 0 := by
  have l₀ : Tendsto w atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_mul_cobounded IsOrderBornology.atTop_le_cobounded lx
  have l₁ := tendsto_deriv_of_productEquation h₀ h₁ h₂ l₀
  set C := 2 * w x * w₂ x - w₁ x ^ 2 - 4 * (x * w x) * w x with hC
  -- `2 w w'` tends to zero and its derivative tends to `C`
  have hd (y : ℝ) : HasDerivAt (fun y ↦ 2 * (w y * w₁ y))
      (3 * w₁ y ^ 2 + 4 * (y * w y) * w y + C) y := by
    refine (((h₀ y).fun_mul (h₁ y)).const_mul 2).congr_deriv ?_
    rw [hC, productEquation_firstIntegral_eq h₀ h₁ h₂ x y]
    ring
  have hlim : Tendsto (fun y ↦ 3 * w₁ y ^ 2 + 4 * (y * w y) * w y + C) atTop (𝓝 C) := by
    simpa using (((l₁.pow 2).const_mul 3).add ((lx.const_mul 4).mul l₀)).add_const C
  have h := tendsto_inv_smul_atTop_of_tendsto_deriv (.of_forall hd) hlim
  exact tendsto_nhds_unique h
    (by simpa using tendsto_inv_atTop_zero.mul ((l₀.mul l₁).const_mul 2))

/-- **Uniqueness for decaying real solutions of the product equation.** A real solution `w` of
`w''' = 4 x w' + 2 w` (DLMF 9.11.1) on `ℝ`, with derivatives `w₁ = w'` and `w₂ = w''`, such that
`w 0 = 0` and `x w` tends to zero at `+∞`, is zero. -/
theorem eq_zero_of_productEquation_of_tendsto {w w₁ w₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt w (w₁ x) x)
    (h₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (4 * x * w₁ x + 2 * w x) x) (hw : w 0 = 0)
    (lx : Tendsto (fun x ↦ x * w x) atTop (𝓝 0)) : w = 0 := by
  have hE := productEquation_firstIntegral_eq_zero h₀ h₁ h₂ lx
  have l₀ : Tendsto w atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_mul_cobounded IsOrderBornology.atTop_le_cobounded lx
  have l₁ := tendsto_deriv_of_productEquation h₀ h₁ h₂ l₀
  -- Hence `w * w'` is monotone on `[0, ∞)`; it is zero at `0` and tends to zero.
  have hd (x : ℝ) : HasDerivAt (fun x ↦ w x * w₁ x) (w₁ x * w₁ x + w x * w₂ x) x :=
    (h₀ x).fun_mul (h₁ x)
  have hmono : MonotoneOn (fun x ↦ w x * w₁ x) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        nlinarith [hE x, mul_nonneg (mem_Ioi.1 hx).le (sq_nonneg (w x)), sq_nonneg (w₁ x)]
  have hzero : ∀ x ∈ Ici (0 : ℝ), w x * w₁ x = 0 := fun x hx ↦ by
    refine le_antisymm ?_ (by simpa [hw] using hmono self_mem_Ici hx hx)
    refine ge_of_tendsto (by simpa using l₀.mul l₁) ?_
    filter_upwards [eventually_ge_atTop x] with y hy using hmono hx (mem_Ici.2 (hx.trans hy)) hy
  -- Hence `w ^ 2` is constant on `[0, ∞)`, with value `0`.
  have hw0 : ∀ x ∈ Ici (0 : ℝ), w x = 0 := fun x hx ↦ by
    have h := isPreconnected_Ici.eq_of_hasDerivWithinAt_zero (f := fun x ↦ w x ^ 2)
      (fun y hy ↦ (((h₀ y).fun_pow 2).congr_deriv (by
        simpa [mul_assoc] using hzero y hy)).hasDerivWithinAt) hx self_mem_Ici
    simpa [hw] using h
  -- The initial data at `1` are zero, and the linear equation has unique solutions.
  have e₀ : ∀ x ∈ Ioi (0 : ℝ), w₁ x = 0 := fun x hx ↦
    (h₀ x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hw0 y (mem_Ioi.1 hy).le))
  have e₁ : ∀ x ∈ Ioi (0 : ℝ), w₂ x = 0 := fun x hx ↦
    (h₁ x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) e₀))
  have huniq := isOpen_univ.eqOn_of_hasDerivAt_mulVec isPreconnected_univ
    (M := fun x : ℝ ↦ !![0, 1, 0; 0, 0, 1; 2, 4 * x, 0]) (v := fun x ↦ ![w x, w₁ x, w₂ x]) (w := 0)
    (fun i j ↦ Continuous.continuousOn (by
      fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_const_mul]))
    (fun x _ ↦ hasDerivAt_pi.2 fun i ↦ by
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₀ x
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h₁ x
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm] using h₂ x)
    (fun x _ ↦ by simp) (mem_univ 1)
    (by ext i; fin_cases i <;> simp [hw0 1 zero_le_one, e₀ 1 one_pos, e₁ 1 one_pos])
  exact funext fun x ↦ congrFun (huniq (mem_univ x)) 0

end Decay

end TauCeti
