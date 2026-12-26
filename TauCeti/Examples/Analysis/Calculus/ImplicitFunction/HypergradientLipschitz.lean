/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Algebra.Order.Field.DivOneAddSq
import TauCeti.Analysis.Real.Sqrt.DecimalBounds

/-!
# Examples: the Lipschitz constant of a bilevel hypergradient

Let `g, E : ℝ × ℝ → ℝ` be an inner loss, `μ`-strongly convex in the weight `w`, and an outer
loss, and let `w(λ)` minimize `g (λ, ·)`. The hypergradient is the derivative of
`F(λ) = E (λ, w(λ))`. If the partial derivatives `∂_λ E`, `∂_w E`, `∂²_λw g` and `∂²_ww g` are
Lipschitz in the weight with constants `L_fx`, `L_fy`, `L_gxy`, `L_gyy` and in the
hyperparameter with constants `L'_fx`, `L'_fy`, `L'_gxy`, `L'_gyy`, and `‖∂²_λw g‖ ≤ C_gxy`,
`‖∂_w E‖ ≤ C_fy`, then `F′` is Lipschitz with constant
`hypergradientLipschitzConst`, which reads, with `ℓ = C_gxy / μ`,

  `L'_fx + L_fx ℓ + (L'_gxy + L_gxy ℓ) C_fy / μ + C_gxy (L'_gyy + L_gyy ℓ) C_fy / μ² +`
  `ℓ (L'_fy + L_fy ℓ)`.

This general bound is background and is not proved in this file, which proves only the exact
comparison of the two constants and the four examples below.

Ghadimi and Wang (Lemma 2.2(c), (2.10)) print the constant `ghadimiWangConst`,
`(L'_fy + C) C_gxy / μ + L_fx + C_fy (L'_gxy C_fy / μ + L'_gyy C_gxy / μ²)` with
`C = L_fx + L_fy C_gxy / μ + C_fy (L_gxy / μ + L_gyy C_gxy / μ²)`. It has `L_fx` where `L'_fx`
belongs, and `C_fy²` where `C_fy` belongs:
`hypergradientLipschitzConst_sub_ghadimiWangConst` computes the difference of the two constants
exactly. This file evaluates the corrected constant on four one-dimensional examples, in which
the minimizer and the hypergradient have closed forms, and shows on the first two that Ghadimi and
Wang's constant fails.

* `PrintedConstant`: `E = λ²/2`, `g = w²/2`. Every constant of Ghadimi and Wang's assumptions may
  be taken `1/100`, except `μ = L_g = 1`, where `L_g`, the Lipschitz constant of `∂_w g` in the
  weight, does not enter the printed formula; their constant is then `1020401/10⁸`, but
  `F′(λ) = λ` has Lipschitz constant `1`, which is the corrected constant.
* `SquaredDefect`: `E = w/10`, `g = w²/2 − λ²w/2` on `[0, 1]`, where `∂_λ E = 0`, so that only
  the `C_fy²` defect acts. Their constant is `53/1000`, but `F′(λ) = λ/10`.
* `AffineInner`: `E = λ²/2 + w`, `g = 3w²/2 − 2λw`. Here `F′(λ) = λ + 2/3`, and the corrected
  constant is exactly its Lipschitz constant `1`.
* `VaryingHessian`: `g = h(w − λ/2)` with `h(u) = u²/2 + log(1 + u²)/4`, and
  `E = log(1 + w²)/2 + λ²/2`. All second derivatives of `g` vary. The constants are
  `μ = 15/16`, `C_gxy = 3/4`, `L_gyy = τ`, `L'_gyy = L_gxy = τ/2`, `L'_gxy = τ/4`, `C_fy = 1/2`,
  `L_fy = 1`, `L'_fx = 1`, `L_fx = L'_fy = 0` with `τ = 3/8 + √2/4 = max |h'''|`; the range of
  `h''` is exactly `[15/16, 3/2]`, and `|h'''|` attains `τ`. The best Lipschitz constant of
  `F′(λ) = λ(λ² + 5)/(λ² + 4)` is `5/4`, and the corrected constant `989/500 + 169√2/750` lies
  between `229/100` and `23/10`.

Partial derivatives are written as derivatives of the slices `g (λ, ·)` and `g (·, w)`.

## References

* S. Ghadimi, M. Wang, *Approximation methods for bilevel programming*, arXiv:1802.02246v1,
  2018, Lemma 2.2.
-/

public section

open Set Real

namespace TauCeti.Examples.HypergradientLipschitz

/-! ### The two constants -/

/-- The corrected form of Ghadimi and Wang's bound for the Lipschitz constant of the hypergradient
of a strongly convex bilevel problem,
`L'_fx + L_fx ℓ + (L'_gxy + L_gxy ℓ) C_fy / μ + C_gxy (L'_gyy + L_gyy ℓ) C_fy / μ² +
ℓ (L'_fy + L_fy ℓ)` with `ℓ = C_gxy / μ`. It is an upper bound, not in general the best
constant. The primed arguments are the Lipschitz constants of `∂_λ E`, `∂_w E`, `∂²_λw g` and
`∂²_ww g` in the hyperparameter, the unprimed ones those in the weight; `Cgxy` bounds `‖∂²_λw g‖`,
`Cfy` bounds `‖∂_w E‖`, and `μ` is the strong convexity modulus of `g` in the weight. -/
noncomputable def hypergradientLipschitzConst
    (Lfx Lfy Lgxy Lgyy Lfx' Lfy' Lgxy' Lgyy' Cgxy Cfy μ : ℝ) : ℝ :=
  Lfx' + Lfx * (Cgxy / μ) + (Lgxy' + Lgxy * (Cgxy / μ)) * Cfy / μ +
    Cgxy * (Lgyy' + Lgyy * (Cgxy / μ)) * Cfy / μ ^ 2 + Cgxy / μ * (Lfy' + Lfy * (Cgxy / μ))

/-- The formula of `hypergradientLipschitzConst`. -/
theorem hypergradientLipschitzConst_def (Lfx Lfy Lgxy Lgyy Lfx' Lfy' Lgxy' Lgyy' Cgxy Cfy μ : ℝ) :
    hypergradientLipschitzConst Lfx Lfy Lgxy Lgyy Lfx' Lfy' Lgxy' Lgyy' Cgxy Cfy μ =
      Lfx' + Lfx * (Cgxy / μ) + (Lgxy' + Lgxy * (Cgxy / μ)) * Cfy / μ +
        Cgxy * (Lgyy' + Lgyy * (Cgxy / μ)) * Cfy / μ ^ 2 + Cgxy / μ * (Lfy' + Lfy * (Cgxy / μ)) :=
  (rfl)

/-- The Lipschitz constant printed by Ghadimi and Wang (Lemma 2.2(c), (2.10)),
`(L'_fy + C) C_gxy / μ + L_fx + C_fy (L'_gxy C_fy / μ + L'_gyy C_gxy / μ²)`, where
`C = L_fx + L_fy C_gxy / μ + C_fy (L_gxy / μ + L_gyy C_gxy / μ²)` is the constant of their
Lemma 2.2(a). It does not involve `L'_fx`. -/
noncomputable def ghadimiWangConst (Lfx Lfy Lgxy Lgyy Lfy' Lgxy' Lgyy' Cgxy Cfy μ : ℝ) : ℝ :=
  (Lfy' + (Lfx + Lfy * Cgxy / μ + Cfy * (Lgxy / μ + Lgyy * Cgxy / μ ^ 2))) * Cgxy / μ + Lfx +
    Cfy * (Lgxy' * Cfy / μ + Lgyy' * Cgxy / μ ^ 2)

/-- The formula of `ghadimiWangConst`. -/
theorem ghadimiWangConst_def (Lfx Lfy Lgxy Lgyy Lfy' Lgxy' Lgyy' Cgxy Cfy μ : ℝ) :
    ghadimiWangConst Lfx Lfy Lgxy Lgyy Lfy' Lgxy' Lgyy' Cgxy Cfy μ =
      (Lfy' + (Lfx + Lfy * Cgxy / μ + Cfy * (Lgxy / μ + Lgyy * Cgxy / μ ^ 2))) * Cgxy / μ + Lfx +
        Cfy * (Lgxy' * Cfy / μ + Lgyy' * Cgxy / μ ^ 2) :=
  (rfl)

/-- The two constants differ exactly by `L'_fx − L_fx + L'_gxy C_fy (1 − C_fy) / μ`: Ghadimi and
Wang's constant has `L_fx` in place of `L'_fx`, and `C_fy²` in place of `C_fy` in the
`L'_gxy` term. -/
theorem hypergradientLipschitzConst_sub_ghadimiWangConst
    (Lfx Lfy Lgxy Lgyy Lfx' Lfy' Lgxy' Lgyy' Cgxy Cfy μ : ℝ) :
    hypergradientLipschitzConst Lfx Lfy Lgxy Lgyy Lfx' Lfy' Lgxy' Lgyy' Cgxy Cfy μ -
        ghadimiWangConst Lfx Lfy Lgxy Lgyy Lfy' Lgxy' Lgyy' Cgxy Cfy μ =
      Lfx' - Lfx + Lgxy' * Cfy * (1 - Cfy) / μ := by
  unfold hypergradientLipschitzConst ghadimiWangConst
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · field_simp
    ring

/-! ### Ghadimi and Wang's printed constant is false -/

namespace PrintedConstant

/-- The outer loss `E (λ, w) = λ²/2`. -/
noncomputable def E (p : ℝ × ℝ) : ℝ := p.1 ^ 2 / 2

/-- The inner loss `g (λ, w) = w²/2`. -/
noncomputable def g (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / 2

/-- The formula of `E`. -/
@[simp] theorem E_apply (l v : ℝ) : E (l, v) = l ^ 2 / 2 := (rfl)

/-- The formula of `g`. -/
@[simp] theorem g_apply (l v : ℝ) : g (l, v) = v ^ 2 / 2 := (rfl)

/-- Every slice `g (λ, ·)` is `1`-strongly convex. -/
theorem strongConvexOn_g (l : ℝ) : StrongConvexOn univ 1 fun v ↦ g (l, v) := by
  refine (strongConvexOn_iff_convex (E := ℝ)).mpr ?_
  convert convexOn_const (0 : ℝ) convex_univ using 1
  ext v
  simp only [g, Real.norm_eq_abs, sq_abs]
  ring

/-- The inner solution is `w(λ) = 0`. -/
theorem isMinOn_g (l : ℝ) : IsMinOn (fun v ↦ g (l, v)) univ 0 :=
  isMinOn_univ_iff.mpr fun v ↦ by simp only [g]; norm_num; positivity

/-- The weight derivative `∂_w g (λ, w) = w` does not depend on `λ`, so `∂²_λw g = 0`, and it
is `1`-Lipschitz in `w`, so `L_g = 1`. -/
theorem hasDerivAt_g_right (l v : ℝ) : HasDerivAt (fun v ↦ g (l, v)) v v := by
  simpa [g] using (hasDerivAt_pow 2 v).div_const 2

/-- The derivative `∂_λ E (λ, w) = λ` does not depend on `w`, so `L_fx = 0` and `L'_fx = 1`. -/
theorem hasDerivAt_E_left (l v : ℝ) : HasDerivAt (fun l ↦ E (l, v)) l l := by
  simpa using (hasDerivAt_pow 2 l).div_const 2

/-- The weight derivative of `E` is `∂_w E = 0`. -/
theorem hasDerivAt_E_right (l v : ℝ) : HasDerivAt (fun v ↦ E (l, v)) 0 v := by
  simpa using hasDerivAt_const v (l ^ 2 / 2)

/-- The hypergradient is `F′(λ) = λ`. -/
theorem deriv_E_zero (l : ℝ) : deriv (fun l ↦ E (l, 0)) l = l :=
  (hasDerivAt_E_left l 0).deriv

/-- With `μ = 1` and every other constant appearing in Ghadimi and Wang's formula equal to
`1/100`, their constant is `1020401/10⁸`. -/
theorem ghadimiWangConst_eq :
    ghadimiWangConst (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100)
      (1 / 100) (1 / 100) 1 = 1020401 / 10 ^ 8 := by
  norm_num [ghadimiWangConst]

/-- Ghadimi and Wang's constant is not a Lipschitz constant of the hypergradient. -/
theorem not_abs_deriv_sub_le_ghadimiWangConst :
    ¬∀ l l' : ℝ, |deriv (fun l ↦ E (l, 0)) l - deriv (fun l ↦ E (l, 0)) l'| ≤
      ghadimiWangConst (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100)
        (1 / 100) (1 / 100) 1 * |l - l'| := by
  intro h
  have := h 1 0
  simp only [deriv_E_zero, ghadimiWangConst_eq] at this
  norm_num at this

/-- With the true constants, `L'_fx = 1`, `μ = 1` and all others `0`, the corrected constant
is `1`. -/
theorem hypergradientLipschitzConst_eq :
    hypergradientLipschitzConst 0 0 0 0 1 0 0 0 0 0 1 = 1 := by
  norm_num [hypergradientLipschitzConst]

/-- The hypergradient has Lipschitz constant exactly `1`, the corrected constant. -/
theorem abs_deriv_sub (l l' : ℝ) :
    |deriv (fun l ↦ E (l, 0)) l - deriv (fun l ↦ E (l, 0)) l'| = |l - l'| := by
  simp only [deriv_E_zero]

end PrintedConstant

/-! ### The `C_fy²` defect alone -/

namespace SquaredDefect

/-- The outer loss `E (λ, w) = w/10`. -/
noncomputable def E (p : ℝ × ℝ) : ℝ := p.2 / 10

/-- The inner loss `g (λ, w) = w²/2 − λ²w/2`. -/
noncomputable def g (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / 2 - p.1 ^ 2 * p.2 / 2

/-- The inner solution `w(λ) = λ²/2`. -/
noncomputable def w (l : ℝ) : ℝ := l ^ 2 / 2

/-- The formula of `E`. -/
@[simp] theorem E_apply (l v : ℝ) : E (l, v) = v / 10 := (rfl)

/-- The formula of `g`. -/
@[simp] theorem g_apply (l v : ℝ) : g (l, v) = v ^ 2 / 2 - l ^ 2 * v / 2 := (rfl)

/-- The formula of `w`. -/
@[simp] theorem w_apply (l : ℝ) : w l = l ^ 2 / 2 := (rfl)

/-- Every slice `g (λ, ·)` is `1`-strongly convex. -/
theorem strongConvexOn_g (l : ℝ) : StrongConvexOn univ 1 fun v ↦ g (l, v) := by
  refine (strongConvexOn_iff_convex (E := ℝ)).mpr ?_
  convert (LinearMap.mul ℝ ℝ (-(l ^ 2 / 2))).convexOn convex_univ using 1
  ext v
  simp only [g, Real.norm_eq_abs, sq_abs, LinearMap.mul_apply']
  ring

/-- `w(λ) = λ²/2` minimizes `g (λ, ·)`. -/
theorem isMinOn_g (l : ℝ) : IsMinOn (fun v ↦ g (l, v)) univ (w l) :=
  isMinOn_univ_iff.mpr fun v ↦ by
    simp only [g, w]
    nlinarith [sq_nonneg (v - l ^ 2 / 2)]

/-- The weight derivative is `∂_w g (λ, w) = w − λ²/2`, so `∂²_ww g = 1`. -/
theorem hasDerivAt_g_right (l v : ℝ) :
    HasDerivAt (fun v ↦ g (l, v)) (v - l ^ 2 / 2) v := by
  have := ((hasDerivAt_pow 2 v).div_const 2).sub ((hasDerivAt_id' v).const_mul (l ^ 2 / 2))
  convert this using 1
  · ext v
    simp only [g, Pi.sub_apply]
    ring
  · simp

/-- The mixed derivative is `∂²_λw g (λ, w) = −λ`: on `[0, 1]` its norm is at most
`C_gxy = 1`, and it is `1`-Lipschitz in `λ`, so `L'_gxy = 1`. -/
theorem hasDerivAt_deriv_g_right_left (l v : ℝ) :
    HasDerivAt (fun l ↦ deriv (fun v ↦ g (l, v)) v) (-l) l := by
  rw [show (fun l ↦ deriv (fun v ↦ g (l, v)) v) = fun l ↦ v - l ^ 2 / 2 from
    funext fun l ↦ (hasDerivAt_g_right l v).deriv]
  convert ((hasDerivAt_pow 2 l).div_const 2).const_sub v using 1
  simp

/-- The weight derivative of `E` is `∂_w E = 1/10`, so `C_fy = 1/10`. -/
theorem hasDerivAt_E_right (l v : ℝ) : HasDerivAt (fun v ↦ E (l, v)) (1 / 10) v := by
  simpa using (hasDerivAt_id v).div_const 10

/-- The derivative of `E` in the hyperparameter is `∂_λ E = 0`. -/
theorem hasDerivAt_E_left (l v : ℝ) : HasDerivAt (fun l ↦ E (l, v)) 0 l := by
  simpa using hasDerivAt_const l (v / 10)

/-- The hypergradient is `F′(λ) = λ/10`. -/
theorem deriv_E_w (l : ℝ) : deriv (fun l ↦ E (l, w l)) l = l / 10 := by
  have := ((hasDerivAt_pow 2 l).div_const 2).div_const 10
  rw [show (fun l ↦ E (l, w l)) = fun l ↦ l ^ 2 / 2 / 10 by ext l; simp only [E_apply, w_apply],
    this.deriv]
  simp

/-- Ghadimi and Wang's constant, with `C_gxy = L'_gxy = 1`, `C_fy = 1/10`, `μ = 1` and every
other constant appearing in the formula equal to `1/100`, is `53/1000`. -/
theorem ghadimiWangConst_eq :
    ghadimiWangConst (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) 1 (1 / 100) 1 (1 / 10) 1 =
      53 / 1000 := by
  norm_num [ghadimiWangConst]

/-- On `[0, 1]`, Ghadimi and Wang's constant is not a Lipschitz constant of the
hypergradient. -/
theorem not_abs_deriv_sub_le_ghadimiWangConst :
    ¬∀ l ∈ Icc (0 : ℝ) 1, ∀ l' ∈ Icc (0 : ℝ) 1,
      |deriv (fun l ↦ E (l, w l)) l - deriv (fun l ↦ E (l, w l)) l'| ≤
        ghadimiWangConst (1 / 100) (1 / 100) (1 / 100) (1 / 100) (1 / 100) 1 (1 / 100) 1
          (1 / 10) 1 * |l - l'| := by
  intro h
  have := h 1 (by norm_num) 0 (by norm_num)
  simp only [deriv_E_w, ghadimiWangConst_eq] at this
  norm_num at this

/-- The corrected constant, with the same constants and the true `L'_fx = 0`, is `133/1000`. -/
theorem hypergradientLipschitzConst_eq :
    hypergradientLipschitzConst (1 / 100) (1 / 100) (1 / 100) (1 / 100) 0 (1 / 100) 1 (1 / 100)
      1 (1 / 10) 1 = 133 / 1000 := by
  norm_num [hypergradientLipschitzConst]

/-- The hypergradient has Lipschitz constant `1/10`, below the corrected constant. -/
theorem abs_deriv_sub (l l' : ℝ) :
    |deriv (fun l ↦ E (l, w l)) l - deriv (fun l ↦ E (l, w l)) l'| = |l - l'| / 10 := by
  rw [deriv_E_w, deriv_E_w, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)]

end SquaredDefect

/-! ### An affine inner solution -/

namespace AffineInner

/-- The outer loss `E (λ, w) = λ²/2 + w`. -/
noncomputable def E (p : ℝ × ℝ) : ℝ := p.1 ^ 2 / 2 + p.2

/-- The inner loss `g (λ, w) = 3w²/2 − 2λw`. -/
noncomputable def g (p : ℝ × ℝ) : ℝ := 3 * p.2 ^ 2 / 2 - 2 * p.1 * p.2

/-- The inner solution `w(λ) = 2λ/3`. -/
noncomputable def w (l : ℝ) : ℝ := 2 * l / 3

/-- The formula of `E`. -/
@[simp] theorem E_apply (l v : ℝ) : E (l, v) = l ^ 2 / 2 + v := (rfl)

/-- The formula of `g`. -/
@[simp] theorem g_apply (l v : ℝ) : g (l, v) = 3 * v ^ 2 / 2 - 2 * l * v := (rfl)

/-- The formula of `w`. -/
@[simp] theorem w_apply (l : ℝ) : w l = 2 * l / 3 := (rfl)

/-- Every slice `g (λ, ·)` is `3`-strongly convex. -/
theorem strongConvexOn_g (l : ℝ) : StrongConvexOn univ 3 fun v ↦ g (l, v) := by
  refine (strongConvexOn_iff_convex (E := ℝ)).mpr ?_
  convert (LinearMap.mul ℝ ℝ (-(2 * l))).convexOn convex_univ using 1
  ext v
  simp only [g, Real.norm_eq_abs, sq_abs, LinearMap.mul_apply']
  ring

/-- `w(λ) = 2λ/3` minimizes `g (λ, ·)`. -/
theorem isMinOn_g (l : ℝ) : IsMinOn (fun v ↦ g (l, v)) univ (w l) :=
  isMinOn_univ_iff.mpr fun v ↦ by
    simp only [g, w]
    nlinarith [sq_nonneg (v - 2 * l / 3)]

/-- The weight derivative is `∂_w g (λ, w) = 3w − 2λ`, so `∂²_ww g = 3` and
`∂²_λw g = −2`: `C_gxy = 2`. -/
theorem hasDerivAt_g_right (l v : ℝ) :
    HasDerivAt (fun v ↦ g (l, v)) (3 * v - 2 * l) v := by
  refine ((((hasDerivAt_pow 2 v).const_mul 3).div_const 2).sub
    ((hasDerivAt_id' v).const_mul (2 * l))).congr_deriv ?_
  norm_num
  ring

/-- The derivative of `E` in the hyperparameter is `∂_λ E (λ, w) = λ`, so `L'_fx = 1` and
`L_fx = 0`. -/
theorem hasDerivAt_E_left (l v : ℝ) : HasDerivAt (fun l ↦ E (l, v)) l l := by
  simpa using ((hasDerivAt_pow 2 l).div_const 2).add_const v

/-- The weight derivative of `E` is `∂_w E = 1`, so `C_fy = 1`. -/
theorem hasDerivAt_E_right (l v : ℝ) : HasDerivAt (fun v ↦ E (l, v)) 1 v := by
  simpa using (hasDerivAt_id' v).const_add (l ^ 2 / 2)

/-- The hypergradient is `F′(λ) = λ + 2/3`. -/
theorem deriv_E_w (l : ℝ) : deriv (fun l ↦ E (l, w l)) l = l + 2 / 3 := by
  have := ((hasDerivAt_pow 2 l).div_const 2).add ((hasDerivAt_id' l).const_mul (2 / 3))
  rw [show (fun l ↦ E (l, w l)) = (fun x ↦ x ^ 2 / 2) + fun y ↦ 2 / 3 * y by
    ext l; simp only [E_apply, w_apply, Pi.add_apply]; ring, this.deriv]
  simp

/-- The corrected constant, with `C_gxy = 2`, `μ = 3`, `C_fy = 1`, `L'_fx = 1` and the other
constants `0`, is `1`. -/
theorem hypergradientLipschitzConst_eq :
    hypergradientLipschitzConst 0 0 0 0 1 0 0 0 2 1 3 = 1 := by
  norm_num [hypergradientLipschitzConst]

/-- The hypergradient has Lipschitz constant exactly `1`, the corrected constant. -/
theorem abs_deriv_sub (l l' : ℝ) :
    |deriv (fun l ↦ E (l, w l)) l - deriv (fun l ↦ E (l, w l)) l'| = |l - l'| := by
  rw [deriv_E_w, deriv_E_w, add_sub_add_right_eq_sub]

end AffineInner

/-! ### Second derivatives that vary -/

namespace VaryingHessian

/-- The profile `h(u) = u²/2 + log(1 + u²)/4` of the inner loss. -/
noncomputable def h (u : ℝ) : ℝ := u ^ 2 / 2 + log (1 + u ^ 2) / 4

/-- The derivative `h′(u) = u + u/(2(1 + u²))`. -/
noncomputable def dh (u : ℝ) : ℝ := u + u / (2 * (1 + u ^ 2))

/-- The second derivative `h''(u) = 1 + (1 − u²)/(2(1 + u²)²)`. -/
noncomputable def d2h (u : ℝ) : ℝ := 1 + (1 - u ^ 2) / (2 * (1 + u ^ 2) ^ 2)

/-- The third derivative `h'''(u) = u(u² − 3)/(1 + u²)³`. -/
noncomputable def d3h (u : ℝ) : ℝ := u * (u ^ 2 - 3) / (1 + u ^ 2) ^ 3

/-- The bound `τ = 3/8 + √2/4` of `|h'''|`. -/
noncomputable def τ : ℝ := 3 / 8 + √2 / 4

/-- The outer loss `E (λ, w) = log(1 + w²)/2 + λ²/2`. -/
noncomputable def E (p : ℝ × ℝ) : ℝ := log (1 + p.2 ^ 2) / 2 + p.1 ^ 2 / 2

/-- The inner loss `g (λ, w) = h(w − λ/2)`. -/
noncomputable def g (p : ℝ × ℝ) : ℝ := h (p.2 - p.1 / 2)

/-- The inner solution `w(λ) = λ/2`. -/
noncomputable def w (l : ℝ) : ℝ := l / 2

/-- The formula of `h`. -/
theorem h_apply (u : ℝ) : h u = u ^ 2 / 2 + log (1 + u ^ 2) / 4 := (rfl)

/-- The formula of `dh`. -/
theorem dh_apply (u : ℝ) : dh u = u + u / (2 * (1 + u ^ 2)) := (rfl)

/-- The formula of `d2h`. -/
theorem d2h_apply (u : ℝ) : d2h u = 1 + (1 - u ^ 2) / (2 * (1 + u ^ 2) ^ 2) := (rfl)

/-- The formula of `d3h`. -/
theorem d3h_apply (u : ℝ) : d3h u = u * (u ^ 2 - 3) / (1 + u ^ 2) ^ 3 := (rfl)

/-- The value of `τ`. -/
theorem τ_def : τ = 3 / 8 + √2 / 4 := (rfl)

/-- The formula of `E`. -/
@[simp] theorem E_apply (l v : ℝ) : E (l, v) = log (1 + v ^ 2) / 2 + l ^ 2 / 2 := (rfl)

/-- The formula of `g`. -/
@[simp] theorem g_apply (l v : ℝ) : g (l, v) = h (v - l / 2) := (rfl)

/-- The formula of `w`. -/
@[simp] theorem w_apply (l : ℝ) : w l = l / 2 := (rfl)

/-- `h′` is the derivative of `h`. -/
theorem hasDerivAt_h (u : ℝ) : HasDerivAt h (dh u) u := by
  have h1 := ((hasDerivAt_pow 2 u).const_add 1).log (by positivity)
  refine (((hasDerivAt_pow 2 u).div_const 2).add (h1.div_const 4)).congr_deriv ?_
  have : 0 < 1 + u ^ 2 := by positivity
  simp only [dh]
  field_simp
  ring

/-- `h''` is the derivative of `h′`. -/
theorem hasDerivAt_dh (u : ℝ) : HasDerivAt dh (d2h u) u := by
  have h1 := (hasDerivAt_id' u).div (((hasDerivAt_pow 2 u).const_add 1).const_mul 2)
    (by positivity)
  refine ((hasDerivAt_id' u).add h1).congr_deriv ?_
  have : 0 < 1 + u ^ 2 := by positivity
  simp only [d2h]
  field_simp
  ring

/-- `h'''` is the derivative of `h''`. -/
theorem hasDerivAt_d2h (u : ℝ) : HasDerivAt d2h (d3h u) u := by
  have h1 := (((hasDerivAt_pow 2 u).const_sub 1).div
    ((((hasDerivAt_pow 2 u).const_add 1).pow 2).const_mul 2)
    (by simp only [Pi.pow_apply]; positivity)).const_add 1
  refine h1.congr_deriv ?_
  have : 0 < 1 + u ^ 2 := by positivity
  simp only [d3h, Pi.pow_apply]
  field_simp
  ring

/-- `h''` takes values in `[15/16, 3/2]`. -/
theorem d2h_mem_Icc (u : ℝ) : d2h u ∈ Icc (15 / 16) (3 / 2) := by
  simp only [d2h, mem_Icc]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u ^ 2 - 3)]
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg u]

/-- The maximum `3/2` of `h''` is attained at `0`. -/
theorem d2h_zero : d2h 0 = 3 / 2 := by norm_num [d2h]

/-- The minimum `15/16` of `h''` is attained at `√3`. -/
theorem d2h_sqrt_three : d2h √3 = 15 / 16 := by
  norm_num [d2h, Real.sq_sqrt]

/-- The polynomial inequality behind `|h'''| ≤ τ`: `8u(u² − 3) ≤ (3 + 2√2)(1 + u²)³`, with equality
at `u = 1 − √2`. -/
private theorem eight_mul_le (u : ℝ) :
    8 * (u * (u ^ 2 - 3)) ≤ (3 + 2 * √2) * (1 + u ^ 2) ^ 3 := by
  set s := √2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  -- the cofactor of the double root `1 − √2`, written as a sum of nonnegative terms
  have hq : 0 ≤ u ^ 2 * ((1 + s) * u - 1) ^ 2 +
      ((11 * u ^ 2 - 10 * u + 17) + s * (6 * u ^ 2 - 10 * u + 12)) := by
    have h1 : 0 ≤ 11 * u ^ 2 - 10 * u + 17 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : 0 ≤ 6 * u ^ 2 - 10 * u + 12 := by nlinarith [sq_nonneg (u - 1)]
    have := mul_nonneg hs0 h2
    positivity
  have key : (3 + 2 * s) * (1 + u ^ 2) ^ 3 - 8 * (u * (u ^ 2 - 3)) =
      (u - 1 + s) ^ 2 * (u ^ 2 * ((1 + s) * u - 1) ^ 2 +
        ((11 * u ^ 2 - 10 * u + 17) + s * (6 * u ^ 2 - 10 * u + 12))) := by
    linear_combination (7 - 12 * s - 34 * u + 10 * u * s + 20 * u ^ 2 - 6 * u ^ 2 * s -
      14 * u ^ 3 + 2 * u ^ 3 * s + 5 * u ^ 4 - 2 * u ^ 4 * s - 4 * u ^ 5 -
      (u - 1 + s) ^ 2 * u ^ 4) * hs
  nlinarith [mul_nonneg (sq_nonneg (u - 1 + s)) hq]

/-- `|h'''| ≤ τ`. -/
theorem abs_d3h_le (u : ℝ) : |d3h u| ≤ τ := by
  have hp : 0 < (1 + u ^ 2) ^ 3 := by positivity
  have h1 := eight_mul_le u
  have h2 := eight_mul_le (-u)
  rw [abs_le, d3h, τ, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith

/-- The bound `τ` of `|h'''|` is attained at `√2 − 1`. -/
theorem abs_d3h_sqrt_two_sub_one : |d3h (√2 - 1)| = τ := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (2 : ℝ) - √2 ≠ 0 := by linarith [Real.sqrt_two_lt_three_halves]
  have : d3h (√2 - 1) = -τ := by
    have h1 : 1 + (√2 - 1) ^ 2 = 2 * (2 - √2) := by linear_combination hs
    rw [d3h, h1, τ, div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero h2))]
    linear_combination (-2 * √2 ^ 2 + 10 * √2 - 13) * hs
  rw [this, abs_neg, abs_of_pos (by unfold τ; positivity)]

/-- `h''` is `τ`-Lipschitz. -/
theorem abs_d2h_sub_le (a b : ℝ) : |d2h a - d2h b| ≤ τ * |a - b| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_d2h x).hasDerivWithinAt) (fun x _ ↦ abs_d3h_le x) (mem_univ b)
    (mem_univ a)

/-- The weight derivative is `∂_w g (λ, w) = h′(w − λ/2)`. -/
theorem hasDerivAt_g_right (l v : ℝ) :
    HasDerivAt (fun v ↦ g (l, v)) (dh (v - l / 2)) v :=
  (hasDerivAt_h (v - l / 2)).comp_sub_const v (l / 2)

/-- The weight Hessian is `∂²_ww g (λ, w) = h''(w − λ/2)`. -/
theorem hasDerivAt_dh_right (l v : ℝ) :
    HasDerivAt (fun v ↦ dh (v - l / 2)) (d2h (v - l / 2)) v :=
  (hasDerivAt_dh (v - l / 2)).comp_sub_const v (l / 2)

/-- The mixed derivative is `∂²_λw g (λ, w) = −h''(w − λ/2)/2`. -/
theorem hasDerivAt_dh_left (l v : ℝ) :
    HasDerivAt (fun l ↦ dh (v - l / 2)) (-(d2h (v - l / 2) / 2)) l := by
  refine ((hasDerivAt_dh (v - l / 2)).comp l
    (((hasDerivAt_id' l).div_const 2).const_sub v)).congr_deriv ?_
  ring

/-- Every slice `g (λ, ·)` is `15/16`-strongly convex. -/
theorem strongConvexOn_g (l : ℝ) : StrongConvexOn univ (15 / 16) fun v ↦ g (l, v) := by
  refine (strongConvexOn_iff_convex (E := ℝ)).mpr ?_
  simp only [Real.norm_eq_abs, sq_abs]
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun v ↦ dh (v - l / 2) - 15 / 16 * v) (f'' := fun v ↦ d2h (v - l / 2) - 15 / 16)
    ?_ (fun v _ ↦ ?_) (fun v _ ↦ ?_) (fun v _ ↦ ?_)
  · exact fun v _ ↦ ((hasDerivAt_g_right l v).sub
      (((hasDerivAt_pow 2 v).const_mul (15 / 16 / 2)))).continuousAt.continuousWithinAt
  · refine (((hasDerivAt_g_right l v).sub
      ((hasDerivAt_pow 2 v).const_mul (15 / 16 / 2))).congr_deriv ?_).hasDerivWithinAt
    norm_num
    ring
  · exact (((hasDerivAt_dh_right l v).sub
      ((hasDerivAt_id' v).const_mul (15 / 16))).congr_deriv (by ring)).hasDerivWithinAt
  · simpa using (d2h_mem_Icc (v - l / 2)).1

/-- `w(λ) = λ/2` minimizes `g (λ, ·)`. -/
theorem isMinOn_g (l : ℝ) : IsMinOn (fun v ↦ g (l, v)) univ (w l) :=
  isMinOn_univ_iff.mpr fun v ↦ by
    have := Real.log_nonneg (by nlinarith [sq_nonneg (v - l / 2)] : (1 : ℝ) ≤ 1 + (v - l / 2) ^ 2)
    simp only [g, w, h, sub_self]
    norm_num
    positivity

/-- `|∂²_λw g| = h''/2 ≤ 3/4 = C_gxy`. -/
theorem abs_neg_d2h_div_two_le (u : ℝ) : |-(d2h u / 2)| ≤ 3 / 4 := by
  have := d2h_mem_Icc u
  rw [abs_neg, abs_of_pos (by linarith [this.1])]
  linarith [this.2]

/-- The weight Hessian `h''(w − λ/2)` is `τ`-Lipschitz in `w` (`L_gyy = τ`) and `τ/2`-Lipschitz
in `λ` (`L'_gyy = τ/2`). -/
theorem abs_d2h_sub_le_right_left (l l' v v' : ℝ) :
    |d2h (v - l / 2) - d2h (v' - l / 2)| ≤ τ * |v - v'| ∧
      |d2h (v - l / 2) - d2h (v - l' / 2)| ≤ τ / 2 * |l - l'| := by
  refine ⟨by simpa using abs_d2h_sub_le (v - l / 2) (v' - l / 2), ?_⟩
  have := abs_d2h_sub_le (v - l / 2) (v - l' / 2)
  rwa [show v - l / 2 - (v - l' / 2) = -((l - l') / 2) by ring, abs_neg, abs_div,
    abs_two, ← mul_div_assoc, mul_div_right_comm] at this

/-- The mixed derivative `−h''(w − λ/2)/2` is `τ/2`-Lipschitz in `w` (`L_gxy = τ/2`) and
`τ/4`-Lipschitz in `λ` (`L'_gxy = τ/4`). -/
theorem abs_neg_d2h_div_two_sub_le_right_left (l l' v v' : ℝ) :
    |-(d2h (v - l / 2) / 2) - -(d2h (v' - l / 2) / 2)| ≤ τ / 2 * |v - v'| ∧
      |-(d2h (v - l / 2) / 2) - -(d2h (v - l' / 2) / 2)| ≤ τ / 4 * |l - l'| := by
  obtain ⟨h1, h2⟩ := abs_d2h_sub_le_right_left l l' v v'
  have e : ∀ a b : ℝ, |-(a / 2) - -(b / 2)| = |a - b| / 2 := fun a b ↦ by
    rw [show -(a / 2) - -(b / 2) = -((a - b) / 2) by ring, abs_neg, abs_div, abs_two]
  rw [e, e]
  constructor <;> linarith

/-- The derivative of `E` in the hyperparameter is `∂_λ E (λ, w) = λ`, so `L'_fx = 1` and
`L_fx = 0`. -/
theorem hasDerivAt_E_left (l v : ℝ) : HasDerivAt (fun l ↦ E (l, v)) l l := by
  simpa using ((hasDerivAt_pow 2 l).div_const 2).const_add (log (1 + v ^ 2) / 2)

/-- The weight derivative of `E` is `∂_w E (λ, w) = w/(1 + w²)`, which does not depend on `λ`, so
`L'_fy = 0`. -/
theorem hasDerivAt_E_right (l v : ℝ) :
    HasDerivAt (fun v ↦ E (l, v)) (v / (1 + v ^ 2)) v := by
  refine (((((hasDerivAt_pow 2 v).const_add 1).log (by positivity)).div_const 2).add_const
    (l ^ 2 / 2)).congr_deriv ?_
  have : 0 < 1 + v ^ 2 := by positivity
  field_simp
  norm_num
  ring

/-- `|∂_w E| ≤ 1/2 = C_fy`. -/
theorem abs_deriv_E_right_le (l v : ℝ) : |deriv (fun v ↦ E (l, v)) v| ≤ 1 / 2 := by
  rw [(hasDerivAt_E_right l v).deriv]
  exact abs_div_one_add_sq_le v

/-- `∂_w E` is `1`-Lipschitz in `w`, so `L_fy = 1`. -/
theorem abs_deriv_E_right_sub_le (l v v' : ℝ) :
    |deriv (fun v ↦ E (l, v)) v - deriv (fun v ↦ E (l, v)) v'| ≤ |v - v'| := by
  rw [(hasDerivAt_E_right l v).deriv, (hasDerivAt_E_right l v').deriv]
  exact abs_div_one_add_sq_sub_le v v'

/-- The hypergradient `F′(λ) = λ(λ² + 5)/(λ² + 4)`. -/
theorem hasDerivAt_E_w (l : ℝ) :
    HasDerivAt (fun l ↦ E (l, w l)) (l * (l ^ 2 + 5) / (l ^ 2 + 4)) l := by
  have hw := (hasDerivAt_pow 2 (l / 2)).comp l ((hasDerivAt_id' l).div_const 2)
  refine ((((hw.const_add 1).log (by positivity : 0 < 1 + (l / 2) ^ 2).ne').div_const 2).add
    ((hasDerivAt_pow 2 l).div_const 2)).congr_deriv ?_
  have : 0 < l ^ 2 + 4 := by positivity
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The hypergradient as a function, `F′ = λ ↦ λ(λ² + 5)/(λ² + 4)`. -/
theorem deriv_E_w : deriv (fun l ↦ E (l, w l)) = fun l ↦ l * (l ^ 2 + 5) / (l ^ 2 + 4) :=
  funext fun l ↦ (hasDerivAt_E_w l).deriv

/-- The derivative of the hypergradient, `F''(λ) = 1 + (4 − λ²)/(4 + λ²)²`. -/
theorem hasDerivAt_deriv_E_w (l : ℝ) :
    HasDerivAt (deriv fun l ↦ E (l, w l)) (1 + (4 - l ^ 2) / (4 + l ^ 2) ^ 2) l := by
  rw [deriv_E_w]
  have h4 : 0 < l ^ 2 + 4 := by positivity
  refine (((hasDerivAt_id' l).mul ((hasDerivAt_pow 2 l).add_const 5)).div
    ((hasDerivAt_pow 2 l).add_const 4) h4.ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `|F''| ≤ 5/4`, since `F''(λ) = (1 + h''(λ/2))/2` and `h'' ≤ 3/2`. -/
private theorem abs_deriv_deriv_E_w_le (l : ℝ) :
    |deriv (deriv fun l ↦ E (l, w l)) l| ≤ 5 / 4 := by
  rw [(hasDerivAt_deriv_E_w l).deriv]
  have e : 1 + (4 - l ^ 2) / (4 + l ^ 2) ^ 2 = (1 + d2h (l / 2)) / 2 := by
    rw [d2h_apply]
    field_simp
    ring
  have := d2h_mem_Icc (l / 2)
  rw [e, abs_le]
  constructor <;> linarith [this.1, this.2]

/-- The hypergradient is `5/4`-Lipschitz. -/
theorem abs_deriv_sub_le (l l' : ℝ) :
    |deriv (fun l ↦ E (l, w l)) l - deriv (fun l ↦ E (l, w l)) l'| ≤ 5 / 4 * |l - l'| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_deriv_E_w x).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ abs_deriv_deriv_E_w_le x) (mem_univ l') (mem_univ l)

/-- `5/4` is the best Lipschitz constant of the hypergradient, since `F''(0) = 5/4`. -/
theorem le_of_abs_deriv_sub_le {c : ℝ}
    (hc : ∀ l l', |deriv (fun l ↦ E (l, w l)) l - deriv (fun l ↦ E (l, w l)) l'| ≤ c * |l - l'|) :
    5 / 4 ≤ c := by
  have hc0 : 0 ≤ c := by
    have := hc 1 0
    simp only [deriv_E_w] at this
    norm_num at this
    linarith
  have hL : LipschitzWith (Real.toNNReal c) (deriv fun l ↦ E (l, w l)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, Real.coe_toNNReal _ hc0] using hc x y
  have := norm_deriv_le_of_lipschitz (x₀ := 0) hL
  rw [(hasDerivAt_deriv_E_w 0).deriv, Real.coe_toNNReal _ hc0] at this
  norm_num at this
  linarith

/-- The corrected constant of this example is `989/500 + 169√2/750`. -/
theorem hypergradientLipschitzConst_eq :
    hypergradientLipschitzConst 0 1 (τ / 2) τ 1 0 (τ / 4) (τ / 2) (3 / 4) (1 / 2) (15 / 16) =
      989 / 500 + 169 * √2 / 750 := by
  simp only [hypergradientLipschitzConst, τ]
  ring

/-- The corrected constant lies between `229/100` and `23/10`, above the best Lipschitz constant
`5/4` of the hypergradient. -/
theorem hypergradientLipschitzConst_mem_Ioo :
    hypergradientLipschitzConst 0 1 (τ / 2) τ 1 0 (τ / 4) (τ / 2) (3 / 4) (1 / 2) (15 / 16) ∈
      Ioo (229 / 100) (23 / 10) := by
  rw [hypergradientLipschitzConst_eq]
  constructor <;> linarith [sqrt_two_gt_d6, sqrt_two_lt_d6]

end VaryingHessian

end TauCeti.Examples.HypergradientLipschitz
