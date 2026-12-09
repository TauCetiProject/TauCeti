/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Singularly perturbed two-point boundary value problems: comparison and stability

For the operator `L u = ε u'' + a u' + b u` on `[0, 1]`, with `ε > 0`, this file proves the
comparison principle, the stability estimates that follow from it by barrier functions, and the
error estimate for the elementary boundary layer of `ε u'' + u' = f`.

## Main definitions

* `TauCeti.bvpOperator ε a b u x`: the value `ε u''(x) + a(x) u'(x) + b(x) u(x)`.

## Main results

* `TauCeti.nonneg_of_bvpOperator_nonpos`: the comparison principle. If `a` is bounded on
  `(0, 1)` and
  `b ≤ 0` on `(0, 1)`, a continuous function, `C²` on `(0, 1)`, with `L u ≤ 0` there,
  `u 0 ≥ 0` and `u 1 ≥ 0` is
  nonnegative on `[0, 1]`. It is the one-dimensional case of the weak minimum principle
  `TauCeti.ge_of_laplacian_add_fderiv_le_mul_ge_frontier`.
* `TauCeti.abs_le_of_bvpOperator_le_neg`: comparison with a barrier `ψ`, `L ψ ≤ -R`,
  `|L w| ≤ R`: then `|w| ≤ ψ` on `[0, 1]` if this holds at the two endpoints.
* `TauCeti.abs_le_of_convection`: for `a ≥ α > 0` and `b ≤ 0`,
  `|w x| ≤ max (|w 0|, |w 1|) + R (1 - x) / α`.
* `TauCeti.abs_le_of_dissipative`: for `b ≤ -β < 0`, `|w x| ≤ max (|w 0|, |w 1|) + R / β`.
* `TauCeti.abs_le_of_convection_of_small`: for `a ≥ α > 0`, `|b| ≤ B` and
  `ε ≤ α² / (2 (B + 1)²)`, `|w x| ≤ e^{(B + 1) / α} (max (|w 0|, |w 1|) + 2 R)`.
* `TauCeti.bvpOperator_exp_mul`: the exponential change of variable `v = e^{k x} w`, under which
  `L` becomes the operator with coefficients `a - 2 ε k` and `ε k² - a k + b`.
* `TauCeti.abs_sub_elementaryComposite_le`: for `ε u'' + u' = f` with `|f'| ≤ M`, the solution is
  within `ε (M + |A₀ - u₀ 0|)` of the composite `u₀ x + (A₀ - u₀ 0) e^{-x/ε}`,
  `u₀ x = A₁ - ∫ₓ¹ f`.

The comparison and stability results require continuity of the solution on `[0, 1]` and `C²`
regularity only on `(0, 1)`. Drift boundedness is stated as an explicit existential bound;
continuous coefficients satisfy it by compactness of `[0, 1]`. Operator inequalities and
coefficient bounds are needed only on the interior.

All estimates hold for every `ε > 0` (`abs_le_of_convection_of_small` under its explicit
smallness condition), with explicit constants.

## References

* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer Series in Computational Mathematics 24, Springer,
  2008, Part I, §1.1: Lemma 1.1, p. 10; Theorem 1.4, pp. 14–15; (1.7), p. 16; Remark 1.6, p. 17.
  That book writes the operator as `-ε u'' + b u' + c u`; the signs here are the opposite ones.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- The operator `ε u'' + a u' + b u` of a two-point boundary value problem on `[0, 1]`,
evaluated at `x`. -/
noncomputable def bvpOperator (ε : ℝ) (a b : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε * iteratedDeriv 2 u x + a x * deriv u x + b x * u x

variable {ε : ℝ} {a b u v : ℝ → ℝ} {x : ℝ}

/-- The defining formula of `bvpOperator`. -/
theorem bvpOperator_def (ε : ℝ) (a b u : ℝ → ℝ) (x : ℝ) :
    bvpOperator ε a b u x = ε * iteratedDeriv 2 u x + a x * deriv u x + b x * u x := (rfl)

/-- The value of `bvpOperator` on a function with derivative `u'` near `x`, where `u'` has
derivative `u''` at `x`. -/
theorem bvpOperator_eq_of_hasDerivAt {u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    bvpOperator ε a b u x = ε * u'' + a x * u' x + b x * u x := by
  have h : deriv u =ᶠ[𝓝 x] u' := hu.mono fun y hy ↦ hy.deriv
  rw [bvpOperator_def, iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq, hu'.deriv, h.self_of_nhds]

/-- `bvpOperator` is additive on functions that are `C²` at `x`. -/
theorem bvpOperator_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    bvpOperator ε a b (u + v) x = bvpOperator ε a b u x + bvpOperator ε a b v x := by
  rw [bvpOperator_def, bvpOperator_def, bvpOperator_def, iteratedDeriv_add hu hv,
    deriv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.add_apply]
  ring

/-- `bvpOperator` commutes with multiplication by a constant. -/
@[simp]
theorem bvpOperator_const_smul (c : ℝ) (u : ℝ → ℝ) :
    bvpOperator ε a b (c • u) x = c * bvpOperator ε a b u x := by
  rw [bvpOperator_def, bvpOperator_def, iteratedDeriv_const_smul_field, deriv_const_smul_field,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- `bvpOperator` commutes with negation. -/
@[simp]
theorem bvpOperator_neg (u : ℝ → ℝ) :
    bvpOperator ε a b (-u) x = -bvpOperator ε a b u x := by
  rw [← neg_one_smul ℝ u, bvpOperator_const_smul, neg_one_mul]

/-- `bvpOperator` of a difference of functions that are `C²` at `x`. -/
theorem bvpOperator_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    bvpOperator ε a b (u - v) x = bvpOperator ε a b u x - bvpOperator ε a b v x := by
  rw [sub_eq_add_neg, bvpOperator_add (v := -v) hu hv.neg,
    bvpOperator_neg, sub_eq_add_neg]

/-- **The comparison principle.** For `ε > 0`, bounded `a` on `(0, 1)` and `b ≤ 0` on `(0, 1)`, a
function `u` continuous on `[0, 1]` and `C²` on `(0, 1)` with `bvpOperator ε a b u ≤ 0` there,
`u 0 ≥ 0` and `u 1 ≥ 0` is nonnegative on
`[0, 1]`. This is the weak minimum principle for `Δ + (a / ε) ∇ - (-b / ε)` on the interval. -/
theorem nonneg_of_bvpOperator_nonpos (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo (0 : ℝ) 1, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo (0 : ℝ) 1, b x ≤ 0) (hu : ContinuousOn u (Icc 0 1))
    (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x ≤ 0) (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := by
  obtain ⟨A, hA⟩ := ha
  intro x hx
  refine ge_of_laplacian_add_fderiv_le_mul_ge_frontier (K := Icc (0 : ℝ) 1)
    (c := fun y ↦ -b y / ε) (b := fun y ↦ a y / ε) (β := A / ε) isCompact_Icc le_rfl
    hu (fun y hy ↦ hu' y (by simpa using hy)) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
  · exact div_nonneg (neg_nonneg.mpr (hb0 y (by simpa using hy))) hε.le
  · rw [norm_div, Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hA y (by simpa using hy)) hε.le
  · have h := div_nonpos_of_nonpos_of_nonneg (hL y (by simpa using hy)) hε.le
    rw [bvpOperator_def] at h
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, fderiv_eq_smul_deriv, smul_eq_mul]
    have key : iteratedDeriv 2 u y + a y / ε * deriv u y - -b y / ε * u y =
        (ε * iteratedDeriv 2 u y + a y * deriv u y + b y * u y) / ε := by
      field_simp
      ring
    linarith
  · rw [frontier_Icc zero_le_one] at hy
    rcases hy with rfl | rfl
    exacts [h0, h1]

/-- **Comparison with a barrier.** If `bvpOperator ε a b ψ ≤ -R` and `|bvpOperator ε a b w| ≤ R` on
`(0, 1)`, with `a` bounded there and `b ≤ 0` there, and `|w| ≤ ψ` at `0` and `1`, then `|w| ≤ ψ` on
`[0, 1]`. -/
theorem abs_le_of_bvpOperator_le_neg {R : ℝ} {w ψ : ℝ → ℝ} (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo (0 : ℝ) 1, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo (0 : ℝ) 1, b x ≤ 0) (hw : ContinuousOn w (Icc 0 1))
    (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w x) (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 ψ x)
    (hR : ∀ x ∈ Ioo (0 : ℝ) 1, |bvpOperator ε a b w x| ≤ R)
    (hψR : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b ψ x ≤ -R) (h0 : |w 0| ≤ ψ 0)
    (h1 : |w 1| ≤ ψ 1) : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ ψ x := by
  intro x hx
  have hsub := nonneg_of_bvpOperator_nonpos (u := ψ - w) hε ha hb0 (hψ.sub hw)
    (fun y hy ↦ (hψ' y hy).sub (hw' y hy)) (fun y hy ↦ by
    rw [bvpOperator_sub (hψ' y hy) (hw' y hy)]
    linarith [hψR y hy, neg_abs_le (bvpOperator ε a b w y), hR y hy])
    (sub_nonneg.mpr ((le_abs_self _).trans h0)) (sub_nonneg.mpr ((le_abs_self _).trans h1)) x hx
  have hadd := nonneg_of_bvpOperator_nonpos (u := ψ + w) hε ha hb0 (hψ.add hw)
    (fun y hy ↦ (hψ' y hy).add (hw' y hy)) (fun y hy ↦ by
    rw [bvpOperator_add (hψ' y hy) (hw' y hy)]
    linarith [hψR y hy, le_abs_self (bvpOperator ε a b w y), hR y hy])
    (by rw [Pi.add_apply]; linarith [neg_abs_le (w 0)])
    (by rw [Pi.add_apply]; linarith [neg_abs_le (w 1)]) x hx
  rw [Pi.sub_apply] at hsub
  rw [Pi.add_apply] at hadd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Stability for a convection term** `a ≥ α > 0` and `b ≤ 0`, for every `ε > 0`: if
`|bvpOperator ε a b w| ≤ R` on `(0, 1)`, then `|w x| ≤ max (|w 0|, |w 1|) + R (1 - x) / α`
on `[0, 1]`. The barrier is the right side. -/
theorem abs_le_of_convection {α R : ℝ} {w : ℝ → ℝ} (hε : 0 < ε) (hα : 0 < α)
    (ha : ∃ A, ∀ x ∈ Ioo (0 : ℝ) 1, |a x| ≤ A) (haα : ∀ x ∈ Ioo (0 : ℝ) 1, α ≤ a x)
    (hb0 : ∀ x ∈ Ioo (0 : ℝ) 1, b x ≤ 0) (hw : ContinuousOn w (Icc 0 1))
    (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo (0 : ℝ) 1, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ max |w 0| |w 1| + R * (1 - x) / α := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (1 / 2) (by constructor <;> norm_num))
  have hm : 0 ≤ max |w 0| |w 1| := le_max_of_le_left (abs_nonneg _)
  refine abs_le_of_bvpOperator_le_neg (ψ := fun y ↦ max |w 0| |w 1| + R * (1 - y) / α) hε ha
    hb0 hw hw' (by fun_prop) (by intro y _; fun_prop)
    hR (fun x hx ↦ ?_) ?_ ?_
  · have h₁ (y : ℝ) : HasDerivAt (fun y ↦ max |w 0| |w 1| + R * (1 - y) / α) (-(R / α)) y := by
      simpa [neg_div] using ((((hasDerivAt_id y).const_sub 1).const_mul R).div_const α).const_add
        (max |w 0| |w 1|)
    rw [bvpOperator_eq_of_hasDerivAt (.of_forall h₁) (hasDerivAt_const x _)]
    have h₂ : R ≤ a x * (R / α) := by
      calc R = α * (R / α) := by field_simp
        _ ≤ a x * (R / α) := mul_le_mul_of_nonneg_right (haα x hx) (div_nonneg hR0 hα.le)
    have h₃ : b x * (max |w 0| |w 1| + R * (1 - x) / α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hb0 x hx)
        (add_nonneg hm (div_nonneg (mul_nonneg hR0 (by linarith [hx.2])) hα.le))
    linarith
  · have : 0 ≤ R * (1 - 0) / α := by positivity
    linarith [le_max_left |w 0| |w 1|]
  · simp

/-- **Stability for a dissipative zeroth-order term** `b ≤ -β < 0`, for every `ε > 0` and every
bounded `a` on `(0, 1)`: if `|bvpOperator ε a b w| ≤ R` on `(0, 1)`, then
`|w x| ≤ max (|w 0|, |w 1|) + R / β` on `[0, 1]`. The barrier is the constant on the right. -/
theorem abs_le_of_dissipative {β R : ℝ} {w : ℝ → ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (ha : ∃ A, ∀ x ∈ Ioo (0 : ℝ) 1, |a x| ≤ A) (hbβ : ∀ x ∈ Ioo (0 : ℝ) 1, b x ≤ -β)
    (hw : ContinuousOn w (Icc 0 1))
    (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo (0 : ℝ) 1, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ max |w 0| |w 1| + R / β := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (1 / 2) (by constructor <;> norm_num))
  have hm : 0 ≤ max |w 0| |w 1| := le_max_of_le_left (abs_nonneg _)
  have hRβ : 0 ≤ R / β := div_nonneg hR0 hβ.le
  refine abs_le_of_bvpOperator_le_neg (ψ := fun _ ↦ max |w 0| |w 1| + R / β) hε ha
    (fun x hx ↦ (hbβ x hx).trans (by linarith)) hw hw' continuousOn_const
    (fun _ _ ↦ contDiffAt_const)
    hR (fun x hx ↦ ?_)
    (by linarith [le_max_left |w 0| |w 1|]) (by linarith [le_max_right |w 0| |w 1|])
  rw [bvpOperator_eq_of_hasDerivAt (u' := fun _ ↦ 0)
    (.of_forall fun y ↦ hasDerivAt_const y _) (hasDerivAt_const x _)]
  have h₁ : b x * (max |w 0| |w 1| + R / β) ≤ -β * (max |w 0| |w 1| + R / β) :=
    mul_le_mul_of_nonneg_right (hbβ x hx) (by linarith)
  have h₂ : β * (R / β) = R := by field_simp
  nlinarith

/-- **The exponential change of variable.** For `v = e^{k x} w`,
`ε v'' + (a - 2 ε k) v' + (ε k² - a k + b) v = e^{k x} (ε w'' + a w' + b w)`. -/
theorem bvpOperator_exp_mul (k : ℝ) {w : ℝ → ℝ} (x : ℝ) (hw : ContDiffAt ℝ 2 w x) :
    bvpOperator ε (fun y ↦ a y - 2 * ε * k) (fun y ↦ ε * k ^ 2 - a y * k + b y)
        (fun y ↦ Real.exp (k * y) * w y) x = Real.exp (k * x) * bvpOperator ε a b w x := by
  have he : ContDiffAt ℝ 2 (fun y : ℝ ↦ Real.exp (k * y)) x := by fun_prop
  have he' : deriv (fun y : ℝ ↦ Real.exp (k * y)) x = k * Real.exp (k * x) := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul k).exp).deriv
  rw [bvpOperator_def, bvpOperator_def, iteratedDeriv_two_fun_mul he hw,
    iteratedDeriv_exp_const_mul, deriv_fun_mul (he.differentiableAt (by norm_num))
      (hw.differentiableAt (by norm_num)), he']
  ring

/-- **Stability for a convection term** `a ≥ α > 0` and any bounded `b`, `|b| ≤ B`, for
`ε ≤ α² / (2 (B + 1)²)`: if `|bvpOperator ε a b w| ≤ R` on `(0, 1)`, then
`|w x| ≤ e^{(B + 1) / α} (max (|w 0|, |w 1|) + 2 R)` on `[0, 1]`. With `k = (B + 1) / α`,
the function
`e^{k x} w` satisfies an equation with zeroth-order coefficient at most `-1/2`. -/
theorem abs_le_of_convection_of_small {α B R : ℝ} {w : ℝ → ℝ} (hε : 0 < ε) (hα : 0 < α)
    (ha : ∃ A, ∀ x ∈ Ioo (0 : ℝ) 1, |a x| ≤ A) (haα : ∀ x ∈ Ioo (0 : ℝ) 1, α ≤ a x)
    (hbB : ∀ x ∈ Ioo (0 : ℝ) 1, |b x| ≤ B) (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2))
    (hw : ContinuousOn w (Icc 0 1))
    (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo (0 : ℝ) 1, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ Real.exp ((B + 1) / α) * (max |w 0| |w 1| + 2 * R) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB (1 / 2) (by constructor <;> norm_num))
  have hk : 0 < (B + 1) / α := div_pos (by linarith) hα
  have hk1 : 1 ≤ Real.exp ((B + 1) / α) := Real.one_le_exp hk.le
  have hεk : ε * ((B + 1) / α) ^ 2 ≤ 1 / 2 := by
    calc ε * ((B + 1) / α) ^ 2 ≤ α ^ 2 / (2 * (B + 1) ^ 2) * ((B + 1) / α) ^ 2 :=
          mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = 1 / 2 := by field_simp
  intro x hx
  have h := abs_le_of_dissipative (a := fun y ↦ a y - 2 * ε * ((B + 1) / α))
    (b := fun y ↦ ε * ((B + 1) / α) ^ 2 - a y * ((B + 1) / α) + b y)
    (w := fun y ↦ Real.exp ((B + 1) / α * y) * w y) (β := 1 / 2)
    (R := Real.exp ((B + 1) / α) * R) hε (by norm_num) (by
      obtain ⟨A, hA⟩ := ha
      refine ⟨A + |2 * ε * ((B + 1) / α)|, fun y hy ↦ ?_⟩
      exact (abs_sub _ _).trans (add_le_add (hA y hy) le_rfl))
    (fun y hy ↦ by
      have h₁ : α * ((B + 1) / α) = B + 1 := mul_div_cancel₀ _ hα.ne'
      have h₂ := mul_le_mul_of_nonneg_right (haα y hy) hk.le
      linarith [le_abs_self (b y), hbB y hy])
    ((by fun_prop : Continuous (fun y : ℝ ↦ Real.exp ((B + 1) / α * y))).continuousOn.mul hw)
    (fun y hy ↦ (by fun_prop : ContDiffAt ℝ 2 (fun y : ℝ ↦ Real.exp ((B + 1) / α * y)) y).mul
      (hw' y hy)) (fun y hy ↦ by
      rw [bvpOperator_exp_mul _ _ (hw' y hy), abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk.le hy.2.le)) (hR y hy)
        (abs_nonneg _) (Real.exp_pos _).le) x hx
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    at h
  have hmax : max |w 0| (Real.exp ((B + 1) / α) * |w 1|) ≤
      Real.exp ((B + 1) / α) * max |w 0| |w 1| :=
    max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) hk1))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
  have hwx : |w x| ≤ Real.exp ((B + 1) / α * x) * |w x| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg hk.le hx.1))
  have hdiv : Real.exp ((B + 1) / α) * R / (1 / 2) = Real.exp ((B + 1) / α) * (2 * R) := by ring
  rw [hdiv] at h
  linarith

/-- The derivative of the composite `A - ∫_y^1 f + c e^{-y/ε}`. -/
private theorem hasDerivAt_elementaryComposite {f : ℝ → ℝ} (hf : Continuous f) (ε c A : ℝ)
    (y : ℝ) :
    HasDerivAt (fun y ↦ A - (∫ s in y..1, f s) + c * Real.exp (-y / ε))
      (f y + c * (-(Real.exp (-y / ε) / ε))) y := by
  have h₁ : HasDerivAt (fun y ↦ ∫ s in y..1, f s) (-f y) y :=
    intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : HasDerivAt (fun y ↦ Real.exp (-y / ε)) (-(Real.exp (-y / ε) / ε)) y :=
    ((hasDerivAt_neg y).div_const ε).exp.congr_deriv (by ring)
  exact ((h₁.const_sub A).fun_add (he.const_mul c)).congr_deriv (by ring)

/-- **The elementary layer.** For `ε u'' + u' = f` on `[0, 1]` with `u 0 = A₀`, `u 1 = A₁` and
`|f'| ≤ M`, the composite `u₀ x + (A₀ - u₀ 0) e^{-x/ε}` of the outer solution
`u₀ x = A₁ - ∫ₓ¹ f` and the layer correction is within `ε (M + |A₀ - u₀ 0|)` of `u`, for every
`ε > 0`. -/
theorem abs_sub_elementaryComposite_le {M A₀ A₁ : ℝ} {f : ℝ → ℝ} (hε : 0 < ε)
    (hf : ContDiff ℝ 1 f) (hM : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ M)
    (hu : ContinuousOn u (Icc 0 1))
    (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε (fun _ => 1) (fun _ => 0) u x = f x)
    (h0 : u 0 = A₀) (h1 : u 1 = A₁) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      |u x - (A₁ - ∫ s in x..1, f s) - (A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s)) * Real.exp (-x / ε)| ≤
        ε * (M + |A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s)|) := by
  set c := A₀ - (A₁ - ∫ s in (0 : ℝ)..1, f s) with hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hd := hasDerivAt_elementaryComposite hf.continuous ε c A₁
  have he (y : ℝ) : HasDerivAt (fun y ↦ Real.exp (-y / ε))
      (-(Real.exp (-y / ε) / ε)) y :=
    ((hasDerivAt_neg y).div_const ε).exp.congr_deriv (by ring)
  have hd₂ (y : ℝ) : HasDerivAt (fun y ↦ f y + c * (-(Real.exp (-y / ε) / ε)))
      (deriv f y + c * (Real.exp (-y / ε) / ε / ε)) y :=
    (((hf.differentiable one_ne_zero).differentiableAt.hasDerivAt).fun_add
      ((((he y).div_const ε).fun_neg).const_mul c)).congr_deriv (by ring)
  have hcomp : ContDiff ℝ 2 (fun y ↦ A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε)) :=
    contDiff_succ_of_hasDerivAt (n := 1)
      (X := fun y (_ : ℝ) ↦ f y + c * (-(Real.exp (-y / ε) / ε)))
      ((by fun_prop : ContDiff ℝ 1 (fun y ↦ f y + c * (-(Real.exp (-y / ε) / ε)))).comp
        contDiff_fst) hd
  have hexp : Real.exp (-1 / ε) ≤ ε := by
    simpa [neg_div] using (exp_neg_le_factorial_div_pow (one_div_pos.mpr hε) 1)
  intro x hx
  have h := abs_le_of_convection (a := fun _ ↦ 1) (b := fun _ ↦ 0)
    (w := u - fun y ↦ A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε)) (α := 1) (R := ε * M) hε
    one_pos ⟨1, fun _ _ ↦ by norm_num⟩ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (hu.sub hcomp.continuous.continuousOn) (fun y hy ↦ (hu' y hy).sub hcomp.contDiffAt)
    (fun y hy ↦ by
      rw [bvpOperator_sub (hu' y hy) hcomp.contDiffAt, heq y hy,
        bvpOperator_eq_of_hasDerivAt (.of_forall hd) (hd₂ y)]
      have h₃ : ε * (c * (Real.exp (-y / ε) / ε / ε)) = c * (Real.exp (-y / ε) / ε) := by
        field_simp
      have hres : f y - (ε * (deriv f y + c * (Real.exp (-y / ε) / ε / ε)) +
          1 * (f y + c * (-(Real.exp (-y / ε) / ε))) + 0 *
            (A₁ - (∫ s in y..1, f s) + c * Real.exp (-y / ε))) = -(ε * deriv f y) := by
        linear_combination -h₃
      rw [hres, abs_neg, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hM y (Ioo_subset_Icc_self hy)) hε.le) x hx
  simp only [Pi.sub_apply, h0, h1, intervalIntegral.integral_same, sub_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one, div_one] at h
  have hleft : A₀ - (A₁ - (∫ s in (0 : ℝ)..1, f s) + c) = 0 := by rw [hc]; ring
  have hright : A₁ - (A₁ + c * Real.exp (-1 / ε)) = -(c * Real.exp (-1 / ε)) := by ring
  rw [hleft, hright, abs_zero, abs_neg,
    abs_mul, abs_of_pos (Real.exp_pos _), max_eq_right (by positivity), ← sub_sub] at h
  have h₄ : |c| * Real.exp (-1 / ε) ≤ |c| * ε := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  have h₅ : ε * M * (1 - x) ≤ ε * M := mul_le_of_le_one_right (by positivity) (by linarith [hx.1])
  linarith

end TauCeti
