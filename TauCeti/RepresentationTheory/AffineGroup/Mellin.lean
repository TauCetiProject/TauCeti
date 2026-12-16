/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.AffineKernel
public import TauCeti.GroupTheory.SpecificGroups.Affine.AxB
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin

/-!
# The representations `R_λ` of the `ax + b` group in the Mellin realization

For `λ ∈ ℂ` the positive affine group `TauCeti.AxB` of the maps `x ↦ a x + b`, `a > 0`, acts on
functions `f` on the line by

`(R_λ(a, b) f)(x) = e^{λ b x} f(a x)`

(Vilenkin–Klimyk, Vol. 1, §3.4.1). These operators satisfy `R_λ(gh) = R_λ(g) R_λ(h)` and
`R_λ(1) = 1`. For `Re(-λb) > 0` the operator `R_λ(a, b)` becomes, under the Mellin transform on
`(0, ∞)`, the integral operator along a vertical line whose kernel is the Gamma kernel
`K_λ(a, b; w, z) = Γ(w - z) a^{-w} (-λb/a)^{z-w} / (2πi)` (`TauCeti.affineGammaKernel`):

`𝓜(R_λ(a, b) f)(w) = i ∫ K_λ(a, b; w, c + is) 𝓜f(c + is) ds`, for real `c < Re w`

(Vilenkin–Klimyk, Vol. 1, §3.4.2 (10) and §3.4.3). The source states this for `λ < 0`, `b > 0` and
continues it analytically in `-λb`. Here it is proved for `Re(-λb) > 0` at once, and for every `f`
whose Mellin integral converges absolutely on the line `Re z = c`: no smoothness of `f` is needed,
because the exponential is expanded in powers of `x`, not `f`. The functions may take values in a
complex normed space.

## Main definitions

* `TauCeti.AxB.affineAction lam g f`: the function `x ↦ e^{λ b x} f(a x)`, for `g = (a, b)`.

## Main results

* `TauCeti.AxB.affineAction_mul`, `TauCeti.AxB.affineAction_one`: the representation law.
* `TauCeti.integrable_affineGammaKernel_smul_mellin`: the integral against the Gamma kernel
  converges absolutely.
* `TauCeti.mellin_affineAction_eq_integral`: the Mellin transform of `R_λ(a, b) f` is the integral
  of the Mellin transform of `f` against the Gamma kernel.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §3.4.1 (1)–(5), pp. 128–129, §3.4.2 (10), p. 131, and §3.4.3 (1)–(3), pp. 131–132.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.2, p. 204.

The definition and the statements are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/AffineHeisenberg/Basic/Models.lean` and
`SFVK/AffineHeisenberg/Affine.lean` (`affineAction`, `affineAction_mul`, `affineAction_one`,
`mellin_affineAction_eq_integral`), where the kernel formula is proved for `C¹` functions with
compact support in `(0, ∞)`, by the Mellin–Parseval formula.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

variable {E : Type*}

namespace AxB

/-- The operators `(R_λ(a, b) f)(x) = e^{λ b x} f(a x)` of the `ax + b` group on functions on the
line. -/
def affineAction [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) : E :=
  cexp (lam * g.b * x) • f (g.a * x)

/-- The value of `R_λ(g) f` at a point. -/
@[simp]
theorem affineAction_apply [SMul ℂ E] (lam : ℂ) (g : AxB) (f : ℝ → E) (x : ℝ) :
    affineAction lam g f x = cexp (lam * g.b * x) • f (g.a * x) :=
  (rfl)

/-- **Representation law**: `R_λ(gh) = R_λ(g) R_λ(h)` on all functions. -/
theorem affineAction_mul [MulAction ℂ E] (lam : ℂ) (g h : AxB) (f : ℝ → E) :
    affineAction lam (g * h) f = affineAction lam g (affineAction lam h f) := by
  funext x
  have hx : g.a * h.a * x = h.a * (g.a * x) := by ring
  simp only [affineAction_apply, mul_a, mul_b, smul_smul, ← Complex.exp_add, hx]
  push_cast
  ring_nf

/-- The identity acts trivially: `R_λ(1) f = f`. -/
@[simp]
theorem affineAction_one [MulAction ℂ E] (lam : ℂ) (f : ℝ → E) : affineAction lam 1 f = f := by
  funext x
  simp

end AxB

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {lam w : ℂ} {a b c : ℝ}

/-- The Gamma kernel as a multiple of the kernel of multiplication by `e^{-qx}`, `q = -λb/a`. -/
private theorem affineGammaKernel_smul (z : ℂ) (v : E) :
    affineGammaKernel lam a b w z • v =
      ((a : ℂ) ^ (-w) / (2 * π * I)) • (Gamma (w - z) * (-lam * b / a) ^ (z - w)) • v := by
  rw [affineGammaKernel_def, smul_smul]
  congr 1
  ring

/-- The real part of the rate `-λb/a` is positive. -/
private theorem re_neg_mul_div_pos (ha : 0 < a) (hlam : 0 < (-lam * b).re) :
    0 < (-lam * b / a).re := by
  rw [div_ofReal_re]
  exact div_pos hlam ha

/-- For `a > 0`, `Re(-λb) > 0` and `c < Re w`, the integral of `𝓜f` against the Gamma kernel along
the line `Re z = c` converges absolutely, for every `f`. If the Mellin integral of `f` does not
converge absolutely on that line, the integrand is `0`. -/
theorem integrable_affineGammaKernel_smul_mellin (f : ℝ → E) (ha : 0 < a)
    (hlam : 0 < (-lam * b).re) (hc : c < w.re) :
    Integrable fun s : ℝ ↦ affineGammaKernel lam a b w (c + s * I) • mellin f (c + s * I) := by
  simp only [affineGammaKernel_smul]
  exact (integrable_Gamma_sub_mul_cpow_smul_mellin f hc (re_neg_mul_div_pos ha hlam)).smul _

/-- **The Gamma kernel of the `ax + b` group** (Vilenkin–Klimyk, Vol. 1, §3.4.2 (10)): let `a > 0`
and `Re(-λb) > 0`, and let the Mellin integral of `f` converge absolutely on the line `Re z = c`.
Then, for `Re w > c`, `𝓜(R_λ(a, b) f)(w) = i ∫ K_λ(a, b; w, c + is) 𝓜f(c + is) ds`. -/
theorem mellin_affineAction_eq_integral (ha : 0 < a) (hlam : 0 < (-lam * b).re)
    (hf : MellinConvergent f c) (hc : c < w.re) :
    mellin (AxB.affineAction lam (AxB.mk a b ha) f) w =
      I • ∫ s : ℝ, affineGammaKernel lam a b w (c + s * I) • mellin f (c + s * I) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  -- `R_λ(a, b) f` is the dilation by `a` of `e^{-qy} f(y)`, with `q = -λb/a`
  have hdil : AxB.affineAction lam (AxB.mk a b ha) f =
      fun x ↦ (fun y : ℝ ↦ cexp (-(-lam * b / a * y)) • f y) (a * x) := by
    funext x
    simp only [AxB.affineAction_apply, AxB.a_mk, AxB.b_mk, ofReal_mul]
    congr 2
    field_simp
  rw [hdil, mellin_comp_mul_left (fun y : ℝ ↦ cexp (-(-lam * b / a * y)) • f y) _ ha,
    hf.mellin_exp_neg_mul_smul hc (re_neg_mul_div_pos ha hlam)]
  simp only [affineGammaKernel_smul, integral_smul]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

end TauCeti
