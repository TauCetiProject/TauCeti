/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear

/-!
# The null forms `Q₀` and `Q_{αβ}`

For real functions `φ, ψ` of `(t, x) ∈ ℝ × E`, the symmetric null form is
`Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫`, with the gradient taken in `x`. It is the quadratic form of the
wave equation: by Leibniz's rule for `∂ₜ²` and for the Laplacian,
`2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` for the wave operator `P = ∂ₜ² - Δ`, so `Q₀(φ, ψ) = P(φψ) / 2`
when `φ` and `ψ` are free waves.

The identity is pointwise: at `(t, x)` it needs only that the time sections `s ↦ φ s x`,
`s ↦ ψ s x` are `C²` at `t` and that the space sections `φ t`, `ψ t` are `C²` at `x`.

The symbol of `Q₀` on the light cone is treated in
`TauCeti.Analysis.InnerProductSpace.CauchySchwarzDefect`.

The other null forms are the antisymmetric forms `Q_{vw}(φ, ψ) = ∂_vφ ∂_wψ - ∂_wφ ∂_vψ` along
space-time directions `v, w ∈ ℝ × E`: the components `(dφ ∧ dψ)(v, w)` of the wedge
`ContinuousAlternatingMap.wedgeMul` of the differentials. Here `∂_vφ` is the joint Fréchet
derivative of `(t, x) ↦ φ t x` applied to `v`, so at a point where `φ` or `ψ` is not jointly
differentiable `Q_{vw}(φ, ψ) = 0`. The functions may take values in any commutative normed algebra
over `ℝ`, such as `ℂ`. Along the time direction and the vectors of an orthonormal basis of `E` these
are the forms `Q_{αβ}`, `0 ≤ α < β ≤ d`.

`Q₀` is invariant under the Lorentz group, and the span of the `Q_{αβ}` is invariant under it. For
functions jointly differentiable at a point, `Q₀(φ, ψ) = -η⁻¹(dφ, dψ)` for the dual `η⁻¹` of the
Minkowski form `η = -dt² + ⟪dx, dx⟫`, so `Q₀` is unchanged when functions `φ, ψ` differentiable at
the image point are composed with a linear map preserving `η`. The forms `Q_{vw}` are natural under
every continuous linear map `L` of space-time: `Q_{vw}(φ ∘ L, ψ ∘ L) = Q_{Lv, Lw}(φ, ψ) ∘ L` at
`(t, x)` for `φ, ψ` jointly differentiable at `L (t, x)`. Expanding `Lv` and `Lw` in a finite basis,
the span of the `Q_{αβ}` is preserved by every such change of space-time, Lorentz or not.

## Main definitions

* `TauCeti.nullFormQ₀ φ ψ t x`: the null form `∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫` at `(t, x)`.
* `TauCeti.nullFormQ v w φ ψ t x`: the antisymmetric null form `∂_vφ ∂_wψ - ∂_wφ ∂_vψ` at `(t, x)`.

## Main statements

* `TauCeti.nullFormQ₀_comm`, `TauCeti.nullFormQ₀_self`: symmetry, and `Q₀(φ, φ) = (∂ₜφ)² - ‖∇φ‖²`.
* `TauCeti.nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul`: `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ` in one space
  dimension.
* `TauCeti.waveOp_comp`: the scalar chain rule `P(F(u)) = F''(u) Q₀(u, u) + F'(u) Pu`.
* `TauCeti.two_mul_nullFormQ₀`: `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ`, and its form
  `TauCeti.two_mul_nullFormQ₀_of_contDiffAt` for functions that are jointly `C²` at `(t, x)`.
* `TauCeti.nullFormQ_eq_wedgeMul`: `Q_{vw}(φ, ψ) = (dφ ∧ dψ)(v, w)`.
* `TauCeti.nullFormQ_mk_one_zero_mk_zero`, `TauCeti.nullFormQ_mk_zero_mk_zero`: the forms `Q_{0j}`
  and `Q_{ij}` in terms of `∂ₜ` and the derivative in `x`. For real functions on an inner product
  space, `TauCeti.nullFormQ_mk_one_zero_mk_zero_eq_inner_gradient` and
  `TauCeti.nullFormQ_mk_zero_mk_zero_eq_inner_gradient` write them in terms of `∂ₜ` and `∇`.
* `TauCeti.nullFormQ_eq_sum`: `Q_{vw}` expanded in the forms along the vectors of a finite basis.
* `TauCeti.nullFormQ_comp`, `TauCeti.nullFormQ_comp_eq_sum`: naturality of `Q_{vw}`, and the
  invariance of the span of the `Q_{αβ}` under linear changes of space-time.
* `TauCeti.minkowskiForm_neg_timeDeriv_gradient`: `(-∂ₜψ, ∇ψ)` is the Minkowski gradient
  of `ψ`.
* `TauCeti.nullFormQ₀_eq_neg_dualForm`: `Q₀(φ, ψ) = -η⁻¹(dφ, dψ)`.
* `TauCeti.nullFormQ₀_comp`: the Lorentz invariance of `Q₀`.

## References

* Foschi and Klainerman, Ann. Sci. École Norm. Sup. (4) 33 (2000) 211-274, Definition 13.1,
  p. 250, and the proof of Corollary 13.3, p. 251.
* Klainerman and Machedon, Comm. Pure Appl. Math. 46 (1993) 1221-1268, (1.4a)-(1.4b),
  p. 1222, for `Q₀` and the forms `Q_{αβ}`.

These sources write `Q₀ = -∂ₜφ ∂ₜψ + ⟪∇φ, ∇ψ⟫` and `□ = -P`, so the identity has the same form.
-/

public section

noncomputable section

open ContinuousAlternatingMap (compContinuousLinearMap_apply_vecCons_two flatL flatL_apply_apply
  wedgeMul wedgeMul_compContinuousLinearMap)
open scoped Laplacian RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

section Q₀

variable [InnerProductSpace ℝ E]

/-- The null form `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫` of real functions of `(t, x) ∈ ℝ × E`, with
the gradient in `x`. -/
def nullFormQ₀ [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫

/-- The null form unfolds to `∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫`. -/
theorem nullFormQ₀_def [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ ψ t x =
      timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫ :=
  (rfl)

/-- The null form is symmetric: `Q₀(φ, ψ) = Q₀(ψ, φ)`. -/
theorem nullFormQ₀_comm [CompleteSpace E] (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ ψ t x = nullFormQ₀ ψ φ t x := by
  rw [nullFormQ₀_def, nullFormQ₀_def, mul_comm, real_inner_comm]

/-- In one space dimension, `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ`. -/
theorem nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul (φ ψ : ℝ → ℝ → ℝ) (t x : ℝ) :
    nullFormQ₀ φ ψ t x = timeDeriv φ t x * timeDeriv ψ t x - deriv (φ t) x * deriv (ψ t) x := by
  rw [nullFormQ₀_def, gradient_eq_deriv', gradient_eq_deriv', RCLike.inner_apply, conj_trivial,
    mul_comm (deriv (ψ t) x)]

/-- On the diagonal, `Q₀(φ, φ) = (∂ₜφ)² - ‖∇φ‖²`. -/
theorem nullFormQ₀_self [CompleteSpace E] (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ φ t x = timeDeriv φ t x ^ 2 - ‖gradient (φ t) x‖ ^ 2 := by
  rw [nullFormQ₀_def, real_inner_self_eq_norm_sq]
  ring

/-- **The scalar chain rule for the wave operator.** At a point where the time and space
sections of `u` and the outer profile `F` are `C²`,
`P(F(u)) = F''(u) Q₀(u, u) + F'(u) Pu`. -/
theorem waveOp_comp [FiniteDimensional ℝ E] {F : ℝ → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F (u t x)) (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) :
    waveOp (fun s y ↦ F (u s y)) t x =
      deriv (deriv F) (u t x) * nullFormQ₀ u u t x + deriv F (u t x) * waveOp u t x := by
  have ht := iteratedDeriv_comp_two hF hut
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at ht
  have hx := hF.laplacian_comp hux
  simp only [Function.comp_def] at hx
  rw [waveOp_def, ht, hx, nullFormQ₀_self, timeDeriv_def, waveOp_def]
  ring

/-- **Leibniz's rule for the wave operator.** If the time sections of `φ` and `ψ` through `x` are
`C²` at `t` and their space sections at time `t` are `C²` at `x`, then
`2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` at `(t, x)`. -/
theorem two_mul_nullFormQ₀ [FiniteDimensional ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφt : ContDiffAt ℝ 2 (fun s ↦ φ s x) t) (hψt : ContDiffAt ℝ 2 (fun s ↦ ψ s x) t)
    (hφx : ContDiffAt ℝ 2 (φ t) x) (hψx : ContDiffAt ℝ 2 (ψ t) x) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x := by
  have htime : deriv (deriv fun s ↦ φ s x * ψ s x) t =
      deriv (deriv fun s ↦ φ s x) t * ψ t x + 2 * (timeDeriv φ t x * timeDeriv ψ t x) +
        φ t x * deriv (deriv fun s ↦ ψ s x) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, timeDeriv_def] using
      iteratedDeriv_two_fun_mul hφt hψt
  simp only [nullFormQ₀_def, waveOp_def]
  rw [htime, hφx.laplacian_fun_mul hψx]
  ring

/-- **Leibniz's rule for the wave operator** for functions that are jointly `C²` at `(t, x)` as
functions on `ℝ × E`: `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` at `(t, x)`. -/
theorem two_mul_nullFormQ₀_of_contDiffAt [FiniteDimensional ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ}
    {x : E} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, x)) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x := by
  have htime : ∀ {u : ℝ → E → ℝ}, ContDiffAt ℝ 2 (Function.uncurry u) (t, x) →
      ContDiffAt ℝ 2 (fun s ↦ u s x) t := fun hu ↦ by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hu.comp t (contDiff_prodMk_left x).contDiffAt
  exact two_mul_nullFormQ₀ (htime hφ) (htime hψ) hφ.uncurry_left hψ.uncurry_left

end Q₀

/-! ### The antisymmetric null forms `Q_{vw}` -/

section Antisymmetric

variable [NormedSpace ℝ E] {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The antisymmetric null form `Q_{vw}(φ, ψ) = ∂_vφ ∂_wψ - ∂_wφ ∂_vψ` of functions of
`(t, x) ∈ ℝ × E` with values in a commutative normed algebra, along the space-time directions
`v, w ∈ ℝ × E`: the value of the two-form `dφ ∧ dψ` at `(v, w)`. Here `∂_vφ` is the joint Fréchet
derivative of `(t, x) ↦ φ t x` applied to `v`. It is `0` where `φ` is not jointly differentiable, so
`Q_{vw}(φ, ψ)` vanishes where `φ` or `ψ` is not. For the time direction `(1, 0)` and the directions
`(0, eᵢ)` of an orthonormal basis `(eᵢ)` of `E`, these are the null forms `Q_{αβ}`. -/
def nullFormQ (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) : A :=
  flatL ℝ (ℝ × E) A (wedgeMul (differentialOneForm ℝ (Function.uncurry φ) (t, x))
    (differentialOneForm ℝ (Function.uncurry ψ) (t, x))) v w

/-- `Q_{vw}(φ, ψ)` is the value at `(v, w)` of the wedge `dφ ∧ dψ` of the joint differentials. -/
theorem nullFormQ_eq_wedgeMul (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ ψ t x =
      wedgeMul (differentialOneForm ℝ (Function.uncurry φ) (t, x))
        (differentialOneForm ℝ (Function.uncurry ψ) (t, x)) ![v, w] :=
  flatL_apply_apply ..

/-- The null form `Q_{vw}` unfolds to `∂_vφ ∂_wψ - ∂_wφ ∂_vψ`, with `∂_v` the joint Fréchet
derivative applied to `v`. -/
theorem nullFormQ_def (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ ψ t x =
      fderiv ℝ (Function.uncurry φ) (t, x) v * fderiv ℝ (Function.uncurry ψ) (t, x) w -
        fderiv ℝ (Function.uncurry φ) (t, x) w * fderiv ℝ (Function.uncurry ψ) (t, x) v := by
  simp [nullFormQ_eq_wedgeMul]

/-- `Q_{wv} = -Q_{vw}`. -/
theorem nullFormQ_swap (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ w v φ ψ t x = -nullFormQ v w φ ψ t x := by
  simp [nullFormQ_eq_wedgeMul]

/-- `Q_{vw}` is antisymmetric in the two functions: `-Q_{vw}(φ, ψ) = Q_{vw}(ψ, φ)`. -/
theorem nullFormQ_anticomm (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    -nullFormQ v w φ ψ t x = nullFormQ v w ψ φ t x := by
  rw [nullFormQ_def, nullFormQ_def]
  ring

/-- `Q_{vw}(φ, φ) = 0`. -/
@[simp]
theorem nullFormQ_self (v w : ℝ × E) (φ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ φ t x = 0 := by
  rw [nullFormQ_def]
  ring

/-- `Q_{vv} = 0`. -/
@[simp]
theorem nullFormQ_same (v : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v v φ ψ t x = 0 := by
  simp [nullFormQ_eq_wedgeMul]

/-- `Q_{vw}` vanishes for the zero first direction. -/
@[simp]
theorem nullFormQ_zero_left (w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ 0 w φ ψ t x = 0 := by
  simp only [nullFormQ, map_zero, zero_apply]

/-- `Q_{vw}` vanishes for the zero second direction. -/
@[simp]
theorem nullFormQ_zero_right (v : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v 0 φ ψ t x = 0 := by
  simp only [nullFormQ, map_zero]

/-- `Q_{vw}` is additive in the first direction. -/
@[simp]
theorem nullFormQ_add_left (v v' w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ (v + v') w φ ψ t x = nullFormQ v w φ ψ t x + nullFormQ v' w φ ψ t x := by
  simp only [nullFormQ, map_add, add_apply]

/-- `Q_{vw}` is additive in the second direction. -/
@[simp]
theorem nullFormQ_add_right (v w w' : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v (w + w') φ ψ t x = nullFormQ v w φ ψ t x + nullFormQ v w' φ ψ t x := by
  simp only [nullFormQ, map_add]

/-- `Q_{vw}` is odd in the first direction. -/
@[simp]
theorem nullFormQ_neg_left (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ (-v) w φ ψ t x = -nullFormQ v w φ ψ t x := by
  simp only [nullFormQ, map_neg, neg_apply]

/-- `Q_{vw}` is odd in the second direction. -/
@[simp]
theorem nullFormQ_neg_right (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v (-w) φ ψ t x = -nullFormQ v w φ ψ t x := by
  simp only [nullFormQ, map_neg]

/-- `Q_{vw}` respects subtraction in the first direction. -/
@[simp]
theorem nullFormQ_sub_left (v v' w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ (v - v') w φ ψ t x = nullFormQ v w φ ψ t x - nullFormQ v' w φ ψ t x := by
  simp only [nullFormQ, map_sub, sub_apply]

/-- `Q_{vw}` respects subtraction in the second direction. -/
@[simp]
theorem nullFormQ_sub_right (v w w' : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v (w - w') φ ψ t x = nullFormQ v w φ ψ t x - nullFormQ v w' φ ψ t x := by
  simp only [nullFormQ, map_sub]

/-- `Q_{vw}` is homogeneous in the first direction. -/
@[simp]
theorem nullFormQ_smul_left (c : ℝ) (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ (c • v) w φ ψ t x = c • nullFormQ v w φ ψ t x := by
  simp only [nullFormQ, map_smul, smul_apply]

/-- `Q_{vw}` is homogeneous in the second direction. -/
@[simp]
theorem nullFormQ_smul_right (c : ℝ) (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v (c • w) φ ψ t x = c • nullFormQ v w φ ψ t x := by
  simp only [nullFormQ, map_smul]

/-- `Q_{vw}(0, ψ) = 0`. -/
@[simp]
theorem nullFormQ_zero_fun_left (v w : ℝ × E) (ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w 0 ψ t x = 0 := by
  have h : Function.uncurry (0 : ℝ → E → A) = 0 := rfl
  simp [nullFormQ_def, h]

/-- `Q_{vw}(φ, 0) = 0`. -/
@[simp]
theorem nullFormQ_zero_fun_right (v w : ℝ × E) (φ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ 0 t x = 0 := by
  rw [← nullFormQ_anticomm, nullFormQ_zero_fun_left, neg_zero]

/-- `Q_{vw}` is additive in the first function, for functions jointly differentiable at
`(t, x)`. -/
@[simp]
theorem nullFormQ_add_fun_left (v w : ℝ × E) {φ φ' : ℝ → E → A} (ψ : ℝ → E → A) {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hφ' : DifferentiableAt ℝ (Function.uncurry φ') (t, x)) :
    nullFormQ v w (φ + φ') ψ t x = nullFormQ v w φ ψ t x + nullFormQ v w φ' ψ t x := by
  have h : Function.uncurry (φ + φ') = Function.uncurry φ + Function.uncurry φ' := rfl
  simp only [nullFormQ_def, h, fderiv_add hφ hφ', add_apply]
  ring

/-- `Q_{vw}` is additive in the second function, for functions jointly differentiable at
`(t, x)`. -/
@[simp]
theorem nullFormQ_add_fun_right (v w : ℝ × E) (φ : ℝ → E → A) {ψ ψ' : ℝ → E → A} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x))
    (hψ' : DifferentiableAt ℝ (Function.uncurry ψ') (t, x)) :
    nullFormQ v w φ (ψ + ψ') t x = nullFormQ v w φ ψ t x + nullFormQ v w φ ψ' t x := by
  rw [← nullFormQ_anticomm, nullFormQ_add_fun_left v w φ hψ hψ', neg_add, nullFormQ_anticomm,
    nullFormQ_anticomm]

/-- `Q_{vw}` is odd in the first function. -/
@[simp]
theorem nullFormQ_neg_fun_left (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w (-φ) ψ t x = -nullFormQ v w φ ψ t x := by
  have h : Function.uncurry (-φ) = -Function.uncurry φ := rfl
  simp only [nullFormQ_def, h, fderiv_neg, neg_apply]
  ring

/-- `Q_{vw}` is odd in the second function. -/
@[simp]
theorem nullFormQ_neg_fun_right (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ (-ψ) t x = -nullFormQ v w φ ψ t x := by
  rw [← nullFormQ_anticomm, nullFormQ_neg_fun_left, nullFormQ_anticomm]

/-- `Q_{vw}` respects subtraction in the first function, for functions jointly differentiable at
`(t, x)`. -/
@[simp]
theorem nullFormQ_sub_fun_left (v w : ℝ × E) {φ φ' : ℝ → E → A} (ψ : ℝ → E → A) {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hφ' : DifferentiableAt ℝ (Function.uncurry φ') (t, x)) :
    nullFormQ v w (φ - φ') ψ t x = nullFormQ v w φ ψ t x - nullFormQ v w φ' ψ t x := by
  have h : Function.uncurry (φ - φ') = Function.uncurry φ - Function.uncurry φ' := rfl
  simp only [nullFormQ_def, h, fderiv_sub hφ hφ', sub_apply]
  ring

/-- `Q_{vw}` respects subtraction in the second function, for functions jointly differentiable at
`(t, x)`. -/
@[simp]
theorem nullFormQ_sub_fun_right (v w : ℝ × E) (φ : ℝ → E → A) {ψ ψ' : ℝ → E → A} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x))
    (hψ' : DifferentiableAt ℝ (Function.uncurry ψ') (t, x)) :
    nullFormQ v w φ (ψ - ψ') t x = nullFormQ v w φ ψ t x - nullFormQ v w φ ψ' t x := by
  rw [← nullFormQ_anticomm, nullFormQ_sub_fun_left v w φ hψ hψ', neg_sub', nullFormQ_anticomm,
    nullFormQ_anticomm]

section SMul

variable {R : Type*} [DivisionSemiring R] [Module R A] [SMulCommClass ℝ R A]
  [ContinuousConstSMul R A] [IsScalarTower R A A]

/-- `Q_{vw}` is homogeneous in the first function, for scalars in a division semiring such as `ℝ`,
or `ℂ` when `A = ℂ`. -/
@[simp]
theorem nullFormQ_smul_fun_left (c : R) (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w (c • φ) ψ t x = c • nullFormQ v w φ ψ t x := by
  have h : Function.uncurry (c • φ) = c • Function.uncurry φ := rfl
  simp only [nullFormQ_def, h, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_mul_assoc,
    smul_sub]

/-- `Q_{vw}` is homogeneous in the second function, for scalars in a division semiring such as `ℝ`,
or `ℂ` when `A = ℂ`. -/
@[simp]
theorem nullFormQ_smul_fun_right (c : R) (v w : ℝ × E) (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ (c • ψ) t x = c • nullFormQ v w φ ψ t x := by
  rw [← nullFormQ_anticomm, nullFormQ_smul_fun_left, ← smul_neg, nullFormQ_anticomm]

end SMul

/-- The forms `Q_{0j}`: along the time direction `(1, 0)` and a spatial direction `(0, y)`, for
functions jointly differentiable at `(t, x)`, `Q_{vw}(φ, ψ) = ∂ₜφ ∂_yψ - ∂_yφ ∂ₜψ`, with `∂_y` the
derivative in `x` applied to `y`. -/
theorem nullFormQ_mk_one_zero_mk_zero {φ ψ : ℝ → E → A} {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y : E) :
    nullFormQ (1, 0) (0, y) φ ψ t x =
      timeDeriv φ t x * fderiv ℝ (ψ t) x y - fderiv ℝ (φ t) x y * timeDeriv ψ t x := by
  simp [nullFormQ_def, fderiv_uncurry_apply hφ, fderiv_uncurry_apply hψ, timeDeriv_def]

/-- The forms `Q_{ij}`: along two spatial directions `(0, y)` and `(0, y')`, for functions jointly
differentiable at `(t, x)`, `Q_{vw}(φ, ψ) = ∂_yφ ∂_{y'}ψ - ∂_{y'}φ ∂_yψ`, with `∂_y` the derivative
in `x` applied to `y`. -/
theorem nullFormQ_mk_zero_mk_zero {φ ψ : ℝ → E → A} {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y y' : E) :
    nullFormQ (0, y) (0, y') φ ψ t x =
      fderiv ℝ (φ t) x y * fderiv ℝ (ψ t) x y' - fderiv ℝ (φ t) x y' * fderiv ℝ (ψ t) x y := by
  simp [nullFormQ_def, fderiv_uncurry_apply hφ, fderiv_uncurry_apply hψ]

/-- **Expansion in a basis.** For a finite basis `b` of space-time, `Q_{vw}` is the combination
`∑ᵢ ∑ⱼ vⁱ wʲ Q_{bᵢ bⱼ}` of the null forms along the basis vectors, with `vⁱ`, `wʲ` the coordinates
of `v` and `w` in `b`. -/
theorem nullFormQ_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ℝ × E)) (v w : ℝ × E)
    (φ ψ : ℝ → E → A) (t : ℝ) (x : E) :
    nullFormQ v w φ ψ t x =
      ∑ i, ∑ j, (b.repr v i * b.repr w j) • nullFormQ (b i) (b j) φ ψ t x := by
  have h := LinearMap.sum_repr_mul_repr_mul b b
    (B := (flatL ℝ (ℝ × E) A (wedgeMul (differentialOneForm ℝ (Function.uncurry φ) (t, x))
      (differentialOneForm ℝ (Function.uncurry ψ) (t, x)))).toLinearMap₁₂) v w
  simpa [Finsupp.sum_fintype, mul_smul, nullFormQ_eq_wedgeMul] using h.symm

/-- **Naturality of `Q_{vw}`.** For a continuous linear map `L` of space-time and functions
jointly differentiable at `L (t, x)`, the null form of the pullbacks `φ ∘ L`, `ψ ∘ L` along `(v, w)`
at `(t, x)` is the null form of `φ, ψ` along `(L v, L w)` at `L (t, x)`. -/
theorem nullFormQ_comp (L : (ℝ × E) →L[ℝ] ℝ × E) (v w : ℝ × E) {φ ψ : ℝ → E → A} {t : ℝ}
    {x : E} (hφ : DifferentiableAt ℝ (Function.uncurry φ) (L (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (L (t, x))) :
    nullFormQ v w (fun s y ↦ Function.uncurry φ (L (s, y)))
        (fun s y ↦ Function.uncurry ψ (L (s, y))) t x =
      nullFormQ (L v) (L w) φ ψ (L (t, x)).1 (L (t, x)).2 := by
  have h {u : ℝ → E → A} (hu : DifferentiableAt ℝ (Function.uncurry u) (L (t, x))) :
      differentialOneForm ℝ (Function.uncurry fun s y ↦ Function.uncurry u (L (s, y))) (t, x) =
        (differentialOneForm ℝ (Function.uncurry u) (L (t, x))).compContinuousLinearMap L := by
    have hu' := (hu.hasFDerivAt.comp_continuousLinearMap L (t, x)).fderiv
    ext p
    simpa [Function.uncurry_def, Function.comp_def] using DFunLike.congr_fun hu' (p 0)
  rw [nullFormQ_eq_wedgeMul, h hφ, h hψ, wedgeMul_compContinuousLinearMap,
    compContinuousLinearMap_apply_vecCons_two, nullFormQ_eq_wedgeMul, Prod.mk.eta]

/-- **The span of the null forms `Q_{vw}` is invariant under linear changes of space-time.** For a
finite basis `b` of space-time, a continuous linear map `L` and functions `φ`, `ψ` jointly
differentiable at `L (t, x)`, the null form at `(t, x)` of the pullbacks `φ ∘ L`, `ψ ∘ L` along a
pair of basis vectors is the combination `∑ₖ ∑ₗ (L bᵢ)ᵏ (L bⱼ)ˡ Q_{bₖ bₗ}(φ, ψ)` at `L (t, x)`. In
particular this holds for every Lorentz transformation. -/
theorem nullFormQ_comp_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ℝ × E))
    (L : (ℝ × E) →L[ℝ] ℝ × E) (i j : ι) {φ ψ : ℝ → E → A} {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (L (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (L (t, x))) :
    nullFormQ (b i) (b j) (fun s y ↦ Function.uncurry φ (L (s, y)))
        (fun s y ↦ Function.uncurry ψ (L (s, y))) t x =
      ∑ k, ∑ l, (b.repr (L (b i)) k * b.repr (L (b j)) l) •
        nullFormQ (b k) (b l) φ ψ (L (t, x)).1 (L (t, x)).2 := by
  rw [nullFormQ_comp L _ _ hφ hψ, nullFormQ_eq_sum b]

end Antisymmetric

/-! ### Space-time differentials and the Minkowski form -/

section Minkowski

variable [InnerProductSpace ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- The forms `Q_{0j}` of real functions on an inner product space, in terms of gradients: along
`(1, 0)` and `(0, y)`, for functions jointly differentiable at `(t, x)`,
`Q_{vw}(φ, ψ) = ∂ₜφ ⟪∇ψ, y⟫ - ⟪∇φ, y⟫ ∂ₜψ`. -/
theorem nullFormQ_mk_one_zero_mk_zero_eq_inner_gradient [CompleteSpace E]
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y : E) :
    nullFormQ (1, 0) (0, y) φ ψ t x =
      timeDeriv φ t x * ⟪gradient (ψ t) x, y⟫ - ⟪gradient (φ t) x, y⟫ * timeDeriv ψ t x := by
  simp only [nullFormQ_mk_one_zero_mk_zero hφ hψ, inner_gradient_left]

/-- The forms `Q_{ij}` of real functions on an inner product space, in terms of gradients: along
`(0, y)` and `(0, y')`, for functions jointly differentiable at `(t, x)`,
`Q_{vw}(φ, ψ) = ⟪∇φ, y⟫ ⟪∇ψ, y'⟫ - ⟪∇φ, y'⟫ ⟪∇ψ, y⟫`. -/
theorem nullFormQ_mk_zero_mk_zero_eq_inner_gradient [CompleteSpace E]
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y y' : E) :
    nullFormQ (0, y) (0, y') φ ψ t x =
      ⟪gradient (φ t) x, y⟫ * ⟪gradient (ψ t) x, y'⟫ -
        ⟪gradient (φ t) x, y'⟫ * ⟪gradient (ψ t) x, y⟫ := by
  simp only [nullFormQ_mk_zero_mk_zero hφ hψ, inner_gradient_left]

/-- **The Minkowski gradient.** For `ψ` jointly differentiable at `(t, x)`, the Minkowski form
identifies the space-time vector `(-∂ₜψ, ∇ψ)` with the differential of `ψ` at `(t, x)`: it is the
vector `∂^αψ` obtained by raising the index of `dψ`. -/
theorem minkowskiForm_neg_timeDeriv_gradient [CompleteSpace E]
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    minkowskiForm E (-timeDeriv ψ t x, gradient (ψ t) x) =
      (fderiv ℝ (Function.uncurry ψ) (t, x) : (ℝ × E) →ₗ[ℝ] ℝ) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [minkowskiForm_apply, ContinuousLinearMap.coe_coe,
    fderiv_uncurry_apply_eq_timeDeriv_add_inner_gradient hψ]
  ring

variable [FiniteDimensional ℝ E]

/-- **`Q₀` is the negative of the inverse Minkowski metric on differentials.** For functions
jointly differentiable at `(t, x)`, `Q₀(φ, ψ) = -η⁻¹(dφ, dψ)`, where `η⁻¹` is the dual of the
Minkowski form `-dt² + ⟪dx, dx⟫` on covectors. -/
theorem nullFormQ₀_eq_neg_dualForm (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    nullFormQ₀ φ ψ t x = -(minkowskiForm E).dualForm nondegenerate_minkowskiForm
      (fderiv ℝ (Function.uncurry φ) (t, x)) (fderiv ℝ (Function.uncurry ψ) (t, x)) := by
  have h : (minkowskiForm E).toDual nondegenerate_minkowskiForm
      (-timeDeriv ψ t x, gradient (ψ t) x) = fderiv ℝ (Function.uncurry ψ) (t, x) :=
    LinearMap.ext fun p ↦ by
      rw [LinearMap.BilinForm.toDual_def, minkowskiForm_neg_timeDeriv_gradient hψ]
  rw [← h, LinearMap.BilinForm.dualForm_apply_toDual_right, ContinuousLinearMap.coe_coe,
    fderiv_uncurry_apply_eq_timeDeriv_add_inner_gradient hφ, nullFormQ₀_def, real_inner_comm]
  ring

/-- **Lorentz invariance of `Q₀`.** If the linear map `Λ` of space-time preserves the Minkowski
form, that is, `Λ` is a Lorentz transformation (an element of the isometry group
`LinearMap.isometryGroup (minkowskiForm E)`), and `φ, ψ` are jointly differentiable at `Λ (t, x)`,
then `Q₀(φ ∘ Λ, ψ ∘ Λ)` at `(t, x)` is `Q₀(φ, ψ)` at `Λ (t, x)`. -/
theorem nullFormQ₀_comp {Λ : (ℝ × E) →ₗ[ℝ] ℝ × E} (hΛ : (minkowskiForm E).IsOrthogonal Λ)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (Λ (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (Λ (t, x))) :
    nullFormQ₀ (fun s y ↦ Function.uncurry φ (Λ (s, y)))
        (fun s y ↦ Function.uncurry ψ (Λ (s, y))) t x =
      nullFormQ₀ φ ψ (Λ (t, x)).1 (Λ (t, x)).2 := by
  -- Work with the continuous linear map `L` underlying `Λ`, so that the chain rule applies.
  obtain ⟨L, rfl⟩ : ∃ L : (ℝ × E) →L[ℝ] ℝ × E, (L : (ℝ × E) →ₗ[ℝ] ℝ × E) = Λ :=
    ⟨LinearMap.toContinuousLinearMap Λ, LinearMap.coe_toContinuousLinearMap Λ⟩
  simp only [ContinuousLinearMap.coe_coe] at hφ hψ ⊢
  have h {u : ℝ → E → ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) (L (t, x))) :
      HasFDerivAt (Function.uncurry fun s y ↦ Function.uncurry u (L (s, y)))
        ((fderiv ℝ (Function.uncurry u) (L (t, x))).comp L) (t, x) := by
    simpa only [Function.uncurry_def, Function.comp_def] using
      hu.hasFDerivAt.comp_continuousLinearMap L (t, x)
  rw [nullFormQ₀_eq_neg_dualForm (h hφ).differentiableAt (h hψ).differentiableAt, (h hφ).fderiv,
    (h hψ).fderiv, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.BilinForm.dualForm_comp_comp _ hΛ,
    nullFormQ₀_eq_neg_dualForm (t := (L (t, x)).1) (x := (L (t, x)).2) hφ hψ]

end Minkowski

end TauCeti
