/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The null forms `Q₀` and `Q_{αβ}`

For real functions `φ, ψ` of `(t, x) ∈ ℝ × E`, the null form is
`Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫`, with the gradient taken in `x`. It is the quadratic form of the
wave equation: by Leibniz's rule for `∂ₜ²` and for the Laplacian,
`2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` for the wave operator `P = ∂ₜ² - Δ`, so `Q₀(φ, ψ) = P(φψ) / 2`
when `φ` and `ψ` are free waves.

The identity is pointwise: at `(t, x)` it needs only that the time sections `s ↦ φ s x`,
`s ↦ ψ s x` are `C²` at `t` and that the space sections `φ t`, `ψ t` are `C²` at `x`.

The symbol of `Q₀` on the light cone is treated in
`TauCeti.Analysis.InnerProductSpace.CauchySchwarzDefect`.

The other null forms are the antisymmetric forms `Q_{vw}(φ, ψ) = ∂_vφ ∂_wψ - ∂_wφ ∂_vψ` along
space-time directions `v, w ∈ ℝ × E`: the components of `dφ ∧ dψ`. Along the time direction and the
vectors of an orthonormal basis of `E` they are the forms `Q_{αβ}`, `0 ≤ α < β ≤ d`.

Both kinds are invariant under the Lorentz group. For functions jointly differentiable at a point,
`Q₀(φ, ψ) = -η⁻¹(dφ, dψ)` for the dual `η⁻¹` of the Minkowski form `η = -dt² + ⟪dx, dx⟫`, so `Q₀`
is unchanged when `φ, ψ` are composed with a linear map preserving `η`. The forms `Q_{vw}` are
natural under every linear map `A` of space-time: `Q_{vw}(φ ∘ A, ψ ∘ A) = Q_{Av, Aw}(φ, ψ) ∘ A`,
so their span is invariant under every linear change of space-time, Lorentz or not.

## Main definitions

* `TauCeti.nullFormQ₀ φ ψ t x`: the null form `∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫` at `(t, x)`.
* `TauCeti.nullFormQ v w φ ψ t x`: the antisymmetric null form `∂_vφ ∂_wψ - ∂_wφ ∂_vψ` at `(t, x)`.

## Main statements

* `TauCeti.nullFormQ₀_comm`, `TauCeti.nullFormQ₀_self`: symmetry, and `Q₀(φ, φ) = (∂ₜφ)² - ‖∇φ‖²`.
* `TauCeti.waveOp_comp`: the scalar chain rule `P(F(u)) = F''(u) Q₀(u, u) + F'(u) Pu`.
* `TauCeti.two_mul_nullFormQ₀`: `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ`, and its form
  `TauCeti.two_mul_nullFormQ₀_of_contDiffAt` for functions that are jointly `C²` at `(t, x)`.
* `TauCeti.nullFormQ_mk_one_zero_mk_zero`, `TauCeti.nullFormQ_mk_zero_mk_zero`: the forms `Q_{0j}`
  and `Q_{ij}` in terms of `∂ₜ` and `∇`.
* `TauCeti.nullFormQ_eq_sum`: `Q_{vw}` expanded in the forms along the vectors of a basis.
* `TauCeti.nullFormQ_comp`, `TauCeti.nullFormQ_comp_eq_sum`: naturality of `Q_{vw}`, and the
  invariance of the span of the `Q_{αβ}` under linear changes of space-time.
* `TauCeti.toDual_minkowskiForm_neg_timeDeriv_gradient`: `(-∂ₜψ, ∇ψ)` is the Minkowski gradient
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

variable [NormedSpace ℝ E]

/-- The antisymmetric null form `Q_{vw}(φ, ψ) = ∂_vφ ∂_wψ - ∂_wφ ∂_vψ` of real functions of
`(t, x) ∈ ℝ × E`, along the space-time directions `v, w ∈ ℝ × E`, where `∂_v` is the derivative of
`(t, x) ↦ φ t x` in the direction `v`. For the time direction `(1, 0)` and the directions
`(0, eᵢ)` of an orthonormal basis `(eᵢ)` of `E`, these are the null forms `Q_{αβ}`. -/
def nullFormQ (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) v * fderiv ℝ (Function.uncurry ψ) (t, x) w -
    fderiv ℝ (Function.uncurry φ) (t, x) w * fderiv ℝ (Function.uncurry ψ) (t, x) v

/-- The null form `Q_{vw}` unfolds to `∂_vφ ∂_wψ - ∂_wφ ∂_vψ`. -/
theorem nullFormQ_def (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v w φ ψ t x =
      fderiv ℝ (Function.uncurry φ) (t, x) v * fderiv ℝ (Function.uncurry ψ) (t, x) w -
        fderiv ℝ (Function.uncurry φ) (t, x) w * fderiv ℝ (Function.uncurry ψ) (t, x) v :=
  (rfl)

/-- `Q_{wv} = -Q_{vw}`. -/
theorem nullFormQ_swap (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ w v φ ψ t x = -nullFormQ v w φ ψ t x := by
  rw [nullFormQ_def, nullFormQ_def]
  ring

/-- `Q_{vw}` is antisymmetric in the two functions: `-Q_{vw}(φ, ψ) = Q_{vw}(ψ, φ)`. -/
theorem nullFormQ_anticomm (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    -nullFormQ v w φ ψ t x = nullFormQ v w ψ φ t x := by
  rw [nullFormQ_def, nullFormQ_def]
  ring

/-- `Q_{vw}(φ, φ) = 0`. -/
@[simp]
theorem nullFormQ_self (v w : ℝ × E) (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v w φ φ t x = 0 := by
  rw [nullFormQ_def]
  ring

/-- `Q_{vv} = 0`. -/
@[simp]
theorem nullFormQ_same (v : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v v φ ψ t x = 0 := by
  rw [nullFormQ_def]
  ring

/-- `Q_{vw}` is additive in the first direction. -/
@[simp]
theorem nullFormQ_add_left (v v' w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ (v + v') w φ ψ t x = nullFormQ v w φ ψ t x + nullFormQ v' w φ ψ t x := by
  simp only [nullFormQ_def, map_add]
  ring

/-- `Q_{vw}` is additive in the second direction. -/
@[simp]
theorem nullFormQ_add_right (v w w' : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v (w + w') φ ψ t x = nullFormQ v w φ ψ t x + nullFormQ v w' φ ψ t x := by
  simp only [nullFormQ_def, map_add]
  ring

/-- `Q_{vw}` is homogeneous in the first direction. -/
@[simp]
theorem nullFormQ_smul_left (c : ℝ) (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ (c • v) w φ ψ t x = c * nullFormQ v w φ ψ t x := by
  simp only [nullFormQ_def, map_smul, smul_eq_mul]
  ring

/-- `Q_{vw}` is homogeneous in the second direction. -/
@[simp]
theorem nullFormQ_smul_right (c : ℝ) (v w : ℝ × E) (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v (c • w) φ ψ t x = c * nullFormQ v w φ ψ t x := by
  simp only [nullFormQ_def, map_smul, smul_eq_mul]
  ring

/-- **Expansion in a basis.** For a basis `b` of space-time, `Q_{vw}` is the combination
`∑ᵢ ∑ⱼ vⁱ wʲ Q_{bᵢ bⱼ}` of the null forms along the basis vectors, with `vⁱ`, `wʲ` the coordinates
of `v` and `w` in `b`. -/
theorem nullFormQ_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ℝ × E)) (v w : ℝ × E)
    (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ v w φ ψ t x =
      ∑ i, ∑ j, b.repr v i * b.repr w j * nullFormQ (b i) (b j) φ ψ t x := by
  have hb (f : (ℝ × E) →L[ℝ] ℝ) (u : ℝ × E) : f u = ∑ i, b.repr u i * f (b i) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [nullFormQ_def, hb (fderiv ℝ (Function.uncurry φ) (t, x)) v,
    hb (fderiv ℝ (Function.uncurry φ) (t, x)) w, hb (fderiv ℝ (Function.uncurry ψ) (t, x)) v,
    hb (fderiv ℝ (Function.uncurry ψ) (t, x)) w, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ b.repr w j * fderiv ℝ (Function.uncurry φ) (t, x) (b j) *
        (b.repr v i * fderiv ℝ (Function.uncurry ψ) (t, x) (b i))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nullFormQ_def]
  ring

/-- **Naturality of `Q_{vw}`.** For a continuous linear map `A` of space-time and functions
differentiable at `A (t, x)`, the null form of the pullbacks `φ ∘ A`, `ψ ∘ A` along `(v, w)` at
`(t, x)` is the null form of `φ, ψ` along `(A v, A w)` at `A (t, x)`. -/
theorem nullFormQ_comp (A : (ℝ × E) →L[ℝ] ℝ × E) (v w : ℝ × E) {φ ψ : ℝ → E → ℝ} {t : ℝ}
    {x : E} (hφ : DifferentiableAt ℝ (Function.uncurry φ) (A (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (A (t, x))) :
    nullFormQ v w (fun s y ↦ Function.uncurry φ (A (s, y)))
        (fun s y ↦ Function.uncurry ψ (A (s, y))) t x =
      nullFormQ (A v) (A w) φ ψ (A (t, x)).1 (A (t, x)).2 := by
  have h {u : ℝ → E → ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) (A (t, x))) :
      fderiv ℝ (Function.uncurry fun s y ↦ Function.uncurry u (A (s, y))) (t, x) =
        (fderiv ℝ (Function.uncurry u) (A (t, x))).comp A :=
    (hu.hasFDerivAt.comp (t, x) A.hasFDerivAt).fderiv
  simp only [nullFormQ_def, h hφ, h hψ, ContinuousLinearMap.comp_apply, Prod.mk.eta]

/-- **The span of the null forms `Q_{vw}` is invariant under linear changes of space-time.** For a
basis `b` of space-time and a continuous linear map `A`, the null form of the pullbacks
`φ ∘ A`, `ψ ∘ A` along a pair of basis vectors is the combination
`∑ₖ ∑ₗ (A bᵢ)ᵏ (A bⱼ)ˡ Q_{bₖ bₗ}(φ, ψ)` at `A (t, x)`. In particular this holds for every Lorentz
transformation. -/
theorem nullFormQ_comp_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ℝ × E))
    (A : (ℝ × E) →L[ℝ] ℝ × E) (i j : ι) {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (A (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (A (t, x))) :
    nullFormQ (b i) (b j) (fun s y ↦ Function.uncurry φ (A (s, y)))
        (fun s y ↦ Function.uncurry ψ (A (s, y))) t x =
      ∑ k, ∑ l, b.repr (A (b i)) k * b.repr (A (b j)) l *
        nullFormQ (b k) (b l) φ ψ (A (t, x)).1 (A (t, x)).2 := by
  rw [nullFormQ_comp A _ _ hφ hψ, nullFormQ_eq_sum b]

end Antisymmetric

/-! ### Space-time differentials and the Minkowski form -/

section Minkowski

variable [InnerProductSpace ℝ E] {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}

/-- The differential of a function of `(t, x)`, jointly differentiable there, in the direction
`(s, y)` is `s ∂ₜφ + ⟪∇φ, y⟫`. -/
private theorem fderiv_uncurry_apply_eq_timeDeriv [CompleteSpace E]
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x)) (p : ℝ × E) :
    fderiv ℝ (Function.uncurry φ) (t, x) p =
      p.1 * timeDeriv φ t x + ⟪gradient (φ t) x, p.2⟫ := by
  rw [fderiv_uncurry_apply hφ, smul_eq_mul, inner_gradient_left, timeDeriv_def]

/-- The forms `Q_{0j}`: along the time direction `(1, 0)` and a spatial direction `(0, y)`,
`Q_{vw}(φ, ψ) = ∂ₜφ ⟪∇ψ, y⟫ - ⟪∇φ, y⟫ ∂ₜψ`. -/
theorem nullFormQ_mk_one_zero_mk_zero [CompleteSpace E]
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y : E) :
    nullFormQ (1, 0) (0, y) φ ψ t x =
      timeDeriv φ t x * ⟪gradient (ψ t) x, y⟫ - ⟪gradient (φ t) x, y⟫ * timeDeriv ψ t x := by
  simp [nullFormQ_def, fderiv_uncurry_apply_eq_timeDeriv hφ,
    fderiv_uncurry_apply_eq_timeDeriv hψ]

/-- The forms `Q_{ij}`: along two spatial directions `(0, y)` and `(0, y')`,
`Q_{vw}(φ, ψ) = ⟪∇φ, y⟫ ⟪∇ψ, y'⟫ - ⟪∇φ, y'⟫ ⟪∇ψ, y⟫`. -/
theorem nullFormQ_mk_zero_mk_zero [CompleteSpace E]
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) (y y' : E) :
    nullFormQ (0, y) (0, y') φ ψ t x =
      ⟪gradient (φ t) x, y⟫ * ⟪gradient (ψ t) x, y'⟫ -
        ⟪gradient (φ t) x, y'⟫ * ⟪gradient (ψ t) x, y⟫ := by
  simp [nullFormQ_def, fderiv_uncurry_apply_eq_timeDeriv hφ,
    fderiv_uncurry_apply_eq_timeDeriv hψ]

variable [FiniteDimensional ℝ E]

/-- **The Minkowski gradient.** The Minkowski form identifies the space-time vector
`(-∂ₜψ, ∇ψ)` with the differential of `ψ` at `(t, x)`: it is the vector `∂^αψ` obtained by raising
the index of `dψ`. -/
theorem toDual_minkowskiForm_neg_timeDeriv_gradient
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    (minkowskiForm E).toDual nondegenerate_minkowskiForm (-timeDeriv ψ t x, gradient (ψ t) x) =
      (fderiv ℝ (Function.uncurry ψ) (t, x) : (ℝ × E) →ₗ[ℝ] ℝ) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.BilinForm.toDual_def, minkowskiForm_apply, ContinuousLinearMap.coe_coe,
    fderiv_uncurry_apply_eq_timeDeriv hψ]
  ring

/-- **`Q₀` is the inverse Minkowski metric on differentials.** For functions jointly
differentiable at `(t, x)`, `Q₀(φ, ψ) = -η⁻¹(dφ, dψ)`, where `η⁻¹` is the dual of the Minkowski
form `-dt² + ⟪dx, dx⟫` on covectors. -/
theorem nullFormQ₀_eq_neg_dualForm (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    nullFormQ₀ φ ψ t x = -(minkowskiForm E).dualForm nondegenerate_minkowskiForm
      (fderiv ℝ (Function.uncurry φ) (t, x)) (fderiv ℝ (Function.uncurry ψ) (t, x)) := by
  rw [← toDual_minkowskiForm_neg_timeDeriv_gradient hψ,
    LinearMap.BilinForm.dualForm_apply_toDual_right, ContinuousLinearMap.coe_coe,
    fderiv_uncurry_apply_eq_timeDeriv hφ, nullFormQ₀_def, real_inner_comm]
  ring

/-- **Lorentz invariance of `Q₀`.** If the linear map `Λ` of space-time preserves the Minkowski
form, that is, `Λ` is a Lorentz transformation (an element of the isometry group
`LinearMap.isometryGroup (minkowskiForm E)`), and `φ, ψ` are differentiable at `Λ (t, x)`, then
`Q₀(φ ∘ Λ, ψ ∘ Λ)` at `(t, x)` is `Q₀(φ, ψ)` at `Λ (t, x)`. -/
theorem nullFormQ₀_comp {Λ : (ℝ × E) →ₗ[ℝ] ℝ × E} (hΛ : (minkowskiForm E).IsOrthogonal Λ)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (Λ (t, x)))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (Λ (t, x))) :
    nullFormQ₀ (fun s y ↦ Function.uncurry φ (Λ (s, y)))
        (fun s y ↦ Function.uncurry ψ (Λ (s, y))) t x =
      nullFormQ₀ φ ψ (Λ (t, x)).1 (Λ (t, x)).2 := by
  have h {u : ℝ → E → ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) (Λ (t, x))) :
      HasFDerivAt (Function.uncurry fun s y ↦ Function.uncurry u (Λ (s, y)))
        ((fderiv ℝ (Function.uncurry u) (Λ (t, x))).comp (LinearMap.toContinuousLinearMap Λ))
        (t, x) :=
    hu.hasFDerivAt.comp (t, x) (LinearMap.toContinuousLinearMap Λ).hasFDerivAt
  rw [nullFormQ₀_eq_neg_dualForm (h hφ).differentiableAt (h hψ).differentiableAt,
    nullFormQ₀_eq_neg_dualForm (by rwa [Prod.mk.eta]) (by rwa [Prod.mk.eta]), Prod.mk.eta,
    (h hφ).fderiv, (h hψ).fderiv, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap,
    LinearMap.BilinForm.dualForm_comp_comp _ hΛ]

end Minkowski

end TauCeti
