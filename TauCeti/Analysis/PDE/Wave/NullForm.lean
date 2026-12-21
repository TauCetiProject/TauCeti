/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The null form `Q₀`

For real functions `φ, ψ` of `(t, x) ∈ ℝ × E`, the null form is
`Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫`, with the gradient taken in `x`. It is the quadratic form of the
wave equation: by Leibniz's rule for `∂ₜ²` and for the Laplacian,
`2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` for the wave operator `P = ∂ₜ² - Δ`, so `Q₀(φ, ψ) = P(φψ) / 2`
when `φ` and `ψ` are free waves.

The identity is pointwise: at `(t, x)` it needs only that the time sections `s ↦ φ s x`,
`s ↦ ψ s x` are `C²` at `t` and that the space sections `φ t`, `ψ t` are `C²` at `x`.

The symbol of `Q₀` on the light cone is treated in
`TauCeti.Analysis.InnerProductSpace.CauchySchwarzDefect`.

## Main definitions

* `TauCeti.nullFormQ₀ φ ψ t x`: the null form `∂ₜφ ∂ₜψ - ⟪∇φ, ∇ψ⟫` at `(t, x)`.

## Main statements

* `TauCeti.nullFormQ₀_comm`, `TauCeti.nullFormQ₀_self`: symmetry, and `Q₀(φ, φ) = (∂ₜφ)² - ‖∇φ‖²`.
* `TauCeti.waveOp_comp`: the scalar chain rule `P(F(u)) = F''(u) Q₀(u, u) + F'(u) Pu`.
* `TauCeti.two_mul_nullFormQ₀`: `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ`, and its form
  `TauCeti.two_mul_nullFormQ₀_of_contDiffAt` for functions that are jointly `C²` at `(t, x)`.

## References

* Foschi and Klainerman, Ann. Sci. École Norm. Sup. (4) 33 (2000) 211-274, Definition 13.1,
  p. 250, and the proof of Corollary 13.3, p. 251.
* Klainerman and Machedon, Comm. Pure Appl. Math. 46 (1993) 1221-1268, (1.4a)-(1.4b),
  p. 1222.

These sources write `Q₀ = -∂ₜφ ∂ₜψ + ⟪∇φ, ∇ψ⟫` and `□ = -P`, so the identity has the same form.
-/

public section

noncomputable section

open scoped Laplacian RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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

end TauCeti
