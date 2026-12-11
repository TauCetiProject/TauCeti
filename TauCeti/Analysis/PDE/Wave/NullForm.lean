/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The null form `Q₀` and the wave operator

For functions `u : ℝ → E → F` of `(t, x) ∈ ℝ × E`, with `E` a finite-dimensional real inner
product space, `TauCeti.timeDeriv u` is the time derivative `∂_t u` and `TauCeti.waveOp u` is the
wave operator `P u = ∂_t² u - Δ u`, with Mathlib's Laplacian in `x`. For real functions `φ, ψ` the
null form is `Q₀(φ, ψ) = ∂_tφ ∂_tψ - ∇φ · ∇ψ` (`TauCeti.nullFormQ₀`).

The main identity (`TauCeti.two_mul_nullFormQ₀`) is `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` for `C²`
functions: Leibniz's rule gives `∂_t²(φψ) = φ ∂_t²ψ + 2 ∂_tφ ∂_tψ + ψ ∂_t²φ`
(`TauCeti.iteratedDeriv_two_fun_mul`) and
`Δ(φψ) = φ Δψ + 2 ∇φ · ∇ψ + ψ Δφ` (`ContDiffAt.laplacian_fun_mul`). So for solutions of
`Pφ = Pψ = 0`, `Q₀(φ, ψ) = P(φψ) / 2` (`TauCeti.nullFormQ₀_eq_half_waveOp_mul`).

The sign conventions are those of `P = ∂_t² - Δ`; Foschi and Klainerman write `□ = -P` and
`Q₀ = -∂_tφ ∂_tψ + ∇φ · ∇ψ`, so the identity has the same form in both conventions.

## Main definitions

* `TauCeti.timeDeriv`: the time derivative `∂_t u`.
* `TauCeti.waveOp`: the wave operator `P = ∂_t² - Δ`.
* `TauCeti.nullFormQ₀`: the null form `Q₀`.

## Main statements

* `TauCeti.two_mul_nullFormQ₀`: `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ`, and its pointwise form
  `TauCeti.two_mul_nullFormQ₀_of_contDiffAt`.
* `TauCeti.nullFormQ₀_eq_half_waveOp_mul`: `Q₀(φ, ψ) = P(φψ) / 2` for free waves.

## References

* D. Foschi and S. Klainerman, *Bilinear space-time estimates for homogeneous wave equations*,
  Ann. Sci. Ecole Norm. Sup. (4) 33 (2000), 211-274, Definition 13.1 and Lemma 13.2, p. 250,
  and the proof of Corollary 13.3, p. 251.
* S. Klainerman and M. Machedon, *Space-time estimates for null forms and the local existence
  theorem*, Comm. Pure Appl. Math. 46 (1993), 1221-1268, (1.4a)-(1.4b), p. 1222.
-/

public section

open InnerProductSpace Laplacian

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂_t u(t, x)` of a function of `(t, x) ∈ ℝ × E`. -/
noncomputable def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

end TimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section WaveOp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator `P u = ∂_t² u - Δ u`, with Mathlib's Laplacian in `x`. -/
noncomputable def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

/-- The wave operator is the second time derivative minus the spatial Laplacian. -/
theorem waveOp_eq_timeDeriv_timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = timeDeriv (timeDeriv u) t x - Δ (u t) x :=
  (rfl)

end WaveOp

/-- The null form `Q₀(φ, ψ) = ∂_tφ ∂_tψ - ∇φ · ∇ψ` of real functions of `(t, x)`. -/
noncomputable def nullFormQ₀ (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫_ℝ

theorem nullFormQ₀_def (φ ψ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ ψ t x =
      timeDeriv φ t x * timeDeriv ψ t x - ⟪gradient (φ t) x, gradient (ψ t) x⟫_ℝ :=
  (rfl)

/-- `Q₀` is symmetric. -/
theorem nullFormQ₀_comm (φ ψ : ℝ → E → ℝ) : nullFormQ₀ φ ψ = nullFormQ₀ ψ φ := by
  ext t x
  rw [nullFormQ₀_def, nullFormQ₀_def, mul_comm, real_inner_comm]

/-- `Q₀(φ, φ) = (∂_tφ)² - ‖∇φ‖²`. -/
theorem nullFormQ₀_self (φ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    nullFormQ₀ φ φ t x = timeDeriv φ t x ^ 2 - ‖gradient (φ t) x‖ ^ 2 := by
  rw [nullFormQ₀_def, real_inner_self_eq_norm_sq]
  ring

/-- **The null form identity** `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` at a point `(t, x)` near which
`φ` and `ψ` are `C²`. -/
theorem two_mul_nullFormQ₀_of_contDiffAt {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, x)) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x := by
  have hl {u : ℝ → E → ℝ} (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
      ContDiffAt ℝ 2 (fun s ↦ u s x) t :=
    hu.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hr {u : ℝ → E → ℝ} (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
      ContDiffAt ℝ 2 (u t) x :=
    hu.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have e (f : ℝ → ℝ) : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [nullFormQ₀_def, waveOp_def, waveOp_def, waveOp_def, timeDeriv_def, timeDeriv_def, e, e, e,
    iteratedDeriv_two_fun_mul (hl hφ) (hl hψ), (hr hφ).laplacian_fun_mul (hr hψ)]
  ring

/-- **The null form identity** `2 Q₀(φ, ψ) = P(φψ) - φ Pψ - ψ Pφ` for `C²` functions. -/
theorem two_mul_nullFormQ₀ {φ ψ : ℝ → E → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (t : ℝ) (x : E) :
    2 * nullFormQ₀ φ ψ t x =
      waveOp (fun s y ↦ φ s y * ψ s y) t x - φ t x * waveOp ψ t x - ψ t x * waveOp φ t x :=
  two_mul_nullFormQ₀_of_contDiffAt hφ.contDiffAt hψ.contDiffAt

/-- For solutions of `Pφ = Pψ = 0` at `(t, x)` that are `C²` near `(t, x)`,
`Q₀(φ, ψ) = P(φψ) / 2` there. -/
theorem nullFormQ₀_eq_half_waveOp_mul {φ ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, x)) (hφ₀ : waveOp φ t x = 0)
    (hψ₀ : waveOp ψ t x = 0) :
    nullFormQ₀ φ ψ t x = waveOp (fun s y ↦ φ s y * ψ s y) t x / 2 := by
  have h := two_mul_nullFormQ₀_of_contDiffAt hφ hψ
  rw [hφ₀, hψ₀, mul_zero, mul_zero, sub_zero, sub_zero] at h
  linarith

end TauCeti
