/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp

/-!
# The time derivative and the wave operator

For a function `u : ℝ → E → F` of time `t ∈ ℝ` and position `x ∈ E`, this file defines the time
derivative `∂ₜu(t, x)` and the wave operator `Pu = ∂ₜ²u - Δu`, with Mathlib's derivative `deriv`
in `t` and Mathlib's Laplacian `Δ` in `x`. Both are pointwise: they need no regularity of `u`,
and where a derivative does not exist, Mathlib's convention gives the value `0`. The file also
proves the chain rule for the wave operator of a composite `g ∘ u`, and what it says when `g ∘ u` is
constant or equal to `u`.

## Main definitions

* `TauCeti.timeDeriv u t x`: the time derivative `∂ₜu(t, x)`, the derivative of `s ↦ u s x` at `t`.
* `TauCeti.waveOp u t x`: the wave operator `Pu(t, x) = ∂ₜ²u(t, x) - Δu(t, x)` on a
  finite-dimensional real inner product space `E`.

## Main statements

* `TauCeti.timeDeriv_def`, `TauCeti.waveOp_def`: the unfolding lemmas.
* `ContDiffAt.waveOp_fun_comp`: the chain rule
  `P(g ∘ u) = Dg(u)(Pu) + D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu)`, with `∂ᵢ` the derivatives along
  any orthonormal basis of `E`.
* `ContDiffAt.fderiv_apply_waveOp_of_comp_eq`: if `g ∘ u` is constant, then
  `Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))`.
* `Set.EqOn.waveOp_eq_fderiv_apply_waveOp_add`: if `r` fixes every point of a set in which `u`
  takes its values, then `Pu = Dr(u)(Pu) + D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped Laplacian Topology

namespace TauCeti

section TimeDeriv

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative `∂ₜu(t, x)` of a function `u` of `(t, x) ∈ ℝ × E`: the derivative of
`s ↦ u s x` at `t`. -/
def timeDeriv (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s ↦ u s x) t

/-- The time derivative unfolds to the derivative of the time section. -/
theorem timeDeriv_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t :=
  (rfl)

end TimeDeriv

section WaveOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator `Pu = ∂ₜ²u - Δu` of a function `u` of `(t, x) ∈ ℝ × E`: the second
derivative of `s ↦ u s x` at `t` minus the Laplacian of `u t` at `x`. -/
def waveOp (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (deriv fun s ↦ u s x) t - Δ (u t) x

/-- The wave operator unfolds to `∂ₜ²u - Δu`. -/
theorem waveOp_def (u : ℝ → E → F) (t : ℝ) (x : E) :
    waveOp u t x = deriv (deriv fun s ↦ u s x) t - Δ (u t) x :=
  (rfl)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : ℝ → E → F} {t : ℝ} {x : E}

/-- **The chain rule for the wave operator.** If `g` is `C²` at `u(t, x)` and the time and space
sections of `u` through `(t, x)` are `C²`, then
`P(g ∘ u) = Dg(u)(Pu) + D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu)` at `(t, x)`, where `∂ᵢ` is the
derivative along the `i`-th vector of an orthonormal basis `b` of `E`. -/
theorem _root_.ContDiffAt.waveOp_fun_comp {g : F → G} (hg : ContDiffAt ℝ 2 g (u t x))
    (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t) (hux : ContDiffAt ℝ 2 (u t) x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    waveOp (fun s y ↦ g (u s y)) t x = fderiv ℝ g (u t x) (waveOp u t x) +
      (fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (b i)) (fderiv ℝ (u t) x (b i))) := by
  have hT := iteratedDeriv_two_comp (γ := fun s ↦ u s x) hg hut
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hT
  simp only [waveOp_def, hT, hg.laplacian_fun_comp hux b, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, timeDeriv_def, map_sub]
  abel

/-- If `g` is `C²` at `u(t, x)`, the time and space sections of `u` through `(t, x)` are `C²`, and
`g ∘ u` is constant along them near `t` and near `x`, then
`Dg(u)(Pu) = -(D²g(u)(∂ₜu, ∂ₜu) - Σᵢ D²g(u)(∂ᵢu, ∂ᵢu))` at `(t, x)`, where `∂ᵢ` is the derivative
along the `i`-th vector of an orthonormal basis `b` of `E`. -/
theorem _root_.ContDiffAt.fderiv_apply_waveOp_of_comp_eq {g : F → G} {c : G}
    (hg : ContDiffAt ℝ 2 g (u t x)) (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hct : ∀ᶠ s in 𝓝 t, g (u s x) = c)
    (hcx : ∀ᶠ y in 𝓝 x, g (u t y) = c) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    fderiv ℝ g (u t x) (waveOp u t x) =
      -(fderiv ℝ (fderiv ℝ g) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ g) (u t x) (fderiv ℝ (u t) x (b i))
          (fderiv ℝ (u t) x (b i))) := by
  -- `g ∘ u` is constant near the time section and near the space section, so `P(g ∘ u) = 0`
  have hT : (fun s ↦ g (u s x)) =ᶠ[𝓝 t] fun _ ↦ c := hct
  have hX : (fun y ↦ g (u t y)) =ᶠ[𝓝 x] fun _ ↦ c := hcx
  have hP : waveOp (fun s y ↦ g (u s y)) t x = 0 := by
    rw [waveOp_def, hT.deriv.deriv_eq, (laplacian_congr_nhds hX).self_of_nhds]
    simp
  rw [eq_neg_iff_add_eq_zero, ← hP, hg.waveOp_fun_comp hut hux b]

/-- **The wave operator of a map into a retract.** Let `r` fix every point of `N` and be `C²` at
`u(t, x)`. If the time and space sections of `u` through `(t, x)` are `C²` and take values in `N`
near `t` and near `x`, then `Pu = Dr(u)(Pu) + D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)` at
`(t, x)`, where `∂ᵢ` is the derivative along the `i`-th vector of an orthonormal basis `b` of
`E`. -/
theorem _root_.Set.EqOn.waveOp_eq_fderiv_apply_waveOp_add {N : Set F} {r : F → F}
    (hrN : EqOn r id N) (hr : ContDiffAt ℝ 2 r (u t x)) (hut : ContDiffAt ℝ 2 (fun s ↦ u s x) t)
    (hux : ContDiffAt ℝ 2 (u t) x) (hNt : ∀ᶠ s in 𝓝 t, u s x ∈ N) (hNx : ∀ᶠ y in 𝓝 x, u t y ∈ N)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    waveOp u t x = fderiv ℝ r (u t x) (waveOp u t x) +
      (fderiv ℝ (fderiv ℝ r) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ r) (u t x) (fderiv ℝ (u t) x (b i)) (fderiv ℝ (u t) x (b i))) := by
  -- `r ∘ u = u` near the time section and near the space section, so `P(r ∘ u) = Pu`
  have hT : (fun s ↦ r (u s x)) =ᶠ[𝓝 t] fun s ↦ u s x := hNt.mono fun _ h ↦ hrN h
  have hX : (fun y ↦ r (u t y)) =ᶠ[𝓝 x] u t := hNx.mono fun _ h ↦ hrN h
  have hP : waveOp (fun s y ↦ r (u s y)) t x = waveOp u t x := by
    rw [waveOp_def, waveOp_def, hT.deriv.deriv_eq, (laplacian_congr_nhds hX).self_of_nhds]
  exact hP.symm.trans (hr.waveOp_fun_comp hut hux b)

end WaveOp

end TauCeti
