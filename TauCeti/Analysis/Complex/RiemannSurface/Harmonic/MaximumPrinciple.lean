/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Identity theorem and strong maximum principle for harmonic functions on Riemann surfaces

A real-valued harmonic function on a Riemann surface is real-analytic when read in a preferred
chart, by `InnerProductSpace.HarmonicAt.analyticAt`. Viewing the surface as a real charted space
modelled on `ℂ`, the identity theorem `TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt`
for `C^ω` functions therefore propagates local constancy to whole preconnected sets: two real-valued
harmonic functions on a preconnected set `U` of a Riemann surface that agree on a neighborhood of
one point of `U` agree on all of `U`. Applying this real-valued identity theorem to `ℓ ∘ f` and
`ℓ ∘ g` for every continuous linear functional `ℓ` on the codomain extends the statement to
harmonic functions with values in an arbitrary real normed space
(`TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq`); in particular a
harmonic function vanishing near one point of `U` vanishes on `U`.

Combining this with local constancy of subharmonic functions at a local maximum
(`TauCeti.RiemannSurface.SubharmonicAt.eventually_eq_of_isLocalMax`) gives the strong
maximum and minimum principles on Riemann surfaces: a real-valued harmonic function on a
preconnected set with an interior local maximum (or minimum, or attained maximum or minimum) is
constant on the set.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq`: two harmonic
  functions with values in a real normed space on a preconnected set that agree near one point
  agree throughout.
* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`: such a
  harmonic function vanishing near one point of a preconnected set vanishes throughout.
* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_const_of_isLocalMax`, `..._of_isMaxOn`, and their
  minimum counterparts: the strong maximum and minimum principles for real-valued harmonic
  functions.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (local behaviour of holomorphic functions; the identity theorem).
* L. C. Evans, *Partial Differential Equations*, Chapter 2, Section 2.2 (the strong maximum
  principle for harmonic functions).
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {U : Set X} {a : X}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The identity theorem for real-valued harmonic functions on a Riemann surface, deduced from
`TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt` applied to the real charted space
with model `ℂ`: harmonic functions are `C^ω` in the preferred charts. -/
private theorem eqOn_of_preconnected_of_eventuallyEq_real {f g : X → ℝ}
    (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) (hU : IsPreconnected U)
    {x₀ : X} (hx₀ : x₀ ∈ U) (hfg : f =ᶠ[𝓝 x₀] g) :
    EqOn f g U := by
  -- A harmonic function is `C^ω` in the preferred chart of the real charted space on `ℂ`.
  have hCω : ∀ {u : X → ℝ}, HarmonicOnNhd u U → ∀ x ∈ U,
      ContMDiffAt (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ)) ω u x := fun {u} hu x hx => by
    rw [contMDiffAt_iff_contDiffAt_comp_extChartAt_symm]
    have h : ContDiffAt ℝ ω (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      (InnerProductSpace.HarmonicAt.analyticAt
        ((harmonicAt_def u x).1 ((harmonicOnNhd_def u U).1 hu x hx))).contDiffAt
    simpa only [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply] using h
  exact TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt (hCω hf) (hCω hg) hU hx₀ hfg

/-- **Identity theorem for harmonic functions on a Riemann surface.** Two functions with values in
a real normed space harmonic on a preconnected set `U` of a Riemann surface that agree on a
neighborhood of a point `x₀ ∈ U` agree on all of `U`. -/
theorem HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq {f g : X → F}
    (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) (hU : IsPreconnected U)
    {x₀ : X} (hx₀ : x₀ ∈ U) (hfg : f =ᶠ[𝓝 x₀] g) :
    EqOn f g U := by
  -- Test the agreement against every continuous linear functional on the codomain.
  intro x hx
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L => ?_
  have hLf : HarmonicOnNhd (L ∘ f) U := hf.comp_CLM L
  have hLg : HarmonicOnNhd (L ∘ g) U := hg.comp_CLM L
  exact eqOn_of_preconnected_of_eventuallyEq_real hLf hLg hU hx₀ (hfg.fun_comp L) hx

/-- **Identity theorem, vanishing form.** A function with values in a real normed space harmonic on
a preconnected set `U` of a Riemann surface that vanishes on a neighborhood of a point of `U`
vanishes on all of `U`. -/
theorem HarmonicOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero {f : X → F}
    (hf : HarmonicOnNhd f U) (hU : IsPreconnected U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hf₀ : f =ᶠ[𝓝 x₀] 0) : EqOn f 0 U :=
  hf.eqOn_of_preconnected_of_eventuallyEq (harmonicOnNhd_const (0 : F)) hU hx₀ hf₀

/-- **Strong maximum principle on a Riemann surface.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface has a local maximum at a point `a ∈ U`, then it is
constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMax
    {f : X → ℝ}
    (ha : a ∈ U) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmax : IsLocalMax f a) :
  EqOn f (Function.const X (f a)) U := by
  -- A harmonic function is subharmonic, so local constancy at `a` spreads over `U`.
  have hsub : SubharmonicAt f a :=
    (subharmonicOnNhd_def f U).1 hf.subharmonicOnNhd a ha
  have hconst_near : f =ᶠ[𝓝 a] Function.const X (f a) := by
    filter_upwards [hsub.eventually_eq_of_isLocalMax hmax] with y hy
    simpa only [Function.const_apply] using hy
  exact hf.eqOn_of_preconnected_of_eventuallyEq (harmonicOnNhd_const (f a)) hU
    ha hconst_near

/-- **Strong maximum principle, global-extremum form.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface attains a maximum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMaxOn
    {f : X → ℝ}
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmax : IsMaxOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMax (mem_of_mem_nhds hUa) hU (hmax.isLocalMax hUa)

/-- **Strong minimum principle on a Riemann surface.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface has a local minimum at a point `a ∈ U`, then it is
constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMin
    {f : X → ℝ}
    (ha : a ∈ U) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmin : IsLocalMin f a) :
  EqOn f (Function.const X (f a)) U := by
  have h := hf.neg.eqOn_const_of_isLocalMax ha hU hmin.neg
  intro y hy
  have h' := h hy
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using h'

/-- **Strong minimum principle, global-extremum form.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface attains a minimum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMinOn
    {f : X → ℝ}
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmin : IsMinOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMin (mem_of_mem_nhds hUa) hU (hmin.isLocalMin hUa)

end TauCeti.RiemannSurface
