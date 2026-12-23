/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.ODE.LyapunovStability.CompleteOrbit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.LyapunovStability.OmegaLimit
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.OmegaLimit
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# LaSalle's invariance principle

Let `f` be a locally Lipschitz vector field on a proper real normed space `E` (for instance a
`C¹` field on a finite-dimensional space), let `γ` solve `x′ = f x` on `[0, ∞)` with bounded
image, and let `V : E → ℝ` be differentiable at the points of the closure of that image, with
nonpositive derivative `fderiv ℝ V (γ t) (f (γ t))` along `f` at every point of `γ`. *LaSalle's
invariance principle* (`TauCeti.eventually_mem_thickening_completeOrbitSet`) says that `γ`
approaches the set of points lying on complete solutions along which this derivative vanishes:
for every `ε > 0`, `γ t` eventually lies in the `ε`-thickening of
`completeOrbitSet f {x | fderiv ℝ V x (f x) = 0}`. As the thickening of the empty set is empty,
that set is in particular nonempty. When `γ` stays in a closed set `S` and no point other than
`x₀` lies on a complete solution inside `S` along which this derivative vanishes, `γ` converges
to `x₀`
(`TauCeti.tendsto_of_completeOrbitSet_subset_singleton`); this is the form in which the principle
yields asymptotic stability.

It is derived from a statement about the ω-limit set `{y | MapClusterPt y atTop γ}`
(`TauCeti.setOf_mapClusterPt_subset_completeOrbitSet_inter`): through each of its points passes a
complete solution that stays in the ω-limit set and along which the derivative of `V` along `f`
vanishes. Indeed `V ∘ γ` does not increase and is bounded below, so it converges and `V` is
constant on the ω-limit set; the complete solutions inside the ω-limit set
(`TauCeti.setOf_mapClusterPt_subset_completeOrbitSet`) therefore keep `V` constant.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.15 with Lemmas 6.5 to 6.7.
-/

public section

open Bornology Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {f : E → E}
  {V : E → ℝ} {γ : ℝ → E}

/-- Along a solution of `x′ = f x` on `[0, ∞)` with bounded image, a function `V` that is
differentiable at the points of the closure of the image, with nonpositive derivative along `f`
at the points of the solution, converges at `+∞`. -/
private theorem exists_tendsto_comp_of_fderiv_apply_nonpos
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)) (hb : IsBounded (γ '' Ici 0))
    (hV : ∀ x ∈ closure (γ '' Ici 0), DifferentiableAt ℝ V x)
    (hdec : ∀ t ≥ 0, fderiv ℝ V (γ t) (f (γ t)) ≤ 0) :
    ∃ c, Tendsto (V ∘ γ) atTop (𝓝 c) := by
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ t) (f (γ t))) (Ici 0) t := fun t ht ↦
    (hV _ (subset_closure (mem_image_of_mem γ ht))).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  have hanti : AntitoneOn (V ∘ γ) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ hdec t (interior_subset ht)
  refine ⟨_, tendsto_atTop_ciInf_of_antitoneOn_Ici hanti ?_⟩
  rw [image_comp]
  exact (hb.isCompact_closure.bddBelow_image fun x hx ↦
    (hV x hx).continuousAt.continuousWithinAt).mono (image_mono subset_closure)

/-- **The ω-limit set in LaSalle's invariance principle.** Let `f` be a locally Lipschitz vector
field on a proper real normed space, let `γ` solve `x′ = f x` on `[0, ∞)` with bounded image, and
let `V` be differentiable at the points of the closure of that image, with nonpositive derivative
`fderiv ℝ V (γ t) (f (γ t))` along `f` for `t ≥ 0`. Then through every cluster point of `γ` at
`+∞` passes a solution defined for all real times whose values are cluster points of `γ` at `+∞`
at which the derivative of `V` along `f` vanishes.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.15. -/
theorem setOf_mapClusterPt_subset_completeOrbitSet_inter (hf : LocallyLipschitz f)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)) (hb : IsBounded (γ '' Ici 0))
    (hV : ∀ x ∈ closure (γ '' Ici 0), DifferentiableAt ℝ V x)
    (hdec : ∀ t ≥ 0, fderiv ℝ V (γ t) (f (γ t)) ≤ 0) :
    {y | MapClusterPt y atTop γ} ⊆
      completeOrbitSet f ({y | MapClusterPt y atTop γ} ∩ {x | fderiv ℝ V x (f x) = 0}) := by
  obtain ⟨c, hc⟩ := exists_tendsto_comp_of_fderiv_apply_nonpos hγ hb hV hdec
  have hcl : ∀ y, MapClusterPt y atTop γ → y ∈ closure (γ '' Ici 0) := fun y hy ↦
    mapClusterPt_atTop_iff_forall_mem_closure.1 hy 0
  -- `V` takes the value `c` on the ω-limit set.
  have hVc : ∀ y, MapClusterPt y atTop γ → V y = c := fun y hy ↦
    hc.mapClusterPt_iff_eq.1 (hy.continuousAt_comp (hV y (hcl y hy)).continuousAt)
  intro y hy
  obtain ⟨η, hη₀, hη, hηΩ⟩ := mem_completeOrbitSet_iff.1
    (setOf_mapClusterPt_subset_completeOrbitSet hf hγ hb hy)
  refine mem_completeOrbitSet_iff.2 ⟨η, hη₀, hη, fun t ↦ ⟨hηΩ t, ?_⟩⟩
  -- Along `η`, `V` is the constant `c`, so its derivative along `f` vanishes.
  have hconst : V ∘ η = fun _ ↦ c := funext fun s ↦ hVc _ (hηΩ s)
  have hderiv : HasDerivAt (V ∘ η) (fderiv ℝ V (η t) (f (η t))) t :=
    (hV _ (hcl _ (hηΩ t))).hasFDerivAt.comp_hasDerivAt t (hη t)
  rw [hconst] at hderiv
  exact hderiv.unique (hasDerivAt_const t c)

/-- **LaSalle's invariance principle.** Let `f` be a locally Lipschitz vector field on a proper
real normed space, let `γ` solve `x′ = f x` on `[0, ∞)` with bounded image, and let `V` be
differentiable at the points of the closure of that image, with nonpositive derivative
`fderiv ℝ V (γ t) (f (γ t))` along `f` for `t ≥ 0`. Then for every `ε > 0`, `γ t` lies, for all
large `t`, within `ε` of a point on a solution defined for all real times along which the
derivative of `V` along `f` vanishes.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.15. -/
theorem eventually_mem_thickening_completeOrbitSet (hf : LocallyLipschitz f)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)) (hb : IsBounded (γ '' Ici 0))
    (hV : ∀ x ∈ closure (γ '' Ici 0), DifferentiableAt ℝ V x)
    (hdec : ∀ t ≥ 0, fderiv ℝ V (γ t) (f (γ t)) ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, γ t ∈ thickening ε (completeOrbitSet f {x | fderiv ℝ V x (f x) = 0}) :=
  (eventually_mem_thickening_setOf_mapClusterPt_atTop hb hε).mono fun _ ht ↦
    thickening_subset_of_subset ε
      ((setOf_mapClusterPt_subset_completeOrbitSet_inter hf hγ hb hV hdec).trans
        (completeOrbitSet_monotone f inter_subset_right)) ht

/-- **LaSalle's invariance principle, convergence to a point.** Let `f` be a locally Lipschitz
vector field on a proper real normed space, let `γ` solve `x′ = f x` on `[0, ∞)` with bounded
image contained in a closed set `S`, and let `V` be differentiable at the points of the closure of
that image, with nonpositive derivative `fderiv ℝ V (γ t) (f (γ t))` along `f` for `t ≥ 0`. If no
point other than `x₀` lies on a solution defined for all real times that stays in `S` and keeps
the derivative of `V` along `f` zero, then `γ t` tends to `x₀`.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.15. -/
theorem tendsto_of_completeOrbitSet_subset_singleton (hf : LocallyLipschitz f)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)) (hb : IsBounded (γ '' Ici 0))
    (hV : ∀ x ∈ closure (γ '' Ici 0), DifferentiableAt ℝ V x)
    (hdec : ∀ t ≥ 0, fderiv ℝ V (γ t) (f (γ t)) ≤ 0) {S : Set E} (hS : IsClosed S)
    (hγS : MapsTo γ (Ici 0) S) {x₀ : E}
    (h : completeOrbitSet f (S ∩ {x | fderiv ℝ V x (f x) = 0}) ⊆ {x₀}) :
    Tendsto γ atTop (𝓝 x₀) := by
  -- The ω-limit set lies in `S`, so its points on complete solutions inside it are `x₀`.
  have hΩS : {y | MapClusterPt y atTop γ} ⊆ S := fun y hy ↦
    hS.closure_subset_iff.2 (image_subset_iff.2 hγS)
      (mapClusterPt_atTop_iff_forall_mem_closure.1 hy 0)
  exact hb.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop 0).mono fun t ht ↦ subset_closure (mem_image_of_mem γ ht))
    fun y _ hy ↦ h (completeOrbitSet_monotone f (inter_subset_inter_left _ hΩS)
      (setOf_mapClusterPt_subset_completeOrbitSet_inter hf hγ hb hV hdec hy))

end TauCeti
