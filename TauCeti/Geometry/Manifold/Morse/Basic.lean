/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Morse functions on smooth manifolds

This file lifts nondegenerate critical points and Morse functions from normed spaces to smooth
manifolds without boundary. A critical point is nondegenerate when the coordinate expression of
the function in the preferred extended chart has a nondegenerate critical point in the sense of
`TauCeti.IsNondegenerateCriticalPoint`. The latter notion is invariant under smooth changes of
coordinates, so this is the usual intrinsic definition.

`IsMorseOn I f s` additionally requires `f` to be smooth on `s` and every critical point in `s`
to be nondegenerate. The smoothness condition is what distinguishes a Morse function from the
weaker normed-space predicate `HasNondegenerateCriticalPointsOn`, which deliberately imposes no
regularity away from critical points. On a normed vector space, the manifold definitions reduce
exactly to the existing calculus definitions.

This is the manifold-level starting point for Morse homology: stable and unstable manifolds,
Morse--Smale trajectory spaces, and the Morse differential are attached to a Morse function on a
manifold, rather than to a function on one global coordinate space.

## Main declarations

* `TauCeti.IsManifoldNondegenerateCriticalPoint`: a nondegenerate critical point of a
  real-valued function on a smooth manifold.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.contMDiffAt`: such a function is `C²` at the point.
* `Filter.EventuallyEq.isManifoldNondegenerateCriticalPoint_iff`: nondegeneracy at a point depends
  only on the germ of the function there.
* `TauCeti.IsMorseOn`: a smooth function whose critical points in a set are nondegenerate.
* `TauCeti.IsMorse`: a Morse function on the whole manifold.
* `TauCeti.isManifoldNondegenerateCriticalPoint_modelSpace_iff` and
  `TauCeti.isMorseOn_modelSpace_iff`: comparison with the normed-space definitions.

The definition follows Audin--Damian, *Morse Theory and Floer Homology*, Chapter 1.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable [TopologicalSpace M] [ChartedSpace H M]
variable {f g : M → ℝ} {s t : Set M} {x : M}

/-- A point `x` is a nondegenerate critical point of `f` when, in the preferred extended chart at
`x`, the coordinate expression of `f` has a nondegenerate critical point. As with `mfderiv` and
`ContMDiff`, the definition carries no smoothness or boundary hypotheses; it is the intended
chart-independent notion when `I.Boundaryless` and `IsManifold I ∞ M` hold, and results relying on
intrinsic meaning assume these. For models with boundary the unconstrained Hessian is not the
boundary Morse condition, which is a different theory. -/
def IsManifoldNondegenerateCriticalPoint (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) :
    Prop :=
  IsNondegenerateCriticalPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x)

/-- The coordinate characterization of a nondegenerate critical point. -/
theorem isManifoldNondegenerateCriticalPoint_iff (I : ModelWithCorners ℝ E H) :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      IsNondegenerateCriticalPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  Iff.rfl

/-- A function with a nondegenerate critical point is `C²` there. -/
theorem IsManifoldNondegenerateCriticalPoint.contMDiffAt {I : ModelWithCorners ℝ E H}
    (h : IsManifoldNondegenerateCriticalPoint I f x) : ContMDiffAt I 𝓘(ℝ) 2 f x :=
  contMDiffAt_iff_source.2 <| contMDiffWithinAt_iff_contDiffWithinAt.2
    (((isManifoldNondegenerateCriticalPoint_iff I).mp h).contDiffAt.contDiffWithinAt)

/-- Negating a function preserves its nondegenerate critical points. -/
theorem IsManifoldNondegenerateCriticalPoint.neg {I : ModelWithCorners ℝ E H}
    (h : IsManifoldNondegenerateCriticalPoint I f x) :
    IsManifoldNondegenerateCriticalPoint I (-f) x := by
  rw [isManifoldNondegenerateCriticalPoint_iff] at h ⊢
  have hfun : (-f) ∘ (extChartAt I x).symm = -(f ∘ (extChartAt I x).symm) := by
    funext y
    rfl
  rw [hfun]
  exact h.neg

/-- Being a nondegenerate critical point is invariant under negating the function. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_neg_iff {I : ModelWithCorners ℝ E H} :
    IsManifoldNondegenerateCriticalPoint I (-f) x ↔ IsManifoldNondegenerateCriticalPoint I f x :=
  ⟨fun h ↦ by simpa using h.neg, IsManifoldNondegenerateCriticalPoint.neg⟩

/-- Being a nondegenerate critical point is invariant under scaling the function by a nonzero
constant. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_const_smul_iff {I : ModelWithCorners ℝ E H}
    {c : ℝ} (hc : c ≠ 0) :
    IsManifoldNondegenerateCriticalPoint I (c • f) x ↔
      IsManifoldNondegenerateCriticalPoint I f x := by
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff,
    Pi.smul_comp, isNondegenerateCriticalPoint_const_smul_iff hc]

/-- Nondegeneracy of a critical point depends only on the germ of the function there. -/
theorem IsManifoldNondegenerateCriticalPoint.congr_of_eventuallyEq {I : ModelWithCorners ℝ E H}
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsManifoldNondegenerateCriticalPoint I g x := by
  rw [isManifoldNondegenerateCriticalPoint_iff] at h ⊢
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  exact h.congr_of_eventuallyEq (hfg.comp_tendsto ht)

/-- Whether `x` is a nondegenerate critical point depends only on the germ of the function at `x`.
-/
theorem _root_.Filter.EventuallyEq.isManifoldNondegenerateCriticalPoint_iff
    {I : ModelWithCorners ℝ E H} (hfg : f =ᶠ[𝓝 x] g) :
    IsManifoldNondegenerateCriticalPoint I f x ↔ IsManifoldNondegenerateCriticalPoint I g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg, fun h ↦ h.congr_of_eventuallyEq hfg.symm⟩

/-- On a normed vector space with its self-model manifold structure, a manifold nondegenerate
critical point is exactly a nondegenerate critical point in the existing calculus sense. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_modelSpace_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {h : V → ℝ} {v : V} :
    IsManifoldNondegenerateCriticalPoint (modelWithCornersSelf ℝ V) h v ↔
      IsNondegenerateCriticalPoint h v := by
  simp only [IsManifoldNondegenerateCriticalPoint, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq]

/-- A function is Morse on `s` when it is smooth there and every critical point in `s` is a
nondegenerate critical point. Criticality is tested in the same preferred coordinates used by
`IsManifoldNondegenerateCriticalPoint`; on a vector space this is exactly `fderiv ℝ f x = 0`. -/
def IsMorseOn (I : ModelWithCorners ℝ E H) (f : M → ℝ) (s : Set M) : Prop :=
  ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s ∧
    ∀ x, x ∈ s →
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 →
        IsManifoldNondegenerateCriticalPoint I f x

/-- The introduction and elimination rule for a function being Morse on a set. -/
theorem isMorseOn_iff {I : ModelWithCorners ℝ E H} :
    IsMorseOn I f s ↔
      ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s ∧
        ∀ x, x ∈ s →
          fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 →
            IsManifoldNondegenerateCriticalPoint I f x :=
  Iff.rfl

/-- A function which is Morse on a set is smooth there. -/
theorem IsMorseOn.contMDiffOn {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) : ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s :=
  h.1

/-- Every critical point of a function which is Morse on `s` is a nondegenerate critical point. -/
theorem IsMorseOn.isManifoldNondegenerateCriticalPoint {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) (hx : x ∈ s)
    (hcrit : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  h.2 x hx hcrit

/-- The coordinate expression of a function which is Morse on `s` is differentiable at the chart
image of every point of `s`: either the point is not critical, so the derivative is nonzero, or it
is a nondegenerate critical point, where the coordinate expression is twice continuously
differentiable. -/
theorem IsMorseOn.differentiableAt_comp_extChartAt_symm {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) (hx : x ∈ s) :
    DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  by_cases hcrit : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0
  · exact ((isManifoldNondegenerateCriticalPoint_iff I).1
      (h.isManifoldNondegenerateCriticalPoint hx hcrit)).contDiffAt.differentiableAt two_ne_zero
  · exact not_not.1 fun hd ↦ hcrit (fderiv_zero_of_not_differentiableAt hd)

/-- The restriction of a Morse function to a smaller set is Morse there. -/
theorem IsMorseOn.mono {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f t) (hst : s ⊆ t) : IsMorseOn I f s :=
  ⟨h.contMDiffOn.mono hst, fun _ hx ↦ h.isManifoldNondegenerateCriticalPoint (hst hx)⟩

/-- Being Morse is a local property: a function is Morse on `s` if each point of `s` has a
neighbourhood on which it is Morse. -/
theorem isMorseOn_of_forall_exists_mem_nhds {I : ModelWithCorners ℝ E H}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, IsMorseOn I f t) : IsMorseOn I f s := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨t, ht, hft⟩ := h x hx
    exact (hft.contMDiffOn.contMDiffAt ht).contMDiffWithinAt
  · obtain ⟨t, ht, hft⟩ := h x hx
    exact hft.isManifoldNondegenerateCriticalPoint (mem_of_mem_nhds ht)

/-- A function which agrees on an open set with a function Morse there is Morse there. -/
theorem IsMorseOn.congr {I : ModelWithCorners ℝ E H} (h : IsMorseOn I f s) (hs : IsOpen s)
    (hfg : EqOn g f s) : IsMorseOn I g s := by
  refine ⟨h.contMDiffOn.congr hfg, fun x hx hcrit ↦ ?_⟩
  have hgf : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  have hchart : g ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      f ∘ (extChartAt I x).symm :=
    hgf.comp_tendsto ht
  rw [hchart.fderiv_eq] at hcrit
  exact (h.isManifoldNondegenerateCriticalPoint hx hcrit).congr_of_eventuallyEq hgf.symm

/-- Negating a function preserves the property of being Morse on a set. -/
theorem IsMorseOn.neg {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) : IsMorseOn I (-f) s := by
  have hneg : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (fun y : ℝ ↦ -y) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  refine ⟨hneg.comp_contMDiffOn h.contMDiffOn, ?_⟩
  intro x hx hcrit
  apply (h.isManifoldNondegenerateCriticalPoint hx ?_).neg
  have hfun : (-f) ∘ (extChartAt I x).symm = -(f ∘ (extChartAt I x).symm) := by
    funext y
    rfl
  rw [hfun, fderiv_neg] at hcrit
  simpa using congrArg Neg.neg hcrit

/-- Being Morse on a set is invariant under negating the function. -/
@[simp]
theorem isMorseOn_neg_iff {I : ModelWithCorners ℝ E H} :
    IsMorseOn I (-f) s ↔ IsMorseOn I f s :=
  ⟨fun h ↦ by simpa using h.neg, IsMorseOn.neg⟩

/-- On a normed vector space, being Morse on `s` means being smooth on `s` and having
nondegenerate critical points there in the existing calculus sense. -/
@[simp]
theorem isMorseOn_modelSpace_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} {u : Set V} :
    IsMorseOn (modelWithCornersSelf ℝ V) h u ↔
      ContDiffOn ℝ ∞ h u ∧ HasNondegenerateCriticalPointsOn h u := by
  simp only [IsMorseOn, contMDiffOn_iff_contDiffOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    isManifoldNondegenerateCriticalPoint_modelSpace_iff, id_eq,
    hasNondegenerateCriticalPointsOn_iff]

/-- A Morse function is a function which is Morse on the whole manifold. -/
def IsMorse (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop :=
  IsMorseOn I f univ

/-- Being Morse on the whole manifold is being a Morse function. -/
@[simp]
theorem isMorseOn_univ {I : ModelWithCorners ℝ E H} : IsMorseOn I f univ ↔ IsMorse I f :=
  Iff.rfl

/-- Every function is Morse on the empty set. -/
@[simp]
theorem isMorseOn_empty {I : ModelWithCorners ℝ E H} : IsMorseOn I f ∅ :=
  ⟨contMDiffOn_empty, fun _ hx ↦ hx.elim⟩

/-- Every function on an empty manifold is Morse. -/
theorem isMorse_of_isEmpty [IsEmpty M] {I : ModelWithCorners ℝ E H} : IsMorse I f := by
  rw [← isMorseOn_univ, univ_eq_empty_iff.2 ‹_›]
  exact isMorseOn_empty

/-- A function is Morse exactly when it is smooth and all of its critical points are
nondegenerate. -/
theorem isMorse_iff {I : ModelWithCorners ℝ E H} :
    IsMorse I f ↔
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f ∧
        ∀ x,
          fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 →
            IsManifoldNondegenerateCriticalPoint I f x := by
  simp [IsMorse, isMorseOn_iff, contMDiffOn_univ]

/-- A Morse function is smooth. -/
theorem IsMorse.contMDiff {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f) : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f := by
  rw [IsMorse] at h
  rw [← contMDiffOn_univ]
  exact h.contMDiffOn

/-- Every critical point of a Morse function is a nondegenerate critical point. -/
theorem IsMorse.isManifoldNondegenerateCriticalPoint {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f)
    (hcrit : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    IsManifoldNondegenerateCriticalPoint I f x := by
  rw [IsMorse] at h
  exact h.isManifoldNondegenerateCriticalPoint (mem_univ x) hcrit

/-- A point where the derivative of a Morse function vanishes is a nondegenerate critical
point. -/
theorem IsMorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] (hf : IsMorse I f)
    (hx : mfderiv I 𝓘(ℝ) f x = 0) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  hf.isManifoldNondegenerateCriticalPoint
    (mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm.1 hx)

/-- A Morse function is Morse on every subset. -/
theorem IsMorse.isMorseOn {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f) (s : Set M) : IsMorseOn I f s := by
  rw [IsMorse] at h
  exact h.mono (subset_univ s)

/-- Negating a Morse function gives a Morse function. -/
theorem IsMorse.neg {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f) : IsMorse I (-f) := by
  rw [IsMorse] at h ⊢
  exact h.neg

/-- Being Morse is invariant under negating the function. -/
@[simp]
theorem isMorse_neg_iff {I : ModelWithCorners ℝ E H} :
    IsMorse I (-f) ↔ IsMorse I f :=
  ⟨fun h ↦ by simpa using h.neg, IsMorse.neg⟩

/-- Scaling a Morse function by a nonzero constant gives a Morse function. -/
theorem IsMorse.const_smul {I : ModelWithCorners ℝ E H} (h : IsMorse I f) {c : ℝ}
    (hc : c ≠ 0) : IsMorse I (c • f) := by
  rw [IsMorse, isMorseOn_iff] at h ⊢
  refine ⟨fun x hx ↦ (contDiff_const_smul c).comp_contMDiffWithinAt (h.1 x hx),
    fun x hx hcrit ↦ ?_⟩
  rw [isManifoldNondegenerateCriticalPoint_const_smul_iff hc]
  refine h.2 x hx ?_
  rwa [Pi.smul_comp, fderiv_const_smul_field, Pi.smul_apply, smul_eq_zero, or_iff_right hc]
    at hcrit

/-- Being Morse is invariant under scaling the function by a nonzero constant. -/
@[simp]
theorem isMorse_const_smul_iff {I : ModelWithCorners ℝ E H} {c : ℝ} (hc : c ≠ 0) :
    IsMorse I (c • f) ↔ IsMorse I f :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul (inv_ne_zero hc),
    fun h ↦ h.const_smul hc⟩

/-- On a normed vector space, a Morse function is exactly a smooth function all of whose critical
points are nondegenerate in the existing calculus sense. -/
@[simp]
theorem isMorse_modelSpace_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} :
    IsMorse (modelWithCornersSelf ℝ V) h ↔
      ContDiff ℝ ∞ h ∧ HasNondegenerateCriticalPointsOn h univ := by
  rw [IsMorse, isMorseOn_modelSpace_iff, contDiffOn_univ]

/-- On a manifold modelled on a zero-dimensional space every function is a Morse function: the
manifold is discrete, so every function is smooth, and in a chart the function is a function on
the zero space, whose Hessian is invertible. -/
theorem isMorse_of_subsingleton [Subsingleton E] {I : ModelWithCorners ℝ E H} : IsMorse I f := by
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  refine isMorse_iff.2 ⟨contMDiff_of_discreteTopology, fun x _ ↦ ?_⟩
  -- In the chart at `x`, `f` reads as a function on the zero space `E`, hence a constant.
  have hc : f ∘ (extChartAt I x).symm = fun _ ↦ f x := funext fun y ↦ by
    rw [Subsingleton.elim y (extChartAt I x x), Function.comp_apply, extChartAt_to_inv]
  rw [isManifoldNondegenerateCriticalPoint_iff, hc]
  refine ⟨contDiffAt_const, fderiv_const_apply _, ?_⟩
  exact .of_inverse (g := 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end TauCeti

end
