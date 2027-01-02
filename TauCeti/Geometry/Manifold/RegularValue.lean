/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regular points and regular values of maps between manifolds

A point `x` is a *regular point* of a map `f : M → N` between manifolds when the manifold
derivative `mfderiv I J f x` is surjective, and `y : N` is a *regular value* of `f` when every
point of the fibre `f ⁻¹' {y}` is a regular point. A value outside the range of `f` is regular.
These are the points and values at which a mapping degree is counted. Sard's theorem
(`TauCeti.dense_isRegularValue`) says that the regular values of a differentiable map from a
Lindelöf real manifold to a real manifold, both modelled on finite-dimensional spaces of the same
dimension and of class at least `C¹`, are dense.

Read in the extended charts at arbitrary points `x₀` and `y₀` whose sources contain `x` and
`f x`, a point `x` at which `f` is continuous is regular exactly when the Fréchet derivative of the
coordinate expression of `f` within `range I` is surjective. This is how flat statements about
critical points transfer to manifolds, including manifolds with boundary or corners.

## Main definitions

* `TauCeti.IsRegularPoint I J f x`: the manifold derivative of `f` at `x` is surjective.
* `TauCeti.IsRegularValue I J f y`: every point of the fibre of `f` over `y` is regular.

## Main results

* `TauCeti.isRegularValue_iff_notMem_image`: the regular values are the complement of the image
  of the set of non-regular points.
* `TauCeti.IsRegularValue.restrict`: restricting the source to an open subset preserves regular
  values.
* `TauCeti.isRegularValue_restrict_of_forall_isRegularPoint`: every value of the restriction of a
  map to an open set of regular points is a regular value.
* `TauCeti.IsRegularValue.comp`: precomposing with a map regular on the fibre preserves regular
  values.
* `TauCeti.exists_isRegularValue_forall_mem_Ioo`: a continuous real function on a compact
  manifold takes all its values strictly between two regular values.
* `TauCeti.isRegularPoint_iff_surjective_fderivWithin`: regularity read in arbitrary charts.
* `TauCeti.isRegularPoint_iff_surjective_fderiv_extChartAt`: the same on a boundaryless source,
  with the Fréchet derivative of the coordinate expression.
* `TauCeti.isRegularPoint_iff_surjective_fderiv`: for maps between normed spaces, regularity is
  surjectivity of the Fréchet derivative.
* `TauCeti.isRegularPoint_iff_deriv_ne_zero`: for scalar functions of one variable, regularity is
  non-vanishing of the derivative.
* `TauCeti.isRegularPoint_iff_injective_mfderiv`: between models of the same finite dimension,
  regularity is injectivity of the manifold derivative.
* `TauCeti.IsRegularPoint.finiteDimensional`: at a regular point, a finite-dimensional source model
  space forces the target model space to be finite-dimensional.
* `TauCeti.isRegularPoint_iff_isInvertible_mfderiv`: between models of the same finite dimension
  over a complete field, regularity is invertibility of the manifold derivative.
* `TauCeti.isRegularPoint_comp_iff`: a composite of differentiable maps is regular exactly when
  the derivative of the outer map sends the tangent image of the inner map onto the target; in
  particular the outer map is then regular (`TauCeti.IsRegularPoint.of_comp`).
* `TauCeti.isRegularPoint_of_comp_eventuallyEq_id`: a point of a differentiable local right
  inverse of a map is a regular point of the map.
* `IsLocalDiffeomorphAt.isRegularPoint`, `IsLocalDiffeomorph.isRegularValue`: a local
  diffeomorphism is regular at every point, so every value of a local diffeomorphism is regular.
* `TauCeti.isRegularPoint_snd`: the second projection of a product is regular everywhere.
* `ContinuousLinearEquiv.comp_isRegularPoint_iff`, `ContinuousLinearEquiv.comp_isRegularValue_iff`:
  postcomposing a map into a normed space with a continuous linear equivalence preserves regular
  points and regular values.
* `IsLocalDiffeomorphAt.isRegularPoint_comp_iff`, `IsLocalDiffeomorph.isRegularValue_comp_iff`,
  `Diffeomorph.isRegularPoint_comp_iff`, `Diffeomorph.isRegularValue_comp_iff`: precomposing
  with a `C^n` local diffeomorphism (whose range contains the fibre, for regular values) or
  diffeomorphism (`n ≠ 0`)
  preserves regular points and regular values.
* `IsLocalDiffeomorph.isRegularValue_comp`: a regular value stays regular after precomposing with
  a `C^n` local diffeomorphism (`n ≠ 0`), surjective or not.
* `TauCeti.isRegularPoint_transContinuousLinearEquiv_left_iff`,
  `TauCeti.isRegularValue_transContinuousLinearEquiv_left_iff`: continuous linear changes of
  source model coordinates preserve regular points and regular values.
* `TauCeti.IsRegularPoint.mdifferentiableAt`: a map into a normed space is differentiable at its
  regular points.
* `TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq`: a map into a level set `f ⁻¹' {y}`
  near a point has tangent images there in the kernel of the derivative of `f`.
* `TauCeti.IsRegularPoint.surjective_mfderiv_comp_mfderiv` and
  `TauCeti.IsRegularPoint.comp_of_sup_range_mfderiv_eq_top`: the derivative of `f` maps the tangent
  image of a map transverse to a regular level onto the target.
* `TauCeti.IsRegularPoint.finrank_ker_mfderiv_add_finrank` and
  `TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`: at a regular point the kernel of the
  derivative has codimension the dimension of the target, and it is the tangent image of every
  immersion into the level from a manifold of that dimension.
* `TauCeti.IsRegularPoint.finrank_eq_add_finrank`: if `f` has a regular point, `dim M - dim N = n`
  gives `dim M = n + dim N`.
* `TauCeti.IsRegularPoint.surjective_fderiv_comp_extChartAt_symm`,
  `TauCeti.IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm_add_finrank` and
  `TauCeti.IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm`: on a boundaryless manifold, at
  a regular point of a map into a normed space the derivative in the preferred extended chart is
  surjective, with kernel of codimension the dimension of the target, so of codimension one for
  scalar functions.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4 (regular points and values) and Theorem 6.10 (Sard).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {x : M} {y : N}

variable (I J) in
/-- A point `x` is a regular point of `f` when the manifold derivative of `f` at `x` is
surjective. Where `f` is not differentiable its manifold derivative is `0`, so such a point is
regular only when the model of the target is the zero space. -/
def IsRegularPoint (f : M → N) (x : M) : Prop :=
  Surjective (mfderiv I J f x)

variable (I J) in
/-- A value `y` is a regular value of `f` when every point of the fibre of `f` over `y` is a
regular point. In particular every value outside the range of `f` is regular. -/
def IsRegularValue (f : M → N) (y : N) : Prop :=
  ∀ x, f x = y → IsRegularPoint I J f x

theorem isRegularPoint_iff : IsRegularPoint I J f x ↔ Surjective (mfderiv I J f x) :=
  Iff.rfl

theorem isRegularValue_iff : IsRegularValue I J f y ↔ ∀ x, f x = y → IsRegularPoint I J f x :=
  Iff.rfl

/-- A point of the fibre over a regular value is a regular point. -/
theorem IsRegularValue.isRegularPoint (hy : IsRegularValue I J f y) (hx : f x = y) :
    IsRegularPoint I J f x :=
  hy x hx

/-- Regularity at a point depends only on the germ of the map there. -/
theorem IsRegularPoint.congr_of_eventuallyEq {g : M → N} (hf : IsRegularPoint I J f x)
    (hgf : g =ᶠ[𝓝 x] f) : IsRegularPoint I J g x := by
  rw [isRegularPoint_iff, hgf.mfderiv_eq, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective]
  exact hf

/-- A value is regular exactly when it is not the image of a non-regular point. -/
theorem isRegularValue_iff_notMem_image :
    IsRegularValue I J f y ↔ y ∉ f '' {x | ¬ IsRegularPoint I J f x} := by
  simp only [IsRegularValue, mem_image, mem_ofPred_eq, not_exists, not_and]
  exact forall_congr' fun x ↦ by tauto

/-- The set of regular values is the complement of the image of the non-regular points. -/
theorem setOf_isRegularValue_eq_compl_image :
    {y | IsRegularValue I J f y} = (f '' {x | ¬ IsRegularPoint I J f x})ᶜ :=
  ext fun _ ↦ isRegularValue_iff_notMem_image

/-- A value outside the range of `f` is a regular value. -/
theorem isRegularValue_of_notMem_range (hy : y ∉ range f) : IsRegularValue I J f y :=
  fun x hx ↦ (hy ⟨x, hx⟩).elim

/-- Every value of the identity is a regular value. -/
theorem isRegularValue_id (y : M) : IsRegularValue I I (id : M → M) y := fun _ _ ↦ by
  rw [isRegularPoint_iff, mfderiv_id, ContinuousLinearMap.coe_id']
  exact surjective_id

/-- On a manifold modelled on the zero space, no point is a regular point of a map to a manifold
modelled on a nonzero space: the derivative is defined on the zero space and cannot be
surjective. -/
theorem not_isRegularPoint_of_subsingleton [Subsingleton E] [Nontrivial E'] :
    ¬IsRegularPoint I J f x := fun h ↦ by
  have : Subsingleton (TangentSpace I x) := ‹Subsingleton E›
  have : Nontrivial (TangentSpace J (f x)) := ‹Nontrivial E'›
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace J (f x))
  obtain ⟨u, hu⟩ := h v
  rw [Subsingleton.elim u 0, map_zero] at hu
  exact hv hu.symm

/-- On a manifold modelled on the zero space, a value of a map to a manifold modelled on a nonzero
space is regular exactly when it is not attained: every attained value is critical, and a regular
level is empty. -/
theorem isRegularValue_iff_notMem_range_of_subsingleton [Subsingleton E] [Nontrivial E'] :
    IsRegularValue I J f y ↔ y ∉ range f :=
  ⟨fun h ⟨x, hx⟩ ↦ not_isRegularPoint_of_subsingleton (h x hx), isRegularValue_of_notMem_range⟩

variable (I J) in
/-- Read in the extended charts at `x₀` and `y₀`, whose sources contain `x` and `f x`, a point
`x` at which `f` is continuous is regular exactly when the Fréchet derivative within `range I` of
the coordinate expression of `f` is surjective at the chart image of `x`. The charts need not be
centred at `x` and `f x`. -/
theorem isRegularPoint_iff_surjective_fderivWithin [IsManifold I 1 M] [IsManifold J 1 N]
    {x₀ : M} {y₀ : N} (hc : ContinuousAt f x) (hx : x ∈ (chartAt H x₀).source)
    (hfx : f x ∈ (chartAt H' y₀).source) :
    IsRegularPoint I J f x ↔ Surjective (fderivWithin 𝕜
      (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ x)) := by
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hfx' : f x ∈ (extChartAt J y₀).source := by rwa [extChartAt_source]
  rw [hc.fderivWithin_extChartAt_comp_extChartAt_symm hx' hfx', isRegularPoint_iff]
  -- Both tangent coordinate changes are invertible, so they do not affect surjectivity.
  have hT : Bijective (tangentCoordChange J (f x) y₀ (f x)) :=
    (tangentBundleCore J N).coordChange_bijective (i := achart H' (f x)) (j := achart H' y₀)
      (mem_chart_source H' (f x)) hfx
  have hS : Surjective (tangentCoordChange I x₀ x x) :=
    ((tangentBundleCore I M).coordChange_bijective (i := achart H x₀) (j := achart H x)
      hx (mem_chart_source H x)).surjective
  -- The coercion of a composite of continuous linear maps is the composite of the coercions, and
  -- the tangent spaces are the model spaces by definition, so `exact` matches the two sides.
  exact ((Surjective.of_comp_iff' hT _).trans (Surjective.of_comp_iff _ hS)).symm

/-- For a map into a normed space, regularity is surjectivity of the vector-valued manifold
derivative. The canonical target tangent-space identification preserves surjectivity. -/
theorem isRegularPoint_iff_surjective_mvfderiv {g : M → E'} :
    IsRegularPoint I 𝓘(𝕜, E') g x ↔ Surjective (mvfderiv I g x) := by
  rw [isRegularPoint_iff]
  symm
  simpa only [mvfderiv, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] using
    EquivLike.comp_surjective (mfderiv I 𝓘(𝕜, E') g x) (NormedSpace.fromTangentSpace (g x))

/-- The vector-valued manifold derivative has the same kernel as the manifold derivative:
the canonical target tangent-space identification does not change the kernel. -/
@[simp]
theorem ker_mvfderiv {g : M → E'} :
    (mvfderiv I g x).ker = (mfderiv I 𝓘(𝕜, E') g x).ker :=
  (NormedSpace.fromTangentSpace (g x)).toLinearEquiv.ker_comp _

/-- For a scalar function, regularity is equivalent to a nonzero differential, read in the
scalar field using `mvfderiv`. No differentiability hypothesis is needed. -/
theorem isRegularPoint_iff_mvfderiv_ne_zero {g : M → 𝕜} :
    IsRegularPoint I 𝓘(𝕜) g x ↔ mvfderiv I g x ≠ 0 := by
  rw [isRegularPoint_iff_surjective_mvfderiv, ContinuousLinearMap.surjective_iff_ne_zero]

/-- The manifold derivative of a map into a manifold with nonzero model space, for instance of a
scalar function, does not vanish on a regular level. -/
theorem IsRegularValue.mfderiv_ne_zero [Nontrivial E'] (hy : IsRegularValue I J f y)
    (hx : f x = y) : mfderiv I J f x ≠ 0 := fun h ↦
  have : Nontrivial (TangentSpace J (f x)) := inferInstanceAs (Nontrivial E')
  LinearMap.ne_zero_of_surjective (isRegularPoint_iff.1 (hy.isRegularPoint hx))
    (by simp [h])

/-- For a map between normed spaces, a regular point is a point at which the Fréchet derivative
is surjective. -/
theorem isRegularPoint_iff_surjective_fderiv {f : E → E'} {x : E} :
    IsRegularPoint 𝓘(𝕜, E) 𝓘(𝕜, E') f x ↔ Surjective (fderiv 𝕜 f x) := by
  -- `mfderiv_eq_fderiv` conjugates by the identifications of tangent spaces with `E` and `E'`.
  rw [isRegularPoint_iff, mfderiv_eq_fderiv]
  exact (EquivLike.comp_surjective _ (NormedSpace.fromTangentSpace (f x)).symm).trans
    (EquivLike.surjective_comp (NormedSpace.fromTangentSpace x) _)

/-- A point of the scalar field is a regular point of a scalar function exactly when the derivative
there is not zero. -/
theorem isRegularPoint_iff_deriv_ne_zero {f : 𝕜 → 𝕜} {t : 𝕜} :
    IsRegularPoint 𝓘(𝕜) 𝓘(𝕜) f t ↔ deriv f t ≠ 0 := by
  rw [isRegularPoint_iff_surjective_fderiv, ContinuousLinearMap.surjective_iff_ne_zero, ne_eq,
    ne_eq, ContinuousLinearMap.ext_ring_iff, fderiv_apply_one_eq_deriv, zero_apply]

/-- Translation by a constant is regular at every point of a normed vector space. -/
theorem isRegularPoint_sub_const (c x : E) :
    IsRegularPoint 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : E ↦ y - c) x := by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_sub_const, fderiv_fun_id]
  exact Function.surjective_id

/-- Every value of the first projection of a product of normed spaces is a regular value. -/
theorem isRegularValue_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (y : E) :
    IsRegularValue 𝓘(𝕜, E × F) 𝓘(𝕜, E) (Prod.fst : E × F → E) y := fun _ _ ↦ by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_fst, ContinuousLinearMap.coe_fst']
  exact Prod.fst_surjective

/-- Between manifolds modelled on finite-dimensional spaces of the same dimension, a point is
regular exactly when the manifold derivative there is injective. -/
theorem isRegularPoint_iff_injective_mfderiv [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsRegularPoint I J f x ↔ Injective (mfderiv I J f x) :=
  -- `TangentSpace I x` is `E` and `TangentSpace J (f x)` is `E'` by definition, so `hdim` and
  -- the `FiniteDimensional` instances apply to the tangent spaces.
  isRegularPoint_iff.trans (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I J f x : TangentSpace I x →ₗ[𝕜] TangentSpace J (f x))) hdim).symm

/-- If the source model space is finite-dimensional and there is a regular point, then the target
model space is finite-dimensional: it is the image of the derivative at that point. -/
theorem IsRegularPoint.finiteDimensional [FiniteDimensional 𝕜 E] (h : IsRegularPoint I J f x) :
    FiniteDimensional 𝕜 E' := by
  -- `TangentSpace J (f x)` is `E'` by definition.
  exact Module.Finite.of_surjective (mfderiv I J f x).toLinearMap (isRegularPoint_iff.1 h)

/-- Over a complete field, between manifolds whose model spaces have the same `Module.finrank`, the
source one being finite-dimensional, a point is regular exactly when the manifold derivative there
is invertible. -/
theorem isRegularPoint_iff_isInvertible_mfderiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsRegularPoint I J f x ↔ (mfderiv I J f x).IsInvertible := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.surjective⟩
  have : FiniteDimensional 𝕜 E' := h.finiteDimensional
  -- A bijective linear map out of a finite-dimensional space is a continuous linear equivalence.
  exact ⟨(LinearEquiv.ofBijective (mfderiv I J f x : TangentSpace I x →ₗ[𝕜] TangentSpace J (f x))
    ⟨(isRegularPoint_iff_injective_mfderiv hdim).1 h, h⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- A regular point of a map into a normed space is a point of differentiability. Without
differentiability the derivative is `0`, so the target is the zero space and the map is constant. -/
theorem IsRegularPoint.mdifferentiableAt {g : M → E'} (h : IsRegularPoint I 𝓘(𝕜, E') g x) :
    MDifferentiableAt I 𝓘(𝕜, E') g x := by
  by_contra hg
  rw [isRegularPoint_iff, mfderiv_zero_of_not_mdifferentiableAt hg] at h
  have : Subsingleton E' := ⟨fun a b ↦ by
    obtain ⟨_, ha⟩ := h a
    obtain ⟨_, hb⟩ := h b
    exact ha.symm.trans hb⟩
  exact hg ((mdifferentiableAt_const (c := g x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _))

section Composition

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {g : P → M} {p : P}

/-- A composite is regular at a point if both maps are regular at the corresponding points. Where
a map is not differentiable its manifold derivative is `0`, so regularity then forces the target
tangent space to be trivial and the composite is regular for that reason. -/
theorem IsRegularPoint.comp (hf : IsRegularPoint I J f (g p))
    (hg : IsRegularPoint K I g p) : IsRegularPoint K J (f ∘ g) p :=
  isRegularPoint_iff.2 (surjective_mfderiv_comp (isRegularPoint_iff.1 hf) (isRegularPoint_iff.1 hg))

/-- A composite `f ∘ g` of differentiable maps is regular at `p` exactly when the derivative of
`f` at `g p` maps the tangent image of `g` at `p` onto the tangent space of the target. For the
inclusion `g` of a submanifold this reads regularity of the restriction of `f` on the tangent
space of the submanifold. -/
theorem isRegularPoint_comp_iff (hfd : MDifferentiableAt I J f (g p))
    (hgd : MDifferentiableAt K I g p) :
    IsRegularPoint K J (f ∘ g) p ↔
      (mfderiv K I g p).range.map (mfderiv I J f (g p)).toLinearMap = ⊤ := by
  rw [isRegularPoint_iff, mfderiv_comp p hfd hgd, ← LinearMap.range_comp, LinearMap.range_eq_top,
    ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_coe]

/-- If a composite `f ∘ g` of differentiable maps is regular at `p`, then `f` is regular at
`g p`. -/
theorem IsRegularPoint.of_comp (h : IsRegularPoint K J (f ∘ g) p)
    (hfd : MDifferentiableAt I J f (g p)) (hgd : MDifferentiableAt K I g p) :
    IsRegularPoint I J f (g p) := by
  rw [isRegularPoint_iff, mfderiv_comp p hfd hgd, ContinuousLinearMap.coe_comp] at h
  exact isRegularPoint_iff.2 h.of_comp

/-- A point `s y` is a regular point of `f` if `s` is a differentiable right inverse of `f` near
`y`, that is, `f ∘ s` is the identity near `y`. -/
theorem isRegularPoint_of_comp_eventuallyEq_id {s : N → M} (hfd : MDifferentiableAt I J f (s y))
    (hsd : MDifferentiableAt J I s y) (hfs : f ∘ s =ᶠ[𝓝 y] id) : IsRegularPoint I J f (s y) :=
  ((isRegularValue_id (I := J) y).isRegularPoint rfl |>.congr_of_eventuallyEq hfs).of_comp hfd hsd

/-- A composite `f ∘ g` has `y` as a regular value if `y` is a regular value of `f` and `g` is
regular at every point of the fibre `(f ∘ g) ⁻¹' {y}`. -/
theorem IsRegularValue.comp (hf : IsRegularValue I J f y)
    (hg : ∀ p, f (g p) = y → IsRegularPoint K I g p) :
    IsRegularValue K J (f ∘ g) y :=
  fun p hp ↦ (hf (g p) hp).comp (hg p hp)

/-- A continuous linear equivalence between normed spaces is regular at every point. -/
theorem _root_.ContinuousLinearEquiv.isRegularPoint (e : E' ≃L[𝕜] E'') (z : E') :
    IsRegularPoint 𝓘(𝕜, E') 𝓘(𝕜, E'') e z := by
  rw [isRegularPoint_iff, mfderiv_eq_fderiv, e.fderiv]
  exact e.surjective

/-- Postcomposing a map into a normed space with a continuous linear equivalence preserves regular
points. -/
theorem _root_.ContinuousLinearEquiv.comp_isRegularPoint_iff (e : E' ≃L[𝕜] E'') {g : M → E'} :
    IsRegularPoint I 𝓘(𝕜, E'') (e ∘ g) x ↔ IsRegularPoint I 𝓘(𝕜, E') g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (e.isRegularPoint _).comp h⟩
  simpa [← comp_assoc] using (e.symm.isRegularPoint _).comp h

/-- Postcomposing a map into a normed space with a continuous linear equivalence `e` preserves
regular values: `e z` is a regular value of `e ∘ g` exactly when `z` is one of `g`. -/
theorem _root_.ContinuousLinearEquiv.comp_isRegularValue_iff (e : E' ≃L[𝕜] E'') {g : M → E'}
    {z : E'} : IsRegularValue I 𝓘(𝕜, E'') (e ∘ g) (e z) ↔ IsRegularValue I 𝓘(𝕜, E') g z := by
  simp only [isRegularValue_iff, comp_apply, e.injective.eq_iff, e.comp_isRegularPoint_iff]

end Composition

/-- A `C^n` local diffeomorphism at `x`, with `n ≠ 0`, has `x` as a regular point. -/
theorem _root_.IsLocalDiffeomorphAt.isRegularPoint {n : ℕ∞ω}
    (h : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) : IsRegularPoint I J f x :=
  (h.isInvertible_mfderiv hn).surjective

/-- Every value of a local diffeomorphism is a regular value: its manifold derivative is invertible
at every point. -/
theorem _root_.IsLocalDiffeomorph.isRegularValue {n : ℕ∞ω}
    (hf : IsLocalDiffeomorph I J n f) (hn : n ≠ 0) (y : N) : IsRegularValue I J f y :=
  isRegularValue_iff.2 fun x _ ↦ (hf x).isRegularPoint hn

/-- Every point of a product is a regular point of the second projection. -/
theorem isRegularPoint_snd (p : M × N) : IsRegularPoint (I.prod J) J (Prod.snd : M × N → N) p := by
  rw [isRegularPoint_iff, mfderiv_snd]
  -- The tangent space of `M × N` is the product of the tangent spaces of the factors by
  -- definition, so the pair `(0, w)` is a tangent vector of the product, and
  -- `ContinuousLinearMap.snd` sends it to `w` by definition.
  exact fun w ↦ ⟨(0, w), rfl⟩

/-- Every value of the second projection of a product is regular. -/
theorem isRegularValue_snd (y : N) : IsRegularValue (I.prod J) J (Prod.snd : M × N → N) y :=
  isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p

/-- Every point of an open subset is a regular point of its inclusion. -/
theorem isRegularPoint_subtype_val {U : TopologicalSpace.Opens M} (x : U) :
    IsRegularPoint I I (Subtype.val : U → M) x :=
  isRegularPoint_iff.2 (bijective_mfderiv_subtype_val x).surjective

/-- Restricting the source to an open subset preserves regular values. -/
theorem IsRegularValue.restrict (hreg : IsRegularValue I J f y) (U : TopologicalSpace.Opens M) :
    IsRegularValue I J (fun x : U ↦ f x) y := by
  rw [isRegularValue_iff]
  intro x hx
  exact (hreg.isRegularPoint hx).comp (isRegularPoint_subtype_val x)

/-- Every value of the restriction of a map to an open set of regular points is a regular value. -/
theorem isRegularValue_restrict_of_forall_isRegularPoint {U : TopologicalSpace.Opens M}
    (hU : ∀ x : U, IsRegularPoint I J f x) (y : N) : IsRegularValue I J (fun x : U ↦ f x) y :=
  isRegularValue_iff.2 fun x _ ↦ (hU x).comp (isRegularPoint_subtype_val x)

section Level

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {g : P → M}

/-- The tangent images at `p` of a map into a level set `f ⁻¹' {y}` near `p` lie in the kernel of
the derivative of `f`. No differentiability is needed: where `g` or `f` is not differentiable, the
tangent image is `0` or the kernel is everything. -/
theorem range_mfderiv_le_ker_mfderiv_of_eventually_eq {p : P} (hg : ∀ᶠ q in 𝓝 p, f (g q) = y) :
    (mfderiv K I g p).range ≤ (mfderiv I J f (g p)).ker := by
  by_cases hgp : MDifferentiableAt K I g p
  · by_cases hfp : MDifferentiableAt I J f (g p)
    · rintro _ ⟨v, rfl⟩
      have hfg : f ∘ g =ᶠ[𝓝 p] fun _ ↦ y := hg
      have := mfderiv_comp_apply p hfp hgp v
      rw [hfg.mfderiv_eq, mfderiv_const] at this
      exact this.symm
    · simp [mfderiv_zero_of_not_mdifferentiableAt hfp]
  · simp [mfderiv_zero_of_not_mdifferentiableAt hgp]

section Transverse

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {L : ModelWithCorners 𝕜 E₃ H₃}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₃ Q] {h : Q → M} {p : P} {q : Q}

/-- **A map transverse to a regular level.** Let `g : P → M` map into the level `f ⁻¹' {y}` near
`p`, with `g p` a regular point of `f`, and let `h : Q → M` pass through `h q = g p`. If the
tangent images of `h` and `g` there span the tangent space of `M`, then the derivative of `f` maps
the tangent image of `h` onto the tangent space of `N`. No differentiability is needed. -/
theorem IsRegularPoint.surjective_mfderiv_comp_mfderiv (hg : ∀ᶠ p' in 𝓝 p, f (g p') = y)
    (hf : IsRegularPoint I J f (g p)) (hhg : h q = g p)
    (hsup : ((mfderiv L I h q).range : Submodule 𝕜 E) ⊔ (mfderiv K I g p).range = ⊤) :
    Surjective ((mfderiv I J f (h q)).comp (mfderiv L I h q)) := by
  -- The derivatives of `f` at `h q` and at `g p` are the same map `E → E'`.
  have hfe : (mfderiv I J f (h q) : E → E') = mfderiv I J f (g p) := by
    rw [hhg]
  intro c
  obtain ⟨b, hb⟩ := isRegularPoint_iff.1 hf c
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, hab⟩ :=
    Submodule.mem_sup.1 (hsup.ge (Submodule.mem_top (x := (b : E))))
  refine ⟨a, ?_⟩
  have h0 := LinearMap.mem_ker.1
    (range_mfderiv_le_ker_mfderiv_of_eventually_eq (I := I) (J := J) hg ⟨a', rfl⟩)
  rw [ContinuousLinearMap.comp_apply, ← hb, ← hab]
  exact (congrFun hfe _).trans
    (((map_add (mfderiv I J f (g p)) _ _).trans (congrArg (_ + ·) h0)).trans (add_zero _)).symm

/-- **A map transverse to a regular level is regular for the level function.** Let `g : P → M` map
into the level `f ⁻¹' {y}` near `p`, with `g p` a regular point of `f`, and let `h : Q → M` pass
through `h q = g p`, with `f` and `h` differentiable there. If the tangent images of `h` and `g`
span the tangent space of `M`, then `q` is a regular point of `f ∘ h`. -/
theorem IsRegularPoint.comp_of_sup_range_mfderiv_eq_top (hg : ∀ᶠ p' in 𝓝 p, f (g p') = y)
    (hf : IsRegularPoint I J f (g p)) (hhg : h q = g p)
    (hsup : ((mfderiv L I h q).range : Submodule 𝕜 E) ⊔ (mfderiv K I g p).range = ⊤)
    (hfd : MDifferentiableAt I J f (h q)) (hhd : MDifferentiableAt L I h q) :
    IsRegularPoint L J (f ∘ h) q := by
  rw [isRegularPoint_iff, mfderiv_comp q hfd hhd]
  exact hf.surjective_mfderiv_comp_mfderiv hg hhg hsup

end Transverse

variable [FiniteDimensional 𝕜 E]

/-- **Dimension of the tangent space of a regular level.** At a regular point the kernel of the
derivative has codimension `dim N`. -/
theorem IsRegularPoint.finrank_ker_mfderiv_add_finrank (h : IsRegularPoint I J f x) :
    Module.finrank 𝕜 ((mfderiv I J f x).ker) + Module.finrank 𝕜 E' =
      Module.finrank 𝕜 E := by
  have := LinearMap.finrank_range_add_finrank_ker (mfderiv I J f x).toLinearMap
  rw [LinearMap.range_eq_top.2 h, finrank_top, finrank_tangentSpace, finrank_tangentSpace] at this
  rw [← this, add_comm]

/-- At a regular point the target is at most as large as the source: `dim N ≤ dim M`. Thus a
nonempty regular fibre has the dimension `dim M - dim N` without truncation of the natural-number
subtraction. -/
theorem IsRegularPoint.finrank_le (h : IsRegularPoint I J f x) :
    Module.finrank 𝕜 E' ≤ Module.finrank 𝕜 E := by
  have := h.finrank_ker_mfderiv_add_finrank
  omega

/-- If a map with target of dimension `dim N` has a regular point and `n = dim M - dim N`, then
`dim M = n + dim N`: the natural-number subtraction is exact by
`TauCeti.IsRegularPoint.finrank_le`. -/
theorem IsRegularPoint.finrank_eq_add_finrank {n : ℕ} (h : IsRegularPoint I J f x)
    (hn : Module.finrank 𝕜 E - Module.finrank 𝕜 E' = n) :
    Module.finrank 𝕜 E = n + Module.finrank 𝕜 E' :=
  (Nat.sub_eq_iff_eq_add h.finrank_le).1 hn

/-- At a regular point the kernel of the derivative has dimension `dim M - dim N`, the
subtraction being exact by `TauCeti.IsRegularPoint.finrank_le`. -/
theorem IsRegularPoint.finrank_ker_mfderiv (h : IsRegularPoint I J f x) :
    Module.finrank 𝕜 ((mfderiv I J f x).ker) = Module.finrank 𝕜 E - Module.finrank 𝕜 E' := by
  have := h.finrank_ker_mfderiv_add_finrank
  omega

/-- **The tangent space of a regular level.** Let `g : P → M` map into the level `f ⁻¹' {y}` near
`p`, with injective derivative at `p`, from a manifold of the dimension of the level. If `g p` is a
regular point of `f`, the tangent image of `g` at `p` is the kernel of the derivative of `f`. -/
theorem IsRegularPoint.range_mfderiv_eq_ker_mfderiv {p : P} (hg : ∀ᶠ q in 𝓝 p, f (g q) = y)
    (h : IsRegularPoint I J f (g p)) (hinj : Injective (mfderiv K I g p))
    (hdim : Module.finrank 𝕜 E'' + Module.finrank 𝕜 E' = Module.finrank 𝕜 E) :
    (mfderiv K I g p).range = (mfderiv I J f (g p)).ker := by
  refine Submodule.eq_of_le_of_finrank_eq (range_mfderiv_le_ker_mfderiv_of_eventually_eq hg) ?_
  rw [LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace]
  have := h.finrank_ker_mfderiv_add_finrank
  omega

end Level

section Boundaryless

variable [I.Boundaryless]

variable (I J) in
/-- On a boundaryless source, read in the extended charts at `x₀` and `y₀`, whose sources contain
`x` and `f x`, a point `x` at which `f` is continuous is regular exactly when the Fréchet
derivative of the coordinate expression of `f` is surjective at the chart image of `x`. -/
theorem isRegularPoint_iff_surjective_fderiv_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {x₀ : M} {y₀ : N} (hc : ContinuousAt f x) (hx : x ∈ (chartAt H x₀).source)
    (hfx : f x ∈ (chartAt H' y₀).source) :
    IsRegularPoint I J f x ↔ Surjective (fderiv 𝕜
      (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
  simpa only [I.range_eq_univ, fderivWithin_univ] using
    isRegularPoint_iff_surjective_fderivWithin I J hc hx hfx

/-- At a regular point of a map into a normed space on a boundaryless manifold, the coordinate
expression in the preferred extended chart has surjective derivative. -/
theorem IsRegularPoint.surjective_fderiv_comp_extChartAt_symm {g : M → E'}
    (h : IsRegularPoint I 𝓘(𝕜, E') g x) :
    Surjective (fderiv 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
  by_cases hg : MDifferentiableAt I 𝓘(𝕜, E') g x
  · have h' : Surjective (mvfderiv I g x) := (NormedSpace.fromTangentSpace (g x)).surjective.comp
      (isRegularPoint_iff.1 h)
    rwa [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm] at h'
  · -- Without differentiability the manifold derivative is `0`, so `E'` is the zero space.
    rw [isRegularPoint_iff, mfderiv_zero_of_not_mdifferentiableAt hg] at h
    intro v
    obtain ⟨_, hu⟩ := h v
    exact ⟨0, by rw [map_zero]; exact hu⟩

/-- At a regular point of a map into a normed space on a boundaryless manifold, the kernel of the
preferred-chart derivative has codimension the dimension of the target. -/
theorem IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm_add_finrank
    [FiniteDimensional 𝕜 E] {g : M → E'} (h : IsRegularPoint I 𝓘(𝕜, E') g x) :
    Module.finrank 𝕜 (fderiv 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x x)).ker +
      Module.finrank 𝕜 E' = Module.finrank 𝕜 E := by
  have := LinearMap.finrank_range_add_finrank_ker
    (fderiv 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x x) : E →ₗ[𝕜] E')
  rw [LinearMap.range_eq_top.2 h.surjective_fderiv_comp_extChartAt_symm, finrank_top] at this
  omega

/-- At a regular point of a scalar function on a boundaryless manifold, the kernel of the
preferred-chart derivative has codimension one. -/
theorem IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm
    {g : M → 𝕜} (h : IsRegularPoint I 𝓘(𝕜) g x) :
    Module.finrank 𝕜 (fderiv 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x x)).ker =
      Module.finrank 𝕜 E - 1 := by
  by_cases hE : FiniteDimensional 𝕜 E
  · have := h.finrank_ker_fderiv_comp_extChartAt_symm_add_finrank
    rw [Module.finrank_self] at this
    omega
  · -- A finite-dimensional kernel of a surjection onto `𝕜` would make `E` finite-dimensional.
    have hker : ¬ Module.Finite 𝕜
        (fderiv 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x x)).ker := fun hk ↦
      hE (Module.Finite.of_exact (LinearMap.exact_subtype_ker_map _)
        h.surjective_fderiv_comp_extChartAt_symm)
    rw [Module.finrank_of_not_finite hker, Module.finrank_of_not_finite hE]

end Boundaryless

/-- On a compact manifold, a continuous real function `f` has bounds `a ≤ b` with `a < f x < b`
for every `x`. Lying outside the range of `f`, both are regular values, and the band `f⁻¹[a, b]`
is all of `M`. -/
theorem exists_isRegularValue_forall_mem_Ioo {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    ∃ a b : ℝ, a ≤ b ∧ IsCompact (f ⁻¹' Icc a b) ∧ IsRegularValue I 𝓘(ℝ) f a ∧
      IsRegularValue I 𝓘(ℝ) f b ∧ ∀ x, f x ∈ Ioo a b := by
  obtain ⟨l, hl⟩ := (isCompact_range hf).bddBelow
  obtain ⟨t, ht⟩ := (isCompact_range hf).bddAbove
  have ha (x : M) : l - 1 < f x := by linarith [hl (mem_range_self x)]
  have hb (x : M) : f x < max (t + 1) (l - 1) :=
    lt_max_of_lt_left (by linarith [ht (mem_range_self x)])
  exact ⟨l - 1, max (t + 1) (l - 1), le_max_right _ _, (isClosed_Icc.preimage hf).isCompact,
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (ha x).ne' hx,
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hb x).ne hx, fun x ↦ ⟨ha x, hb x⟩⟩

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- Precomposing a map with a `C^n` local diffeomorphism at `x` (`n ≠ 0`) preserves regularity at
`x`. No manifold smoothness or finite-dimensionality assumption is needed. -/
theorem _root_.IsLocalDiffeomorphAt.isRegularPoint_comp_iff {φ : M' → M} {f : M → N} {x : M'}
    (hφ : IsLocalDiffeomorphAt I' I n φ x) (hn : n ≠ 0) :
    IsRegularPoint I' J (f ∘ φ) x ↔ IsRegularPoint I J f (φ x) := by
  by_cases hf : MDifferentiableAt I J f (φ x)
  · rw [isRegularPoint_iff, isRegularPoint_iff, mfderiv_comp x hf (hφ.mdifferentiableAt hn)]
    exact (hφ.isInvertible_mfderiv hn).surjective.of_comp_iff (mfderiv I J f (φ x))
  · have hcomp : ¬MDifferentiableAt I' J (f ∘ φ) x :=
      (hφ.mdifferentiableAt_comp_iff hn).not.mpr hf
    simp [isRegularPoint_iff, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hcomp, Function.Surjective]

/-- A regular value of a map stays regular after precomposing with a `C^n` local diffeomorphism
(`n ≠ 0`). No surjectivity is needed for this direction. -/
theorem _root_.IsLocalDiffeomorph.isRegularValue_comp {φ : M' → M} {f : M → N} {y : N}
    (hφ : IsLocalDiffeomorph I' I n φ) (hn : n ≠ 0) (hy : IsRegularValue I J f y) :
    IsRegularValue I' J (f ∘ φ) y :=
  isRegularValue_iff.2 fun x hx ↦ ((hφ x).isRegularPoint_comp_iff hn).2 (hy.isRegularPoint hx)

/-- A value `y` of `f` is regular exactly when it is regular for `f ∘ φ`, for a `C^n` local
diffeomorphism `φ` (`n ≠ 0`) whose range contains the fibre of `f` over `y`, for instance a
surjective one. -/
theorem _root_.IsLocalDiffeomorph.isRegularValue_comp_iff {φ : M' → M} {f : M → N} {y : N}
    (hφ : IsLocalDiffeomorph I' I n φ) (hfib : f ⁻¹' {y} ⊆ range φ) (hn : n ≠ 0) :
    IsRegularValue I' J (f ∘ φ) y ↔ IsRegularValue I J f y := by
  refine ⟨fun h ↦ isRegularValue_iff.2 fun z hz ↦ ?_, hφ.isRegularValue_comp hn⟩
  obtain ⟨x, rfl⟩ := hfib hz
  exact ((hφ x).isRegularPoint_comp_iff hn).1 (h.isRegularPoint hz)

/-- Precomposing a map with a `C^n` diffeomorphism (`n ≠ 0`) preserves regular points. No manifold
smoothness or finite-dimensionality assumption is needed. -/
theorem _root_.Diffeomorph.isRegularPoint_comp_iff (Φ : M' ≃ₘ^n⟮I', I⟯ M) (hn : n ≠ 0)
    {f : M → N} {x : M'} :
    IsRegularPoint I' J (f ∘ Φ) x ↔ IsRegularPoint I J f (Φ x) :=
  (Φ.isLocalDiffeomorph x).isRegularPoint_comp_iff hn

/-- Precomposing a map with a `C^n` diffeomorphism (`n ≠ 0`) preserves regular values. -/
theorem _root_.Diffeomorph.isRegularValue_comp_iff (Φ : M' ≃ₘ^n⟮I', I⟯ M) (hn : n ≠ 0)
    {f : M → N} {y : N} :
    IsRegularValue I' J (f ∘ Φ) y ↔ IsRegularValue I J f y :=
  Φ.isLocalDiffeomorph.isRegularValue_comp_iff (Φ.surjective.range_eq ▸ subset_univ _) hn

/-- A continuous linear change of source model coordinates preserves regular points, including on
manifolds with boundary or corners. -/
@[simp]
theorem isRegularPoint_transContinuousLinearEquiv_left_iff (e : E ≃L[𝕜] E') {f : M → N} {x : M} :
    IsRegularPoint (I.transContinuousLinearEquiv e) J f x ↔ IsRegularPoint I J f x := by
  simpa only [e.coe_toTransContinuousLinearEquiv_symm I M, comp_id, id_eq] using
    (e.toTransContinuousLinearEquiv (n := 1) I M).symm.isRegularPoint_comp_iff
      one_ne_zero (J := J) (f := f) (x := x)

/-- A continuous linear change of source model coordinates preserves regular values, including on
manifolds with boundary or corners. -/
@[simp]
theorem isRegularValue_transContinuousLinearEquiv_left_iff (e : E ≃L[𝕜] E') {f : M → N} {y : N} :
    IsRegularValue (I.transContinuousLinearEquiv e) J f y ↔ IsRegularValue I J f y := by
  simpa only [e.coe_toTransContinuousLinearEquiv_symm I M, comp_id] using
    (e.toTransContinuousLinearEquiv (n := 1) I M).symm.isRegularValue_comp_iff
      one_ne_zero (J := J) (f := f) (y := y)

end LocalDiffeomorph

/-- A value is regular for the negative of a vector-valued map exactly when its negative
is regular for the original map. -/
@[simp]
theorem isRegularValue_neg_iff {g : M → E'} {c : E'} :
    IsRegularValue I 𝓘(𝕜, E') (-g) c ↔ IsRegularValue I 𝓘(𝕜, E') g (-c) := by
  simpa [Pi.neg_comp] using
    (ContinuousLinearEquiv.neg 𝕜 : E' ≃L[𝕜] E').comp_isRegularValue_iff (g := g) (z := -c)

end TauCeti
