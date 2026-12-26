/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft

/-!
# Composing immersions with diffeomorphisms, and immersions into finite dimensions

Mathlib defines `Manifold.IsImmersion` by a normal form in charts — `f` looks like `u ↦ (u, 0)`
for suitable charts of the source and the target — and lists `IsImmersion.comp` as a `TODO` in
`Mathlib/Geometry/Manifold/Immersion.lean`, because a general composite has to combine two
complements and needs the differential to split.

This file settles the special case that is elementary: composing with a **diffeomorphism** on
either side. Nothing has to be recombined, because a diffeomorphism carries charts to charts: if
`φ` is a chart of `M` in the maximal atlas and `e : M' ≃ₘ M` is a diffeomorphism, then `φ ∘ e` is
a chart of `M'` in the maximal atlas, and reading `f ∘ e` in it produces literally the same normal
form that `f` had in `φ`. The same argument on the other side pulls an ambient chart back along
`e⁻¹`. So both composites are immersions with the *same* complement.

Since a diffeomorphism is invertible, every composition rule here is in fact an equivalence, and
each is also stated in `_iff` form. The one-directional statements remain the primitive ones: they
need a manifold structure only on the manifold `e` introduces, whereas the `_iff` forms need one on
both sides, in order to apply the rule to `e.symm` as well.

## Main results

* `Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas` (in
  `TauCeti.Geometry.Manifold.PullbackGroupoid`): a diffeomorphism pulls a chart of the maximal
  atlas back to a chart of the maximal atlas. This is the only geometric input.
* `TauCeti.isImmersion_comp_diffeomorph` and Mathlib’s `Manifold.IsImmersion.comp_diffeomorph`,
  together with
  their `Manifold.IsImmersionAt`, `Manifold.IsImmersionAtOfComplement` and
  `Manifold.IsImmersionOfComplement` counterparts and the `_iff` companions of all of them:
  immersions are stable under composition with a diffeomorphism on either side.
* `Diffeomorph.isImmersion`: a diffeomorphism is an immersion.
* `TauCeti.isImmersion_comp_continuousLinearEquiv` and its `Manifold.IsImmersionAt` and
  `Manifold.IsImmersionAtOfComplement` counterparts: precomposing a map on a vector space with a
  continuous linear equivalence `E₀ ≃L E` preserves immersions, although the source model changes
  from `E` to `E₀`.
* `ContinuousLinearMap.HasLeftInverse.isImmersion`: a continuous linear map with a continuous
  linear left inverse is an immersion.
* `TauCeti.isImmersion_prodMkRight_of_extChartAt_eq_zero`: the slice `x ↦ (c, x)` of a product
  `N × M` is an immersion when the preferred chart of `N` at `c` sends `c` to `0`.
* `TauCeti.isImmersion_iff_forall_isImmersionAt`: for a finite-dimensional target model, a map is
  an immersion exactly when it is an immersion at every point.
* `Manifold.IsImmersionAtOfComplement.nonempty_continuousLinearEquiv`,
  `Manifold.IsImmersionAt.nonempty_complement_continuousLinearEquiv`, and
  `Manifold.IsImmersion.nonempty_complement_continuousLinearEquiv`: for a finite-dimensional
  target model, the complement of an immersion is isomorphic to any normed space of the codimension
  (in particular `ℝᵐ⁻ᵏ` for nonempty manifolds modelled on `ℝᵏ` and `ℝᵐ`).
* `Manifold.IsImmersion.of_le`, together with its `Manifold.IsImmersionAt`,
  `Manifold.IsImmersionAtOfComplement`, and `Manifold.IsImmersionOfComplement` counterparts:
  lowering the regularity order preserves immersions.
* `Manifold.IsImmersionAtOfComplement.mem_codChart_source_and_extend_eq`: in the charts of
  immersion data, a point `b` of the source chart is sent by `f` to the point read as
  `h.equiv (b, 0)` in the target chart. `Manifold.IsImmersionAtOfComplement.codChart_extend_apply`
  is the same formula at a point `y` of the source of the source chart, and
  `Manifold.IsImmersionAtOfComplement.fst_equiv_symm_codChart_extend_apply` projects it back to
  the source chart.
* `Manifold.IsImmersionAtOfComplement.exists_mfderiv_apply_eq`: the derivative of an immersion of
  positive order is `v ↦ (v, 0)` followed by a continuous linear equivalence `E × F ≃L[𝕜] E'`.
* `Manifold.IsImmersionAtOfComplement.exists_isTopCompl_range_mfderiv`: the complement of an
  immersion of positive order is isomorphic to a topological complement of the range of the
  derivative.
* `Manifold.IsImmersionAt.exists_chart_eq_linearMap`: a continuous immersion of a manifold
  modelled on `E` into a manifold with boundaryless model reads as an injective continuous linear
  map in a chart of its source and a chart of its target of class `C^n` with inverse of class
  `C^n`, inside any given open neighbourhood.
* `IsDiffImmersionAt.mdifferentiableAt_iff_comp`: a map is differentiable at `x` exactly when it
  is continuous at `x` and its composite with a map whose differential at the image point has a
  continuous left inverse, such as an immersion of positive order, is differentiable at `x`.
* `TauCeti.isManifold_of_forall_isImmersionAt`, `Manifold.IsImmersionOfComplement.isManifold`,
  and `Manifold.IsImmersion.isManifold`: a charted space admitting a `C^n` immersion (or pointwise
  `C^n` immersion) is a `C^n` manifold.
* `ContMDiffWithinAt.iff_comp_isImmersionAt`, `ContMDiffOn.iff_comp_isImmersion`, and their
  `OfComplement` counterparts: within-a-set and on-a-set smoothness can be tested after composing
  with an immersion, given continuity in the same sense.
* `Manifold.IsImmersion.tangentMap_injective_iff`: for a `C^n` immersion (`n ≠ 0`),
  `tangentMap I J f` is injective if and only if `f` is injective.
* `Manifold.IsImmersionAtOfComplement.completeSpace`, `Manifold.IsImmersionAt.completeSpace`,
  `Manifold.IsImmersion.completeSpace`: completeness of the target model space transfers to the
  source model space of an immersion.
* `Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_leftInverse_domChart`: a `C^n` immersion at
  `x` (possibly with boundary) admits a `C^n` left inverse on a subset of the target containing
  `f '' h.domChart.source`, open whenever `(h.domChart.extend I).target` is open.
* `Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_leftInverse`,
  `Manifold.IsImmersionAt.exists_contMDiffOn_leftInverse`: a `C^n` immersion at `x` from a
  boundaryless manifold admits a `C^n` left inverse on an open neighbourhood of `f x`.

`Manifold.IsImmersion` asks for one complement serving every point, so it is not obviously a
local property; Mathlib's docstring of `Manifold.IsImmersion.isImmersionAt` explains that the
converse of that lemma fails for infinite-dimensional targets. When the target model is
finite-dimensional, every complement of the source model has the same finite dimension, so any
two of them are isomorphic and pointwise immersions assemble to an immersion. This makes being
an immersion local, as needed to glue immersions defined on the pieces of an open cover.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 1, for immersions and their
  behaviour under composition.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Manifold
open scoped _root_.Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω} {f : M → N}

/-- Precomposing with a diffeomorphism of the source preserves the immersion normal form at a
point, with the same complement: the domain chart of the immersion is pulled back along the
diffeomorphism, and `f ∘ e` read in the new chart is what `f` was in the old one. -/
theorem isImmersionAtOfComplement_comp_diffeomorph [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) {x : M'} (h : IsImmersionAtOfComplement F I J n f (e x)) :
    IsImmersionAtOfComplement F I J n (f ∘ e) x := by
  -- `Homeomorph.transOpenPartialHomeomorph` is built from `Equiv.transPartialEquiv`, whose
  -- `PartialEquiv` is assembled with `copy`, so the pulled-back chart's source is *literally*
  -- `⇑e ⁻¹' h.domChart.source` and its target is *literally* `h.domChart.target`. The three
  -- identities this produces are what makes `h`'s data fit the new chart; we spell them out
  -- rather than leaving them to definitional unfolding.
  have hsource : (e.toHomeomorph.transOpenPartialHomeomorph h.domChart).source
      = ⇑e ⁻¹' h.domChart.source := rfl
  have htarget : ((e.toHomeomorph.transOpenPartialHomeomorph h.domChart).extend I).target
      = (h.domChart.extend I).target := rfl
  have hsymm : ⇑((e.toHomeomorph.transOpenPartialHomeomorph h.domChart).extend I).symm
      = ⇑e.symm ∘ ⇑(h.domChart.extend I).symm := rfl
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv
    (e.toHomeomorph.transOpenPartialHomeomorph h.domChart) h.codChart ?_ h.mem_codChart_source
    (e.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl h.domChart_mem_maximalAtlas)
    h.codChart_mem_maximalAtlas ?_ fun y hy => ?_
  · rw [hsource]
    exact h.mem_domChart_source
  · rw [hsource]
    exact fun _ hy => h.source_subset_preimage_source hy
  · rw [htarget] at hy
    -- Reading `f ∘ e` through the pulled-back chart reinstates `e.symm`, which cancels the `e`:
    -- what is left is exactly `f` read through `h.domChart`.
    rw [hsymm]
    simpa only [Function.comp_apply, _root_.Diffeomorph.apply_symm_apply] using
      h.writtenInCharts hy

/-- Precomposing with a diffeomorphism of the source preserves being an immersion at a point. -/
theorem isImmersionAt_comp_diffeomorph [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) {x : M'} (h : IsImmersionAt I J n f (e x)) :
    IsImmersionAt I J n (f ∘ e) x :=
  (isImmersionAtOfComplement_comp_diffeomorph e
    h.isImmersionAtOfComplement_complement).isImmersionAt

/-- Precomposing an immersion with a fixed complement by a diffeomorphism of the source gives an
immersion with the same complement. -/
theorem isImmersionOfComplement_comp_diffeomorph [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) (h : IsImmersionOfComplement F I J n f) :
    IsImmersionOfComplement F I J n (f ∘ e) :=
  fun x => isImmersionAtOfComplement_comp_diffeomorph e (h (e x))

/-- Reparametrising an immersion by a diffeomorphism of the source gives an immersion. -/
theorem isImmersion_comp_diffeomorph [IsManifold I n M']
    (e : M' ≃ₘ^n⟮I, I⟯ M) (h : IsImmersion I J n f) : IsImmersion I J n (f ∘ e) :=
  (isImmersionOfComplement_comp_diffeomorph e h.isImmersionOfComplement_complement).isImmersion

section Iff

section Source

variable [IsManifold I n M] [IsManifold I n M']

/-- Precomposition with a diffeomorphism of the source neither creates nor destroys the immersion
normal form at a point. -/
theorem isImmersionAtOfComplement_comp_diffeomorph_iff (e : M' ≃ₘ^n⟮I, I⟯ M) {x : M'} :
    IsImmersionAtOfComplement F I J n (f ∘ e) x ↔ IsImmersionAtOfComplement F I J n f (e x) := by
  refine ⟨fun h => ?_, isImmersionAtOfComplement_comp_diffeomorph e⟩
  have hcomp : (f ∘ ⇑e) ∘ ⇑e.symm = f := funext fun y => by simp
  have h' := isImmersionAtOfComplement_comp_diffeomorph (f := f ∘ ⇑e) e.symm (x := e x)
    (by rw [e.symm_apply_apply]; exact h)
  rwa [hcomp] at h'

/-- Precomposition with a diffeomorphism of the source neither creates nor destroys an immersion
at a point. -/
theorem isImmersionAt_comp_diffeomorph_iff (e : M' ≃ₘ^n⟮I, I⟯ M) {x : M'} :
    IsImmersionAt I J n (f ∘ e) x ↔ IsImmersionAt I J n f (e x) := by
  refine ⟨fun h => ?_, isImmersionAt_comp_diffeomorph e⟩
  have hcomp : (f ∘ ⇑e) ∘ ⇑e.symm = f := funext fun y => by simp
  have h' := isImmersionAt_comp_diffeomorph (f := f ∘ ⇑e) e.symm (x := e x)
    (by rw [e.symm_apply_apply]; exact h)
  rwa [hcomp] at h'

/-- Precomposition with a diffeomorphism of the source neither creates nor destroys an immersion
with a fixed complement. -/
theorem isImmersionOfComplement_comp_diffeomorph_iff (e : M' ≃ₘ^n⟮I, I⟯ M) :
    IsImmersionOfComplement F I J n (f ∘ e) ↔ IsImmersionOfComplement F I J n f := by
  refine ⟨fun h => ?_, isImmersionOfComplement_comp_diffeomorph e⟩
  have hcomp : (f ∘ ⇑e) ∘ ⇑e.symm = f := funext fun y => by simp
  have h' := isImmersionOfComplement_comp_diffeomorph e.symm h
  rwa [hcomp] at h'

/-- Precomposition with a diffeomorphism of the source neither creates nor destroys an
immersion. -/
theorem isImmersion_comp_diffeomorph_iff (e : M' ≃ₘ^n⟮I, I⟯ M) :
    IsImmersion I J n (f ∘ e) ↔ IsImmersion I J n f := by
  refine ⟨fun h => ?_, isImmersion_comp_diffeomorph e⟩
  have hcomp : (f ∘ ⇑e) ∘ ⇑e.symm = f := funext fun y => by simp
  have h' := isImmersion_comp_diffeomorph e.symm h
  rwa [hcomp] at h'

end Source

section Target

variable [IsManifold J n N] [IsManifold J n P]

/-- Postcomposition with a diffeomorphism of the target neither creates nor destroys the immersion
normal form at a point. -/
theorem isImmersionAtOfComplement_diffeomorph_comp_iff (e : N ≃ₘ^n⟮J, J⟯ P) {x : M} :
    IsImmersionAtOfComplement F I J n (e ∘ f) x ↔ IsImmersionAtOfComplement F I J n f x := by
  refine ⟨fun h => ?_, fun h => h.comp_diffeomorph e⟩
  have hcomp : ⇑e.symm ∘ ⇑e ∘ f = f := funext fun y => by simp
  have h' := h.comp_diffeomorph e.symm
  rwa [hcomp] at h'

/-- Postcomposition with a diffeomorphism of the target neither creates nor destroys an immersion
at a point. -/
theorem isImmersionAt_diffeomorph_comp_iff (e : N ≃ₘ^n⟮J, J⟯ P) {x : M} :
    IsImmersionAt I J n (e ∘ f) x ↔ IsImmersionAt I J n f x := by
  refine ⟨fun h => ?_, fun h => h.comp_diffeomorph e⟩
  have hcomp : ⇑e.symm ∘ ⇑e ∘ f = f := funext fun y => by simp
  have h' := h.comp_diffeomorph e.symm
  rwa [hcomp] at h'

/-- Postcomposition with a diffeomorphism of the target neither creates nor destroys an immersion
with a fixed complement. -/
theorem isImmersionOfComplement_diffeomorph_comp_iff (e : N ≃ₘ^n⟮J, J⟯ P) :
    IsImmersionOfComplement F I J n (e ∘ f) ↔ IsImmersionOfComplement F I J n f := by
  refine ⟨fun h => ?_, fun h => h.comp_diffeomorph e⟩
  have hcomp : ⇑e.symm ∘ ⇑e ∘ f = f := funext fun y => by simp
  have h' := h.comp_diffeomorph e.symm
  rwa [hcomp] at h'

/-- Postcomposition with a diffeomorphism of the target neither creates nor destroys an
immersion. -/
theorem isImmersion_diffeomorph_comp_iff (e : N ≃ₘ^n⟮J, J⟯ P) :
    IsImmersion I J n (e ∘ f) ↔ IsImmersion I J n f := by
  refine ⟨fun h => ?_, fun h => h.comp_diffeomorph e⟩
  have hcomp : ⇑e.symm ∘ ⇑e ∘ f = f := funext fun y => by simp
  have h' := h.comp_diffeomorph e.symm
  rwa [hcomp] at h'

end Target

end Iff

/-- Every diffeomorphism is an immersion. -/
theorem _root_.Diffeomorph.isImmersion [IsManifold I n M] [IsManifold I n M']
    (e : M ≃ₘ^n⟮I, I⟯ M') :
    IsImmersion I I n e :=
  ((IsImmersion.id (I := I) (n := n) (M := M)).comp_diffeomorph e).congr rfl

/-! ### Changing the model of a vector space source by a linear equivalence -/

section LinearEquiv

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] {g : E → N}

/-- Precomposing a map on a vector space with a continuous linear equivalence `e : E₀ ≃L E`
preserves the immersion normal form at a point, with the same complement, although the source
model changes from `E` to `E₀`: a domain chart `ψ` of `E` is carried to the chart `e⁻¹ ∘ ψ ∘ e`
of `E₀`, and the linear isomorphism of the normal form absorbs `e`. -/
theorem isImmersionAtOfComplement_comp_continuousLinearEquiv (e : E₀ ≃L[𝕜] E) {x : E₀}
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) J n g (e x)) :
    IsImmersionAtOfComplement F 𝓘(𝕜, E₀) J n (g ∘ e) x := by
  set ψ : OpenPartialHomeomorph E₀ E₀ :=
    (e.toHomeomorph.transOpenPartialHomeomorph h.domChart).transHomeomorph e.symm.toHomeomorph
  have hsource : ψ.source = ⇑e ⁻¹' h.domChart.source := rfl
  have hdom := h.domChart_mem_maximalAtlas
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hdom
  refine IsImmersionAtOfComplement.mk_of_charts
    ((e.prodCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans h.equiv) ψ h.codChart ?_
    h.mem_codChart_source ?_ h.codChart_mem_maximalAtlas ?_ fun u hu ↦ ?_
  · rw [hsource]
    exact h.mem_domChart_source
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    refine ⟨?_, ?_⟩
    · exact e.symm.contDiff.contMDiff.comp_contMDiffOn
        (hdom.1.comp e.contDiff.contMDiff.contMDiffOn fun _ hy ↦ hy)
    · exact e.symm.contDiff.contMDiff.comp_contMDiffOn
        (hdom.2.comp e.contDiff.contMDiff.contMDiffOn fun _ hy ↦ hy)
  · rw [hsource]
    exact fun _ hy ↦ h.source_subset_preimage_source hy
  · -- Read through `ψ`, the map `g ∘ e` is `g` read through `h.domChart` at `e u`.
    simp only [ψ, mfld_simps] at hu ⊢
    have hu' : e u ∈ (h.domChart.extend 𝓘(𝕜, E)).target := by simpa using hu
    simpa using h.writtenInCharts hu'

/-- Precomposing a map on a vector space with a continuous linear equivalence preserves being an
immersion at a point. -/
theorem isImmersionAt_comp_continuousLinearEquiv (e : E₀ ≃L[𝕜] E) {x : E₀}
    (h : IsImmersionAt 𝓘(𝕜, E) J n g (e x)) : IsImmersionAt 𝓘(𝕜, E₀) J n (g ∘ e) x :=
  (isImmersionAtOfComplement_comp_continuousLinearEquiv e
    h.isImmersionAtOfComplement_complement).isImmersionAt

/-- Precomposing an immersion of a vector space with a continuous linear equivalence gives an
immersion, for the new source model. -/
theorem isImmersion_comp_continuousLinearEquiv (e : E₀ ≃L[𝕜] E)
    (h : IsImmersion 𝓘(𝕜, E) J n g) : IsImmersion 𝓘(𝕜, E₀) J n (g ∘ e) :=
  (IsImmersionOfComplement.isImmersion fun x ↦ isImmersionAtOfComplement_comp_continuousLinearEquiv
    e (h.isImmersionOfComplement_complement (e x)))

end LinearEquiv

/-! ### Linear maps with a continuous left inverse -/

/-- A continuous linear map `f : E →L F` with a continuous linear left inverse `g` is a `C^n`
immersion, with complement `ker g`: the continuous linear equivalence `F ≃L E × ker g` sending `y`
to `(g y, y - f (g y))` carries `f` to the inclusion `u ↦ (u, 0)`. For instance, the inclusion
of a closed complemented subspace is an immersion. -/
theorem _root_.ContinuousLinearMap.HasLeftInverse.isImmersion {f : E →L[𝕜] E'}
    (hf : f.HasLeftInverse) : IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, E') n f := by
  let e := ContinuousLinearEquiv.equivOfRightInverse hf.leftInverse f hf.leftInverse_leftInverse
  refine IsImmersionOfComplement.isImmersion (F := LinearMap.ker (hf.leftInverse : E' →ₗ[𝕜] E))
    fun x ↦ IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt f.continuous.continuousAt
      e.symm fun u _ ↦ ?_
  simp [e]

/-! ### Slices of a product -/

/-- **Slices of a product.** If the preferred chart of `N` at `c` sends `c` to `0`, then the slice
`x ↦ (c, x)` of the product `N × M` is a `C^n` immersion with complement `E'`: in product charts
it is the inclusion `u ↦ (0, u)`. -/
theorem isImmersion_prodMkRight_of_extChartAt_eq_zero [IsManifold I n M] [IsManifold J n N]
    {c : N} (hc : extChartAt J c c = 0) :
    IsImmersion I (J.prod I) n (Prod.mk c : M → N × M) :=
  IsImmersionOfComplement.isImmersion (F := E') fun x ↦
    IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      (continuous_const.prodMk continuous_id).continuousAt
      (ContinuousLinearEquiv.prodComm 𝕜 E E') fun u hu ↦ by
        simp only [Function.comp_apply, ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk]
        rw [extChartAt_prod, PartialEquiv.prod_coe]
        simp only [hc, (extChartAt I x).right_inv hu]

/-! ### Immersions into finite-dimensional models -/

section FiniteDimensional

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']

/-- For a finite-dimensional target model, being an immersion is a pointwise condition: the
complements at different points are isomorphic, so they can be replaced by a single one. -/
theorem isImmersion_iff_forall_isImmersionAt :
    IsImmersion I J n f ↔ ∀ x, IsImmersionAt I J n f x := by
  refine ⟨fun h x => h.isImmersionAt x, fun h => ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact IsImmersionOfComplement.isImmersion (F := E') fun x => isEmptyElim x
  refine IsImmersionOfComplement.isImmersion (F := (h x₀).complement) fun x => ?_
  obtain ⟨e⟩ := nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv
    (h x).isImmersionAtOfComplement_complement.equiv
    (h x₀).isImmersionAtOfComplement_complement.equiv
  exact (h x).isImmersionAtOfComplement_complement.trans_F e

/-- For an immersion at `x` with complement `F` into a finite-dimensional model space `E'`, any
finite-dimensional normed space `Q` of dimension `finrank 𝕜 E' - finrank 𝕜 E` is continuously
linearly isomorphic to `F`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.nonempty_continuousLinearEquiv {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [FiniteDimensional 𝕜 Q] {x : M}
    (h : IsImmersionAtOfComplement F I J n f x)
    (hdim : Module.finrank 𝕜 Q = Module.finrank 𝕜 E' - Module.finrank 𝕜 E) :
    Nonempty (F ≃L[𝕜] Q) := by
  have : FiniteDimensional 𝕜 (E × F) := h.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional 𝕜 E :=
    Module.Finite.of_surjective (LinearMap.fst 𝕜 E F) LinearMap.fst_surjective
  have : FiniteDimensional 𝕜 F :=
    Module.Finite.of_surjective (LinearMap.snd 𝕜 E F) LinearMap.snd_surjective
  refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
  have heq := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at heq
  omega

/-- For an immersion `h` at `x` into a finite-dimensional model space `E'`, any finite-dimensional
normed space `Q` of dimension `finrank 𝕜 E' - finrank 𝕜 E` is continuously linearly isomorphic to
`h.complement`. -/
theorem _root_.Manifold.IsImmersionAt.nonempty_complement_continuousLinearEquiv {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [FiniteDimensional 𝕜 Q] {x : M}
    (h : IsImmersionAt I J n f x)
    (hdim : Module.finrank 𝕜 Q = Module.finrank 𝕜 E' - Module.finrank 𝕜 E) :
    Nonempty (h.complement ≃L[𝕜] Q) :=
  h.isImmersionAtOfComplement_complement.nonempty_continuousLinearEquiv hdim

end FiniteDimensional

/-! ### Euclidean complements -/

section Euclidean

variable {k m : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) G}

/-- The complement of a `C^n` immersion of a nonempty manifold modelled on `ℝᵏ`, possibly with
boundary or corners, into a manifold modelled on `ℝᵐ` is a copy of `ℝʲ`, for `j = m - k`: the
immersion's normal form at any point splits `ℝᵐ` as `ℝᵏ` times the complement. -/
theorem _root_.Manifold.IsImmersion.nonempty_complement_continuousLinearEquiv [Nonempty M]
    (h : IsImmersion I J n f) {j : ℕ} (hj : m - k = j) :
    Nonempty (h.complement ≃L[ℝ] EuclideanSpace ℝ (Fin j)) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (h.isImmersionOfComplement_complement x).nonempty_continuousLinearEquiv (by simp [hj])

end Euclidean

/-! ### Monotonicity in the regularity order -/

section OfLe

variable {m : ℕ∞ω}

/-- Lowering the regularity order preserves the immersion normal form at a point, with the same
complement. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.of_le {x : M}
    (h : IsImmersionAtOfComplement F I J m f x) (hnm : n ≤ m) :
    IsImmersionAtOfComplement F I J n f x :=
  IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart h.codChart
    h.mem_domChart_source h.mem_codChart_source
    (IsManifold.maximalAtlas_subset_of_le hnm h.domChart_mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_of_le hnm h.codChart_mem_maximalAtlas)
    h.source_subset_preimage_source h.writtenInCharts

/-- Lowering the regularity order preserves being an immersion at a point. -/
theorem _root_.Manifold.IsImmersionAt.of_le {x : M}
    (h : IsImmersionAt I J m f x) (hnm : n ≤ m) :
    IsImmersionAt I J n f x :=
  (h.isImmersionAtOfComplement_complement.of_le hnm).isImmersionAt

/-- Lowering the regularity order preserves immersions with a fixed complement. -/
theorem _root_.Manifold.IsImmersionOfComplement.of_le
    (h : IsImmersionOfComplement F I J m f) (hnm : n ≤ m) :
    IsImmersionOfComplement F I J n f :=
  fun x ↦ (h x).of_le hnm

/-- Lowering the regularity order preserves immersions. -/
theorem _root_.Manifold.IsImmersion.of_le
    (h : IsImmersion I J m f) (hnm : n ≤ m) :
    IsImmersion I J n f :=
  (h.isImmersionOfComplement_complement.of_le hnm).isImmersion

end OfLe

/-! ### Points of the source read in the immersion charts -/

/-- In the charts `φ = h.domChart.extend I` and `e = h.codChart.extend J` of immersion data `h` of
`f` at `x`, every point `b` of the target of `φ` is sent to the slice: `f (φ⁻¹ b)` lies in the
chart `e`, corresponds to `h.equiv (b, 0)`, and `h.equiv (b, 0)` lies in the target of `e`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.mem_codChart_source_and_extend_eq {x : M}
    (h : IsImmersionAtOfComplement F I J n f x) {b : E} (hb : b ∈ (h.domChart.extend I).target) :
    f ((h.domChart.extend I).symm b) ∈ h.codChart.source ∧
      h.codChart.extend J (f ((h.domChart.extend I).symm b)) = h.equiv (b, 0) ∧
      (h.codChart.extend J).symm (h.equiv (b, 0)) = f ((h.domChart.extend I).symm b) ∧
      h.equiv (b, 0) ∈ (h.codChart.extend J).target := by
  have hsrc : (h.domChart.extend I).symm b ∈ h.domChart.source := by
    simpa using (h.domChart.extend I).map_target hb
  have hy : f ((h.domChart.extend I).symm b) ∈ h.codChart.source :=
    h.source_subset_preimage_source hsrc
  have hw : h.codChart.extend J (f ((h.domChart.extend I).symm b)) = h.equiv (b, 0) :=
    h.writtenInCharts hb
  refine ⟨hy, hw, ?_, h.target_subset_preimage_target hb⟩
  rw [← hw, (h.codChart.extend J).left_inv (by simpa using hy)]

/-- On the source of its domain chart `φ`, an immersion reads as `y ↦ h.equiv (φ y, 0)` through its
codomain chart, where both charts are taken extended. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.codChart_extend_apply {x y : M}
    (h : IsImmersionAtOfComplement F I J n f x) (hy : y ∈ h.domChart.source) :
    h.codChart.extend J (f y) = h.equiv (h.domChart.extend I y, 0) := by
  have hy' : y ∈ (h.domChart.extend I).source := by rwa [OpenPartialHomeomorph.extend_source]
  simpa only [(h.domChart.extend I).left_inv hy'] using
    (h.mem_codChart_source_and_extend_eq ((h.domChart.extend I).map_source hy')).2.1

/-- On the source of its domain chart `φ`, applying `h.equiv.symm` to the target-chart expression
of an immersion and projecting to the first factor recovers `φ`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.fst_equiv_symm_codChart_extend_apply {x y : M}
    (h : IsImmersionAtOfComplement F I J n f x) (hy : y ∈ h.domChart.source) :
    (h.equiv.symm (h.codChart.extend J (f y))).1 = h.domChart.extend I y := by
  rw [h.codChart_extend_apply hy]
  simp

/-! ### The complement and the range of the derivative -/

/-- **The derivative of an immersion is an inclusion.** If `f` is a `C^n` immersion at `x`,
`n ≠ 0`, with complement `F`, then `mfderiv I J f x` is the inclusion `v ↦ (v, 0)` followed by a
continuous linear equivalence `E × F ≃L[𝕜] E'`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.exists_mfderiv_apply_eq {x : M}
    (h : IsImmersionAtOfComplement F I J n f x) (hn : n ≠ 0) :
    ∃ e : (E × F) ≃L[𝕜] E', ∀ v : E, mfderiv I J f x v = e (v, 0) := by
  have hn' : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hφ := IsManifold.maximalAtlas_subset_of_le hn' h.domChart_mem_maximalAtlas
  have hψ := IsManifold.maximalAtlas_subset_of_le hn' h.codChart_mem_maximalAtlas
  obtain ⟨a, ha⟩ : ∃ a : E ≃L[𝕜] E, (a : E →L[𝕜] E) = mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x :=
    isInvertible_mfderiv_extend hφ h.mem_domChart_source
  obtain ⟨b, hb⟩ : ∃ b : E' ≃L[𝕜] E',
      (b : E' →L[𝕜] E') = mfderiv J 𝓘(𝕜, E') (h.codChart.extend J) (f x) :=
    isInvertible_mfderiv_extend hψ h.mem_codChart_source
  -- In the immersion charts, `f` is the linear map `L : u ↦ h.equiv (u, 0)`, so `b ∘ df = L ∘ a`.
  let L : E →L[𝕜] E' := (h.equiv : E × F →L[𝕜] E') ∘L .inl 𝕜 E F
  have hL : HasMFDerivAt I 𝓘(𝕜, E') (L ∘ h.domChart.extend I) x
      (L ∘L mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x) :=
    L.hasFDerivAt.hasMFDerivAt.comp x
      (h.domChart.mdifferentiableAt_extend hφ h.mem_domChart_source).hasMFDerivAt
  have hf : HasMFDerivAt I 𝓘(𝕜, E') (h.codChart.extend J ∘ f) x
      (mfderiv J 𝓘(𝕜, E') (h.codChart.extend J) (f x) ∘L mfderiv I J f x) :=
    (h.codChart.mdifferentiableAt_extend hψ h.mem_codChart_source).hasMFDerivAt.comp x
      (h.contMDiffAt.mdifferentiableAt hn).hasMFDerivAt
  have heq : h.codChart.extend J ∘ f =ᶠ[nhds x] L ∘ h.domChart.extend I := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
    simpa [L] using h.codChart_extend_apply hy
  have hd := hasMFDerivAt_unique hf (hL.congr_of_eventuallyEq heq)
  rw [← ha, ← hb] at hd
  -- The tangent spaces are identified with the model spaces, which they are by definition.
  refine ⟨(a.prodCongr (.refl 𝕜 F)).trans (h.equiv.trans b.symm), fun v ↦ ?_⟩
  exact b.eq_symm_apply.2 (DFunLike.congr_fun hd v)

/-- **The complement of an immersion is a complement of the range of the derivative.** If `f` is a
`C^n` immersion at `x`, `n ≠ 0`, with complement `F`, then the range of `mfderiv I J f x` has a
topological complement that is continuously linearly isomorphic to `F`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.exists_isTopCompl_range_mfderiv {x : M}
    (h : IsImmersionAtOfComplement F I J n f x) (hn : n ≠ 0) :
    ∃ Q : Submodule 𝕜 E', Q.IsTopCompl (mfderiv I J f x).range ∧ Nonempty (F ≃L[𝕜] Q) := by
  obtain ⟨e, he⟩ := h.exists_mfderiv_apply_eq hn
  let D : E →L[𝕜] E' := (e : E × F →L[𝕜] E') ∘L .inl 𝕜 E F
  -- This is the one step that uses that `TangentSpace I x` and `TangentSpace J (f x)` are `E` and
  -- `E'` by definition; from here on, everything takes place on the model spaces.
  have hrange : (mfderiv I J f x).range = D.range :=
    congrArg (fun T : E →L[𝕜] E' ↦ T.range) (ContinuousLinearMap.ext he)
  -- `R` embeds `F` as the complement, and its left inverse `P` has kernel the range of `D`.
  let R : F →L[𝕜] E' := (e : E × F →L[𝕜] E') ∘L .inr 𝕜 E F
  let P : E' →L[𝕜] F := .snd 𝕜 E F ∘L (e.symm : E' →L[𝕜] E × F)
  have hPR : Function.LeftInverse P R := fun y ↦ by simp [P, R]
  have hker : P.ker = D.range := by
    ext v
    simp [P, D, ← e.eq_symm_apply, Prod.ext_iff, eq_comm]
  refine ⟨R.range, hrange ▸ hker ▸ R.isTopCompl_range_ker_of_leftInverse P hPR,
    ⟨.ofContinuousLinearMap R.rangeRestrict (P ∘L R.range.subtypeL) ?_
      (ContinuousLinearMap.ext hPR)⟩⟩
  ext ⟨_, y, rfl⟩
  exact congrArg R (hPR y)

/-! ### Injectivity of `tangentMap` -/

/-- For a `C^n` immersion (`n ≠ 0`), the induced map `tangentMap I J f` on tangent bundles is
injective if and only if the base map `f` is injective. -/
theorem _root_.Manifold.IsImmersion.tangentMap_injective_iff
    (hf : IsImmersion I J n f) (hn : n ≠ 0) :
    Function.Injective (tangentMap I J f) ↔ Function.Injective f := by
  refine ⟨fun hinj x₁ x₂ hfx ↦ ?_, fun hinj ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hp ↦ ?_⟩
  · have h0 : tangentMap I J f ⟨x₁, 0⟩ = tangentMap I J f ⟨x₂, 0⟩ := by
      simp only [tangentMap, map_zero]; congr 1
    exact congrArg Bundle.TotalSpace.proj (hinj h0)
  · obtain rfl : x₁ = x₂ := hinj (congrArg Bundle.TotalSpace.proj hp)
    simp only [tangentMap, Bundle.TotalSpace.mk_inj] at hp ⊢
    exact hf.mfderiv_injective hn x₁ hp

/-! ### Charts in which an immersion is linear -/

section LinearChart

open Set Function

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E M₀] [J.Boundaryless] {g : M₀ → N}

/-- **Charts in which an immersion is linear.** Let `g` be continuous and an immersion at `x`,
with source modelled on `E` itself, and let `U` be an open neighbourhood of `g x`. There are a
chart `c` of `N` into `E'` at `g x`, of class `C^n` with inverse of class `C^n`, whose source lies
in `U`, a chart `φ` of the maximal atlas of the source at `x` mapped by `g` into the source of
`c`, and an injective continuous linear map `L` with `c ∘ g = L ∘ φ` on the source of `φ`. -/
theorem _root_.Manifold.IsImmersionAt.exists_chart_eq_linearMap {x : M₀}
    (h : IsImmersionAt 𝓘(𝕜, E) J n g x) (hg : Continuous g) {U : Set N} (hU : IsOpen U)
    (hxU : g x ∈ U) :
    ∃ (c : OpenPartialHomeomorph N E') (_ : ContMDiffOn J 𝓘(𝕜, E') n c c.source)
      (_ : ContMDiffOn 𝓘(𝕜, E') J n c.symm c.target) (_ : c.source ⊆ U)
      (φ : OpenPartialHomeomorph M₀ E) (L : E →L[𝕜] E'), g x ∈ c.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M₀ ∧ x ∈ φ.source ∧ Injective L ∧
      MapsTo g φ.source c.source ∧ ∀ y ∈ φ.source, c (g y) = L (φ y) := by
  have h₀ := h.isImmersionAtOfComplement_complement
  set ψ := h₀.codChart
  set c := (ψ.restr U).extendTrans J (Homeomorph.refl E')
  have hψ : ψ.restr U ∈ IsManifold.maximalAtlas J n N :=
    restr_mem_maximalAtlas _ h₀.codChart_mem_maximalAtlas hU
  have hcs : c.source = ψ.source ∩ U := by
    rw [OpenPartialHomeomorph.extendTrans_source, OpenPartialHomeomorph.restr_source' _ _ hU]
  set φ := h₀.domChart.restr (g ⁻¹' U)
  have hφs : φ.source = h₀.domChart.source ∩ g ⁻¹' U :=
    OpenPartialHomeomorph.restr_source' _ _ (hU.preimage hg)
  refine ⟨c, (ψ.restr U).contMDiffOn_extendTrans hψ contDiff_id.contDiffOn,
    (ψ.restr U).contMDiffOn_extendTrans_symm hψ contDiff_id.contDiffOn, hcs ▸ inter_subset_right, φ,
    (h₀.equiv : (E × h.complement) →L[𝕜] E') ∘L ContinuousLinearMap.inl 𝕜 E h.complement,
    hcs ▸ ⟨h₀.mem_codChart_source, hxU⟩,
    restr_mem_maximalAtlas _ h₀.domChart_mem_maximalAtlas (hU.preimage hg),
    hφs ▸ ⟨h₀.mem_domChart_source, hxU⟩,
    h₀.equiv.injective.comp fun u v h ↦ (Prod.ext_iff.1 h).1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hφs] at hy
    rw [hcs]
    exact ⟨h₀.source_subset_preimage_source hy.1, hy.2⟩
  · rw [hφs] at hy
    -- In the charts of the immersion, `g` reads `u ↦ A (u, 0)`.
    have h' := h₀.codChart_extend_apply hy.1
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq] at h'
    simp only [c, φ, OpenPartialHomeomorph.extendTrans_apply, Homeomorph.refl_apply, id_eq,
      OpenPartialHomeomorph.restr_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, ← h', ψ]

end LinearChart

/-! ### Lifting differentiability through a split differential -/

section Lift

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G' : Type*}
  [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 E'' G'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace G' N'] {φ : N → N'} {x : M}

/-- **Differentiability lifts through an immersion.** If the differential of `φ` at `f x` has a
continuous left inverse, then `f` is differentiable at `x` exactly when it is continuous at `x`
and `φ ∘ f` is differentiable at `x`. This is the differentiable counterpart of Mathlib's
`ContMDiffAt.iff_comp_isImmersionAt`; only the differential of `φ` at the single point `f x` is
used, so it applies to any immersion of positive order (`Manifold.IsImmersion.isDiffImmersionAt`).
Continuity cannot be dropped: without it `f` could jump between points with the same image. -/
theorem _root_.IsDiffImmersionAt.mdifferentiableAt_iff_comp
    (hφ : IsDiffImmersionAt J J' φ (f x)) :
    MDifferentiableAt I J f x ↔ ContinuousAt f x ∧ MDifferentiableAt I J' (φ ∘ f) x := by
  refine ⟨fun h ↦ ⟨h.continuousAt, hφ.mdifferentiableAt.comp x h⟩, fun ⟨hf, h⟩ ↦ ?_⟩
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.1 hφ
  exact (hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.of_comp_of_leftInverse
    hφ.mdifferentiableAt.hasMFDerivAt hf.continuousWithinAt h.hasMFDerivAt.hasMFDerivWithinAt
    hL)).mdifferentiableAt

end Lift

/-! ### Manifold structure of the source -/

section IsManifold

open OpenPartialHomeomorph

/-- A charted space admitting a map which is a `C^n` immersion at every point is a `C^n`
manifold. -/
theorem isManifold_of_forall_isImmersionAt (h : ∀ x : M, IsImmersionAt I J n f x) :
    IsManifold I n M := by
  have : HasGroupoid M (contDiffGroupoid n I) := ⟨fun {e e'} he he' ↦ by
    refine (contDiffGroupoid n I).locality fun x hx ↦ ?_
    have himm := h (e.symm x)
    set φ := himm.domChart
    let s := e.target ∩ e.symm ⁻¹' φ.source
    have hs : IsOpen s := e.isOpen_inter_preimage_symm φ.open_source
    have xs : x ∈ s := ⟨hx.1, himm.mem_domChart_source⟩
    have hAB := (contDiffGroupoid n I).trans
      (himm.domChart_mem_maximalAtlas e he).2 (himm.domChart_mem_maximalAtlas e' he').1
    have hD : (e.symm ≫ₕ φ) ≫ₕ φ.symm ≫ₕ e' ≈ (e.symm ≫ₕ e').restr s := calc
      (e.symm ≫ₕ φ) ≫ₕ φ.symm ≫ₕ e' = e.symm ≫ₕ (φ ≫ₕ φ.symm) ≫ₕ e' := by simp only [trans_assoc]
      _ ≈ e.symm ≫ₕ ofSet φ.source φ.open_source ≫ₕ e' :=
        EqOnSource.trans' (refl _) (EqOnSource.trans' (self_trans_symm _) (refl _))
      _ ≈ (e.symm ≫ₕ ofSet φ.source φ.open_source) ≫ₕ e' := by rw [trans_assoc]
      _ ≈ e.symm.restr s ≫ₕ e' := by rw [trans_of_set']; apply refl
      _ ≈ (e.symm ≫ₕ e').restr s := by rw [restr_trans]
    exact ⟨s, hs, xs, (contDiffGroupoid n I).mem_of_eqOnSource hAB (Setoid.symm hD)⟩⟩
  exact IsManifold.mk' I n M

/-- The source of a `C^n` immersion with a fixed complement is a `C^n` manifold. -/
theorem _root_.Manifold.IsImmersionOfComplement.isManifold
    (h : IsImmersionOfComplement F I J n f) : IsManifold I n M :=
  isManifold_of_forall_isImmersionAt fun x ↦ (h x).isImmersionAt

/-- The source of a `C^n` immersion is a `C^n` manifold. -/
theorem _root_.Manifold.IsImmersion.isManifold (h : IsImmersion I J n f) : IsManifold I n M :=
  isManifold_of_forall_isImmersionAt h.isImmersionAt

end IsManifold

section CompIsImmersion

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 E'' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']

/-- A function `f : M → N` is `C^n` within `s` at `x` if and only if it is continuous within `s` at
`x` and its composite `φ ∘ f` with a `C^n` immersion `φ : N → N'` at `f x` (with complement `F`) is
`C^n` within `s` at `x`. -/
theorem _root_.ContMDiffWithinAt.iff_comp_isImmersionAtOfComplement {φ : N → N'} {s : Set M} {x : M}
    (hφ : IsImmersionAtOfComplement F J J' n φ (f x)) :
    ContMDiffWithinAt I J n f s x ↔
      ContinuousWithinAt f s x ∧ ContMDiffWithinAt I J' n (φ ∘ f) s x := by
  refine ⟨fun hf ↦ ⟨hf.continuousWithinAt, hφ.contMDiffAt.comp_contMDiffWithinAt x hf⟩,
    fun ⟨hf, h'⟩ ↦ ?_⟩
  set u := s ∩ f ⁻¹' hφ.domChart.source
  have hu : f ⁻¹' hφ.domChart.source ∈ nhdsWithin x s :=
    hf (hφ.domChart.open_source.mem_nhds hφ.mem_domChart_source)
  rw [← contMDiffWithinAt_inter' hu,
    contMDiffWithinAt_iff_of_mem_maximalAtlas' hφ.domChart_mem_maximalAtlas hφ.mem_domChart_source]
  refine ⟨hf.mono Set.inter_subset_left, ?_⟩
  have h'u : ContMDiffWithinAt I J' n (φ ∘ f) u x := (contMDiffWithinAt_inter' hu).2 h'
  rw [contMDiffWithinAt_iff_of_mem_maximalAtlas' (f := φ ∘ f)
    hφ.codChart_mem_maximalAtlas hφ.mem_codChart_source] at h'u
  let proj : E'' →L[𝕜] E' :=
    (ContinuousLinearMap.fst 𝕜 E' F).comp hφ.equiv.symm.toContinuousLinearMap
  have hproj := proj.contDiff.contDiffWithinAt.comp (extChartAt I x x) h'u.2 (Set.mapsTo_univ _ _)
  refine hproj.congr
    (fun y hy ↦ by simpa [proj] using (hφ.fst_equiv_symm_codChart_extend_apply hy.1.2).symm) ?_
  simpa [proj, (extChartAt I x).left_inv (mem_extChartAt_source x)] using
    (hφ.fst_equiv_symm_codChart_extend_apply hφ.mem_domChart_source).symm

/-- A function `f : M → N` is `C^n` within `s` at `x` if and only if it is continuous within `s` at
`x` and its composite `φ ∘ f` with a `C^n` immersion `φ : N → N'` at `f x` is `C^n` within `s` at
`x`. -/
theorem _root_.ContMDiffWithinAt.iff_comp_isImmersionAt {φ : N → N'} {s : Set M} {x : M}
    (hφ : IsImmersionAt J J' n φ (f x)) :
    ContMDiffWithinAt I J n f s x ↔
      ContinuousWithinAt f s x ∧ ContMDiffWithinAt I J' n (φ ∘ f) s x :=
  ContMDiffWithinAt.iff_comp_isImmersionAtOfComplement hφ.isImmersionAtOfComplement_complement

/-- A function `f : M → N` is `C^n` on `s` if and only if it is continuous on `s` and its composite
`φ ∘ f` with a `C^n` immersion `φ : N → N'` (with complement `F`) is `C^n` on `s`. -/
theorem _root_.ContMDiffOn.iff_comp_isImmersionOfComplement {φ : N → N'} {s : Set M}
    (hφ : IsImmersionOfComplement F J J' n φ) :
    ContMDiffOn I J n f s ↔ ContinuousOn f s ∧ ContMDiffOn I J' n (φ ∘ f) s :=
  ⟨fun hf ↦ ⟨hf.continuousOn, hφ.contMDiff.comp_contMDiffOn hf⟩,
    fun ⟨hf, h'⟩ x hx ↦
      (ContMDiffWithinAt.iff_comp_isImmersionAtOfComplement (hφ (f x))).2 ⟨hf x hx, h' x hx⟩⟩

/-- A function `f : M → N` is `C^n` on `s` if and only if it is continuous on `s` and its composite
`φ ∘ f` with a `C^n` immersion `φ : N → N'` is `C^n` on `s`. -/
theorem _root_.ContMDiffOn.iff_comp_isImmersion {φ : N → N'} {s : Set M}
    (hφ : IsImmersion J J' n φ) :
    ContMDiffOn I J n f s ↔ ContinuousOn f s ∧ ContMDiffOn I J' n (φ ∘ f) s :=
  ⟨fun hf ↦ ⟨hf.continuousOn, hφ.contMDiff.comp_contMDiffOn hf⟩,
    fun ⟨hf, h'⟩ x hx ↦
      (ContMDiffWithinAt.iff_comp_isImmersionAt (hφ.isImmersionAt (f x))).2 ⟨hf x hx, h' x hx⟩⟩

end CompIsImmersion

section LocalLeftInverse

/-- If the target model space of an immersion at `x` is complete, then so is the source model
space, as a topological direct summand. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.completeSpace [CompleteSpace E'] {x : M}
    (h : IsImmersionAtOfComplement F I J n f x) : CompleteSpace E := by
  have : CompleteSpace (E × F) :=
    (completeSpace_congr (e := h.equiv.toEquiv) h.equiv.isUniformEmbedding).2 inferInstance
  exact .fst_of_prod (X := F)

/-- If the target model space of an immersion at `x` is complete, then so is the source model
space. -/
theorem _root_.Manifold.IsImmersionAt.completeSpace [CompleteSpace E'] {x : M}
    (h : IsImmersionAt I J n f x) : CompleteSpace E :=
  h.isImmersionAtOfComplement_complement.completeSpace

/-- If the target model space of an immersion is complete and the source is nonempty, then the
source model space is complete. -/
theorem _root_.Manifold.IsImmersion.completeSpace [CompleteSpace E']
    (h : IsImmersion I J n f) (x : M) : CompleteSpace E :=
  (h.isImmersionAt x).completeSpace

/-- **Local left inverse of an immersion on its domain chart.** A `C^n` immersion `f : M → N` at
`x` (with source possibly having boundary) admits a `C^n` left inverse `r : N → M` defined on a
set `W ⊆ N` into which `f` maps `h.domChart.source`, satisfying `r (f z) = z` for all
`z ∈ h.domChart.source`. Moreover, `W` is open whenever `(h.domChart.extend I).target` is open
(in particular when `I` is boundaryless). -/
theorem _root_.Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_leftInverse_domChart
    {x : M} (h : IsImmersionAtOfComplement F I J n f x) :
    ∃ (W : Set N) (r : N → M), (IsOpen (h.domChart.extend I).target → IsOpen W) ∧
      Set.MapsTo f h.domChart.source W ∧ ContMDiffOn J I n r W ∧
      Set.EqOn (r ∘ f) id h.domChart.source := by
  let proj : E' →L[𝕜] E :=
    (ContinuousLinearMap.fst 𝕜 E F).comp h.equiv.symm.toContinuousLinearMap
  let W : Set N :=
    h.codChart.source ∩ (h.codChart.extend J) ⁻¹' (proj ⁻¹' (h.domChart.extend I).target)
  let r : N → M := (h.domChart.extend I).symm ∘ proj ∘ h.codChart.extend J
  have hkey {z : M} (hz : z ∈ h.domChart.source) :
      proj (h.codChart.extend J (f z)) = h.domChart.extend I z := by
    simpa [proj] using h.fst_equiv_symm_codChart_extend_apply hz
  have hsrc {z : M} (hz : z ∈ h.domChart.source) : z ∈ (h.domChart.extend I).source := by
    rwa [OpenPartialHomeomorph.extend_source]
  refine ⟨W, r, fun hT ↦
    (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas).continuousOn.isOpen_inter_preimage
      h.codChart.open_source (hT.preimage proj.continuous),
    fun z hz ↦ ⟨h.source_subset_preimage_source hz, by
      rw [Set.mem_preimage, Set.mem_preimage, hkey hz]
      exact (h.domChart.extend I).map_source (hsrc hz)⟩,
    (h.domChart.extend_target' (I := I) ▸
      contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).comp
      (proj.contDiff.contMDiff.comp_contMDiffOn
        ((h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas).mono Set.inter_subset_left))
      fun _ hw ↦ hw.2,
    fun z hz ↦ by
      dsimp only [r, Function.comp_apply, id_eq]
      rw [hkey hz]
      exact (h.domChart.extend I).left_inv (hsrc hz)⟩

/-- **Local left inverse of an immersion.** A `C^n` immersion `f : M → N` at `x` from a
boundaryless manifold admits a `C^n` left inverse `r : N → M` defined on an open neighbourhood
`W` of `f x` and satisfying `r (f z) = z` for all `z` in an open neighbourhood `U` of `x` with
`f '' U ⊆ W`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_leftInverse
    [I.Boundaryless] {x : M} (h : IsImmersionAtOfComplement F I J n f x) :
    ∃ (U : Set M) (W : Set N) (r : N → M), IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ Set.MapsTo f U W ∧
      ContMDiffOn J I n r W ∧ Set.EqOn (r ∘ f) id U := by
  obtain ⟨W, r, hWo, hUW, hr, hrι⟩ := h.exists_contMDiffOn_leftInverse_domChart
  exact ⟨h.domChart.source, W, r, h.domChart.open_source, h.mem_domChart_source,
    hWo h.domChart.isOpen_extend_target, hUW, hr, hrι⟩

/-- **Local left inverse of an immersion.** A `C^n` immersion `f : M → N` at `x` from a
boundaryless manifold admits a `C^n` left inverse `r : N → M` defined on an open neighbourhood
`W` of `f x` and satisfying `r (f z) = z` for all `z` in an open neighbourhood `U` of `x` with
`f '' U ⊆ W`. -/
theorem _root_.Manifold.IsImmersionAt.exists_contMDiffOn_leftInverse
    [I.Boundaryless] {x : M} (h : IsImmersionAt I J n f x) :
    ∃ (U : Set M) (W : Set N) (r : N → M), IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ Set.MapsTo f U W ∧
      ContMDiffOn J I n r W ∧ Set.EqOn (r ∘ f) id U :=
  h.isImmersionAtOfComplement_complement.exists_contMDiffOn_leftInverse

end LocalLeftInverse

end TauCeti
