/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A map read in a chart of the maximal atlas

Let `ψ` be a chart of the maximal `C^n` atlas of a manifold `M'` modelled on `E'`, and `P` a
continuous linear map out of `E'`, for instance the projection onto a complement of the model
subspace of a slice chart, so that `P ∘ ψ` are normal coordinates of a submanifold. Composed with
a `C^n` map `F : N → M'`, the map `P ∘ ψ ∘ F` is `C^n` on the preimage of the source of `ψ`, with
derivative `P ∘ dψ ∘ dF`.

Conversely, let a map `f` between manifolds send the source of a chart `φ` into the source of a
chart `ψ`. If the charts belong to the maximal `C^n` atlases and `f` reads in them as a `C^n` map,
then `f` is `C^n` on the source of `φ`. If the charts belong to the maximal `C^1` atlases and `f`
reads in them as a continuous linear map `T`, then `dψ ∘ df = T ∘ dφ` on the source of `φ`, where
`dφ` and `dψ` are invertible.

For differentiable charts `a` of `N` and `e` of `M` with values in normed spaces and a map
`f : N → M` with a differential within a set `A`, the composite `e ∘ f ∘ a.symm` has the derivative
`de ∘ df ∘ d(a.symm)` within the points over `A` where it is defined, and this derivative is
injective when `df` is.

## Main results

* `TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`: `P ∘ ψ ∘ F` is `C^n` on `F⁻¹ (source ψ)`,
  with derivative `P ∘ dψ ∘ dF`.
* `TauCeti.contMDiffOn_of_eqOn_extend`: a map that reads as a `C^n` map in extended charts of the
  maximal `C^n` atlases is `C^n` on the source of the chart.
* `TauCeti.mfderiv_extend_comp_mfderiv_of_eqOn_extend`: if `f` reads as a continuous linear map `T`
  in extended charts `φ` and `ψ` of the maximal `C^1` atlases, then `dψ ∘ df = T ∘ dφ`.
* `TauCeti.exists_equiv_comp_mfderiv_eq_of_eqOn_extend`: the derivative of a map that reads as a
  continuous linear map `T` in extended charts of the maximal `C^1` atlases is `T`, up to continuous
  linear equivalences.
* `TauCeti.hasFDerivWithinAt_comp_charts`, `TauCeti.injective_mfderiv_comp_charts`: the derivative
  of `e ∘ f ∘ a.symm` within the points over `A`, and its injectivity.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
  {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C] {n : ℕ∞ω}

/-- **Normal coordinates along a map.** For a chart `ψ` of the maximal `C^n` atlas of `M'`, a
continuous linear map `P` and a `C^n` map `F : N → M'` with `n ≥ 1`, the map `P ∘ ψ ∘ F` is `C^n`
on the preimage of the source of `ψ`, with derivative `P ∘ dψ ∘ dF` at any point `z` of it. -/
theorem contMDiffOn_and_hasMFDerivAt_chart_comp {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN] {I : ModelWithCorners 𝕜 EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] (hn : 1 ≤ n) {F : N → M'}
    (hF : ContMDiff I 𝓘(𝕜, E') n F) {ψ : OpenPartialHomeomorph M' E'}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M') {z : N} (hzψ : F z ∈ ψ.source)
    (P : E' →L[𝕜] C) :
    ContMDiffOn I 𝓘(𝕜, C) n (fun w ↦ P (ψ (F w))) (F ⁻¹' ψ.source) ∧
      HasMFDerivAt I 𝓘(𝕜, C) (fun w ↦ P (ψ (F w))) z
        (P.comp ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ (F z)).comp (mfderiv I 𝓘(𝕜, E') F z))) :=
  ⟨P.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ).comp hF.contMDiffOn
      fun _ hw ↦ hw),
    P.hasMFDerivAt.comp z ((mdifferentiableAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le hn hψ) hzψ).hasMFDerivAt.comp z
      (hF.mdifferentiableAt (by positivity)).hasMFDerivAt)⟩

section Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N} {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G}

/-- If `f` maps `φ.source` into `ψ.source` and reads as a `C^n` map in the extended charts `φ` and
`ψ` of the maximal `C^n` atlases, then `f` is `C^n` on `φ.source`. -/
theorem contMDiffOn_of_eqOn_extend {g : E → F} (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    (hψ : ψ ∈ IsManifold.maximalAtlas J n N) (hmaps : MapsTo f φ.source ψ.source)
    (hg : ContDiffOn 𝕜 n g (φ.extend I).target)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) g (φ.extend I).target) :
    ContMDiffOn I J n f φ.source := by
  rw [← φ.contMDiffOn_writtenInExtend_iff hφ hψ le_rfl hmaps, ← φ.extend_target_eq_image_source]
  exact hg.contMDiffOn.congr h

/-- **The derivative of a map that is linear in charts.** If `f` maps `φ.source` into `ψ.source` and
reads as the continuous linear map `T` in the extended charts `φ` and `ψ` of the maximal `C^1`
atlases, then `dψ ∘ df = T ∘ dφ` at every point of `φ.source`. -/
theorem mfderiv_extend_comp_mfderiv_of_eqOn_extend {T : E →L[𝕜] F}
    (hφ : φ ∈ IsManifold.maximalAtlas I 1 M) (hψ : ψ ∈ IsManifold.maximalAtlas J 1 N)
    (hmaps : MapsTo f φ.source ψ.source)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) {y : M}
    (hy : y ∈ φ.source) :
    mfderiv J 𝓘(𝕜, F) (ψ.extend J) (f y) ∘L mfderiv I J f y =
      T ∘L mfderiv I 𝓘(𝕜, E) (φ.extend I) y := by
  have hf : MDifferentiableAt I J f y :=
    ((contMDiffOn_of_eqOn_extend hφ hψ hmaps T.contDiff.contDiffOn h).contMDiffAt
      (φ.open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have heq : ψ.extend J ∘ f =ᶠ[𝓝 y] T ∘ φ.extend I := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    have hz' : z ∈ (φ.extend I).source := by rwa [φ.extend_source]
    simpa only [Function.comp_apply, (φ.extend I).left_inv hz'] using
      h ((φ.extend I).map_source hz')
  exact hasMFDerivAt_unique ((ψ.mdifferentiableAt_extend hψ (hmaps hy)).hasMFDerivAt.comp y
    hf.hasMFDerivAt) ((T.hasMFDerivAt.comp y
      (φ.mdifferentiableAt_extend hφ hy).hasMFDerivAt).congr_of_eventuallyEq_abuse heq)

/-- If `f` maps `φ.source` into `ψ.source` and reads as the continuous linear map `T` in the
extended charts `φ` and `ψ` of the maximal `C^1` atlases, then its derivative at every point of
`φ.source` is `T` up to continuous linear equivalences. The version with the derivatives of the
charts is `TauCeti.mfderiv_extend_comp_mfderiv_of_eqOn_extend`. -/
theorem exists_equiv_comp_mfderiv_eq_of_eqOn_extend {T : E →L[𝕜] F}
    (hφ : φ ∈ IsManifold.maximalAtlas I 1 M) (hψ : ψ ∈ IsManifold.maximalAtlas J 1 N)
    (hmaps : MapsTo f φ.source ψ.source)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) {y : M}
    (hy : y ∈ φ.source) :
    ∃ (c : TangentSpace J (f y) ≃L[𝕜] F) (d : TangentSpace I y ≃L[𝕜] E),
      c.toContinuousLinearMap ∘L mfderiv I J f y = T ∘L d.toContinuousLinearMap := by
  obtain ⟨c, hc⟩ := isInvertible_mfderiv_extend hψ (hmaps hy)
  obtain ⟨d, hd⟩ := isInvertible_mfderiv_extend hφ hy
  have hcomp := mfderiv_extend_comp_mfderiv_of_eqOn_extend hφ hψ hmaps h hy
  rw [← hc, ← hd] at hcomp
  exact ⟨c, d, hcomp⟩

end Extend

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f : N → M} {A : Set N}
  {a : OpenPartialHomeomorph N W} {e : OpenPartialHomeomorph M V} {u : W}
  {f' : TangentSpace J (a.symm u) →L[𝕜] TangentSpace I (f (a.symm u))}

/-- **A differentiable map in charts.** Let `f : N → M` have the differential `f'` within `A` at the
point `a.symm u`, where `a` is a chart of `N` and `e` a chart of `M` around the image of this point,
both with values in normed spaces. Then the derivative of `e ∘ f ∘ a.symm` at `u`, within the points
over `A` where the composite is defined, is the composite of the differentials. -/
theorem hasFDerivWithinAt_comp_charts
    (ha : a.MDifferentiable J 𝓘(𝕜, W)) (he : e.MDifferentiable I 𝓘(𝕜, V))
    (hu : u ∈ a.symm ⁻¹' (f ⁻¹' e.source ∩ A) ∩ a.target)
    (hf : HasMFDerivWithinAt J I f A (a.symm u) f') :
    HasFDerivWithinAt (e ∘ f ∘ a.symm)
      ((mfderiv I 𝓘(𝕜, V) e (f (a.symm u))).comp (f'.comp (mfderiv 𝓘(𝕜, W) J a.symm u)))
      (a.symm ⁻¹' (f ⁻¹' e.source ∩ A) ∩ a.target) u :=
  ((he.mdifferentiableAt hu.1.1).hasMFDerivAt.comp_hasMFDerivWithinAt u (hf.comp u
    (ha.mdifferentiableAt_symm hu.2).hasMFDerivAt.hasMFDerivWithinAt
      (inter_subset_left.trans (preimage_mono inter_subset_right)))).hasFDerivWithinAt

/-- If the differential `f'` of `f` at `a.symm u` is injective, then so is the derivative of
`e ∘ f ∘ a.symm` at `u` given by `TauCeti.hasFDerivWithinAt_comp_charts`. -/
theorem injective_mfderiv_comp_charts
    (ha : a.MDifferentiable J 𝓘(𝕜, W)) (he : e.MDifferentiable I 𝓘(𝕜, V))
    (hu : u ∈ a.symm ⁻¹' (f ⁻¹' e.source ∩ A) ∩ a.target) (hf' : Injective f') :
    Injective
      ((mfderiv I 𝓘(𝕜, V) e (f (a.symm u))).comp (f'.comp (mfderiv 𝓘(𝕜, W) J a.symm u))) :=
  (he.mfderiv_injective hu.1.1).comp (hf'.comp (ha.symm.mfderiv_injective hu.2))

end Charts

end TauCeti
