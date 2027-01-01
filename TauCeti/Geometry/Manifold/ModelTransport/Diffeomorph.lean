/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Changing the model space along a diffeomorphism

Let `e : OpenPartialHomeomorph H H'` be defined on all of `H`, `C^n` from `I` to `I'`, with inverse
`C^n` on its target; for instance, a `C^n` diffeomorphism between two model spaces, or a `C^n` open
embedding of `H` into `H'` whose inverse is `C^n` on its range. Conjugating a `C^n` chart change of
`H` by `e` gives a `C^n` chart change of `H'`
(`OpenPartialHomeomorph.symm_trans_trans_mem_contDiffGroupoid`). Consequently, a `C^n` manifold
modelled on `I` is a `C^n` manifold modelled on `I'` for the charts `e.chartedSpaceComp he M`
(`OpenPartialHomeomorph.isManifold_chartedSpaceComp`). For any charted space `M` on `H`, the
identity of `M` is a `C^n` diffeomorphism between the two atlases
(`OpenPartialHomeomorph.chartedSpaceCompDiffeomorph`), so `C^n` smoothness of maps into `M` is
unchanged (`OpenPartialHomeomorph.contMDiffAt_chartedSpaceComp_iff`,
`OpenPartialHomeomorph.contMDiff_chartedSpaceComp_iff`).

For a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`, these are
`Diffeomorph.symm_trans_trans_mem_contDiffGroupoid`, `Diffeomorph.isManifold_chartedSpaceComp`,
`Diffeomorph.chartedSpaceCompDiffeomorph`, `Diffeomorph.contMDiffAt_chartedSpaceComp_iff` and
`Diffeomorph.contMDiff_chartedSpaceComp_iff`, for the charts `Φ.toHomeomorph.chartedSpaceComp M`.
Smoothness of maps out of `M` is unchanged as well
(`Diffeomorph.contMDiffWithinAt_chartedSpaceComp_left_iff`,
`Diffeomorph.contMDiffAt_chartedSpaceComp_left_iff`,
`Diffeomorph.contMDiffOn_chartedSpaceComp_left_iff`,
`Diffeomorph.contMDiff_chartedSpaceComp_left_iff`). For instance, a model with corners described as
a subset of `ℂ` can be compared with Mathlib's native half-spaces in this way.

If the models are normed spaces and `Φ` is a continuous linear equivalence `A`, the identity of `M`
has the derivative `A` from the original atlas to the new one
(`ContinuousLinearEquiv.hasMFDerivAt_id_chartedSpaceComp`), and `A.symm` in the other direction
(`ContinuousLinearEquiv.hasMFDerivAt_id_chartedSpaceComp_symm`).

A diffeomorphism out of a product manifold `H × G` is also one out of the model `ModelProd H G`
charted over itself, the chart structure of charts of manifolds modelled on `I.prod J`
(`Diffeomorph.toModelProd`). The two charted spaces are equal (`chartedSpaceSelf_prod`) but not
definitionally so.
-/

public section

open Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph H H')

/-- Conjugating a member of the `C^n` groupoid of `I` by an open partial homeomorphism of models
`e`, `C^n` on all of `H` with inverse `C^n` on its target, gives a member of the `C^n` groupoid
of `I'`. -/
theorem symm_trans_trans_mem_contDiffGroupoid (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target) {f : OpenPartialHomeomorph H H}
    (hf : f ∈ contDiffGroupoid n I) :
    e.symm ≫ₕ (f ≫ₕ e) ∈ contDiffGroupoid n I' := by
  -- Each groupoid member `g` read through `e` is `C^n` where `e.symm` lands in its source.
  have key : ∀ g ∈ contDiffGroupoid n I,
      ContMDiffOn I' I' n (e ∘ g ∘ e.symm) (e.target ∩ e.symm ⁻¹' g.source) := fun g hg ↦
    hd.comp_contMDiffOn
      ((contMDiffOn_of_mem_contDiffGroupoid hg).comp (hd'.mono inter_subset_left) fun _ hv ↦ hv.2)
  have hrefl : OpenPartialHomeomorph.refl H' ∈ IsManifold.maximalAtlas I' n H' :=
    StructureGroupoid.subset_maximalAtlas _ (chartedSpaceSelf_atlas.mpr rfl)
  have h := symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hrefl hrefl
    (f := e.symm ≫ₕ (f ≫ₕ e)) ?_ ?_
  · simpa only [refl_symm, refl_trans, trans_refl] using h
  · refine (key f hf).congr_mono (fun v _ ↦ ?_) fun v hv ↦ ?_
    · simp [coe_trans]
    · simp only [trans_source, symm_source, mem_inter_iff, mem_preimage] at hv
      exact ⟨hv.1, hv.2.1⟩
  · refine (key f.symm ((contDiffGroupoid n I).symm hf)).congr_mono (fun v _ ↦ ?_)
      fun v hv ↦ ?_
    · simp [coe_trans_symm]
    · simp only [trans_target, mem_inter_iff, mem_preimage] at hv
      exact hv.1

/-- A `C^n` manifold modelled on `I` is a `C^n` manifold modelled on `I'` for the charts
`e.chartedSpaceComp he M` obtained by following its charts with an open partial homeomorphism of
models `e`, defined and `C^n` on all of `H` with inverse `C^n` on its target. -/
theorem isManifold_chartedSpaceComp (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I n M] :
    letI := e.chartedSpaceComp he M
    IsManifold I' n M := by
  let := e.chartedSpaceComp he M
  refine { compatible := ?_ }
  rw [e.atlas_chartedSpaceComp he M]
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  rw [trans_symm_eq_symm_trans_symm, trans_assoc, ← trans_assoc c.symm]
  exact e.symm_trans_trans_mem_contDiffGroupoid hd hd' (HasGroupoid.compatible hc hc')

/-- The identity of a charted space `M` on `H` is a `C^n` diffeomorphism from the charts
`e.chartedSpaceComp he M`, modelled on `I'`, to the charts of `M`, modelled on `I`, when `e` is
defined and `C^n` on all of `H` with inverse `C^n` on its target. -/
def chartedSpaceCompDiffeomorph (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    letI := e.chartedSpaceComp he M
    M ≃ₘ^n⟮I', I⟯ M :=
  letI := e.chartedSpaceComp he M
  { toEquiv := Equiv.refl M
    contMDiff_toFun := fun x ↦ by
      -- In the charts at `x`, the identity reads as `e⁻¹` on the target of the new chart.
      have hc := e.chartAt_chartedSpaceComp he x
      have hxs : chartAt H x x ∈ e.source := he ▸ mem_univ _
      refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
      have h := (contMDiffAt_iff.1 (hd'.contMDiffAt
        (e.open_target.mem_nhds (e.map_source hxs)))).2
      simp only [mfld_simps] at h
      have hx : extChartAt I' x x = I' (e (chartAt H x x)) := by simp [hc]
      have ht := extChartAt_target_mem_nhdsWithin (I := I') x
      rw [hx] at ht ⊢
      refine h.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [ht] with y hy
        simp only [hc, mfld_simps] at hy
        simp [hc, (chartAt H x).right_inv hy.2.2]
      · simp [hc, e.left_inv hxs]
    contMDiff_invFun := fun x ↦ by
      -- In the charts at `x`, the identity reads as `e` on the target of the old chart.
      have hc := e.chartAt_chartedSpaceComp he x
      refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
      have h := (contMDiffAt_iff.1 (hd (chartAt H x x))).2
      simp only [mfld_simps] at h
      refine h.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
        simp only [mfld_simps] at hy
        simp [hc, (chartAt H x).right_inv hy.2]
      · simp [hc] }

/-- The diffeomorphism `e.chartedSpaceCompDiffeomorph he hd hd' M` is the identity of `M`. -/
@[simp]
theorem coe_chartedSpaceCompDiffeomorph (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    letI := e.chartedSpaceComp he M
    ⇑(e.chartedSpaceCompDiffeomorph he hd hd' M) = id :=
  (rfl)

/-- The inverse of `e.chartedSpaceCompDiffeomorph he hd hd' M` is the identity of `M`. -/
@[simp]
theorem coe_chartedSpaceCompDiffeomorph_symm (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    letI := e.chartedSpaceComp he M
    ⇑(e.chartedSpaceCompDiffeomorph he hd hd' M).symm = id :=
  (rfl)

/-- Changing the model space of `M` along an open partial homeomorphism of models `e`, defined and
`C^n` on all of `H` with inverse `C^n` on its target, leaves `C^n` smoothness at `x` of any map
`f : X → M` unchanged. -/
theorem contMDiffAt_chartedSpaceComp_iff (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : X → M} {x : X} :
    (letI := e.chartedSpaceComp he M
     ContMDiffAt I'' I' n f x) ↔ ContMDiffAt I'' I n f x :=
  letI := e.chartedSpaceComp he M
  ((e.chartedSpaceCompDiffeomorph he hd hd' M).contMDiffAt_diffeomorph_comp_iff le_rfl).symm

/-- Changing the model space of `M` along an open partial homeomorphism of models `e`, defined and
`C^n` on all of `H` with inverse `C^n` on its target, leaves `C^n` smoothness of any map
`f : X → M` unchanged. -/
theorem contMDiff_chartedSpaceComp_iff (he : e.source = univ) (hd : ContMDiff I I' n e)
    (hd' : ContMDiffOn I' I n e.symm e.target)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : X → M} :
    (letI := e.chartedSpaceComp he M
     ContMDiff I'' I' n f) ↔ ContMDiff I'' I n f :=
  forall_congr' fun _ ↦ e.contMDiffAt_chartedSpaceComp_iff he hd hd'

end OpenPartialHomeomorph

namespace Diffeomorph

/-- Conjugating a member of the `C^n` groupoid of `I` by a `C^n` diffeomorphism of models gives a
member of the `C^n` groupoid of `I'`. -/
theorem symm_trans_trans_mem_contDiffGroupoid (Φ : H ≃ₘ^n⟮I, I'⟯ H')
    {e : OpenPartialHomeomorph H H} (he : e ∈ contDiffGroupoid n I) :
    Φ.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
        (e ≫ₕ Φ.toHomeomorph.toOpenPartialHomeomorph) ∈ contDiffGroupoid n I' :=
  Φ.toHomeomorph.toOpenPartialHomeomorph.symm_trans_trans_mem_contDiffGroupoid Φ.contMDiff
    Φ.symm.contMDiff.contMDiffOn he

/-- A `C^n` manifold modelled on `I` is a `C^n` manifold modelled on `I'` for the charts
`Φ.toHomeomorph.chartedSpaceComp M` obtained by following its charts with a `C^n`
diffeomorphism of models `Φ`. -/
theorem isManifold_chartedSpaceComp (Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I n M] :
    letI := Φ.toHomeomorph.chartedSpaceComp M
    IsManifold I' n M := by
  rw [Homeomorph.chartedSpaceComp_def]
  exact Φ.toHomeomorph.toOpenPartialHomeomorph.isManifold_chartedSpaceComp _ Φ.contMDiff
    Φ.symm.contMDiff.contMDiffOn M

/-- The identity of a charted space `M` on `H` is a `C^n` diffeomorphism from the charts
`Φ.toHomeomorph.chartedSpaceComp M`, modelled on `I'`, to the charts of `M`, modelled on `I`. -/
def chartedSpaceCompDiffeomorph (Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    letI := Φ.toHomeomorph.chartedSpaceComp M
    M ≃ₘ^n⟮I', I⟯ M :=
  -- The identity is `C^n` both ways for the general change of model along
  -- `Φ.toHomeomorph.toOpenPartialHomeomorph`, which `Homeomorph.chartedSpaceComp_def` identifies
  -- with `Φ.toHomeomorph.chartedSpaceComp M`.
  have h : letI := Φ.toHomeomorph.chartedSpaceComp M
      ContMDiff I' I n (id : M → M) ∧ ContMDiff I I' n (id : M → M) := by
    rw [Homeomorph.chartedSpaceComp_def]
    let := Φ.toHomeomorph.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M
    let D := Φ.toHomeomorph.toOpenPartialHomeomorph.chartedSpaceCompDiffeomorph (by simp)
      Φ.contMDiff Φ.symm.contMDiff.contMDiffOn M
    exact ⟨D.contMDiff, D.symm.contMDiff⟩
  letI := Φ.toHomeomorph.chartedSpaceComp M
  { toEquiv := Equiv.refl M
    contMDiff_toFun := h.1
    contMDiff_invFun := h.2 }

/-- The diffeomorphism `Φ.chartedSpaceCompDiffeomorph M` is the identity of `M`. -/
@[simp]
theorem coe_chartedSpaceCompDiffeomorph (Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    letI := Φ.toHomeomorph.chartedSpaceComp M
    ⇑(Φ.chartedSpaceCompDiffeomorph M) = id :=
  (rfl)

/-- The inverse of `Φ.chartedSpaceCompDiffeomorph M` is the identity of `M`. -/
@[simp]
theorem coe_chartedSpaceCompDiffeomorph_symm (Φ : H ≃ₘ^n⟮I, I'⟯ H') (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :
    letI := Φ.toHomeomorph.chartedSpaceComp M
    ⇑(Φ.chartedSpaceCompDiffeomorph M).symm = id :=
  (rfl)

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness at `x` of any map `f : X → M` unchanged. -/
theorem contMDiffAt_chartedSpaceComp_iff (Φ : H ≃ₘ^n⟮I, I'⟯ H')
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : X → M} {x : X} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiffAt I'' I' n f x) ↔ ContMDiffAt I'' I n f x :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  ((Φ.chartedSpaceCompDiffeomorph M).contMDiffAt_diffeomorph_comp_iff le_rfl).symm

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness of any map `f : X → M` unchanged. -/
theorem contMDiff_chartedSpaceComp_iff (Φ : H ≃ₘ^n⟮I, I'⟯ H')
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : X → M} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiff I'' I' n f) ↔ ContMDiff I'' I n f :=
  forall_congr' fun _ ↦ Φ.contMDiffAt_chartedSpaceComp_iff

section Left

variable (Φ : H ≃ₘ^n⟮I, I'⟯ H')
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → X}

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness within a set at a point of any map `f : M → X` unchanged. -/
theorem contMDiffWithinAt_chartedSpaceComp_left_iff {s : Set M} {x : M} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiffWithinAt I' I'' n f s x) ↔ ContMDiffWithinAt I I'' n f s x :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  (Φ.chartedSpaceCompDiffeomorph M).contMDiffWithinAt_comp_diffeomorph_iff le_rfl

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness at `x` of any map `f : M → X` unchanged. -/
theorem contMDiffAt_chartedSpaceComp_left_iff {x : M} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiffAt I' I'' n f x) ↔ ContMDiffAt I I'' n f x :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  (Φ.chartedSpaceCompDiffeomorph M).contMDiffAt_comp_diffeomorph_iff le_rfl

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness on a set of any map `f : M → X` unchanged. -/
theorem contMDiffOn_chartedSpaceComp_left_iff {s : Set M} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiffOn I' I'' n f s) ↔ ContMDiffOn I I'' n f s :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  (Φ.chartedSpaceCompDiffeomorph M).contMDiffOn_comp_diffeomorph_iff le_rfl

/-- Changing the model space of `M` along a `C^n` diffeomorphism of models `Φ : H ≃ₘ^n⟮I, I'⟯ H'`
leaves `C^n` smoothness of any map `f : M → X` unchanged. -/
theorem contMDiff_chartedSpaceComp_left_iff :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiff I' I'' n f) ↔ ContMDiff I I'' n f :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  (Φ.chartedSpaceCompDiffeomorph M).contMDiff_comp_diffeomorph_iff le_rfl

end Left

end Diffeomorph

namespace ContinuousLinearEquiv

variable (A : E ≃L[𝕜] E') {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x : M)

/-- The derivative of the identity of `M`, from the original atlas to the atlas composed with `A`,
is `A`. -/
theorem hasMFDerivAt_id_chartedSpaceComp :
    letI := A.toHomeomorph.chartedSpaceComp M
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E') (id : M → M) x (A : E →L[𝕜] E') := by
  let := A.toHomeomorph.chartedSpaceComp M
  refine ⟨continuousAt_id, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  refine A.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [chart_target_mem_nhds E x] with z hz
  simp [Homeomorph.chartAt_chartedSpaceComp, hz]

/-- The derivative of the identity of `M`, from the atlas composed with `A` to the original atlas,
is the inverse of `A`. -/
theorem hasMFDerivAt_id_chartedSpaceComp_symm :
    letI := A.toHomeomorph.chartedSpaceComp M
    HasMFDerivAt 𝓘(𝕜, E') 𝓘(𝕜, E) (id : M → M) x (A.symm : E' →L[𝕜] E) := by
  let := A.toHomeomorph.chartedSpaceComp M
  refine ⟨continuousAt_id, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  refine A.symm.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [chart_target_mem_nhds E' x] with z hz
  rw [Homeomorph.chartAt_chartedSpaceComp] at hz
  simp_all [Homeomorph.chartAt_chartedSpaceComp]

end ContinuousLinearEquiv

section ModelProd

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] {r : ℕ∞ω}

namespace Diffeomorph

-- The body is exposed so that charted spaces built by `Homeomorph.chartedSpaceComp` along it unfold
-- to it in other modules: diffeomorphisms out of such charted spaces (such as
-- `TauCeti.prodHalfSpaceDiffeomorph`) are data and need this definitional unfolding.
/-- A `C^n` diffeomorphism out of the product manifold `H × G`, read out of the model
`ModelProd H G` charted over itself, the chart structure of charts of manifolds modelled on
`I.prod J`, at any regularity `r ≤ n`. -/
@[expose] def toModelProd (Φ : (H × G) ≃ₘ^n⟮I.prod J, I'⟯ X) (hr : r ≤ n) :
    ModelProd H G ≃ₘ^r⟮I.prod J, I'⟯ X where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := by
    -- Generalize the map, whose type then no longer mentions the product charted space, so
    -- that the charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑Φ := ⟨_, rfl⟩
    have h := Φ.contMDiff.of_le hr
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h
  contMDiff_invFun := by
    -- As for the forward map: generalize so that the charted space can be rewritten.
    obtain ⟨f, hf⟩ : ∃ f, f = ⇑Φ.symm := ⟨_, rfl⟩
    have h := Φ.symm.contMDiff.of_le hr
    rw [← hf, chartedSpaceSelf_prod] at h
    subst hf
    exact h

/-- `Diffeomorph.toModelProd` has the same underlying map. -/
@[simp]
theorem coe_toModelProd (Φ : (H × G) ≃ₘ^n⟮I.prod J, I'⟯ X) (hr : r ≤ n) :
    ⇑(Φ.toModelProd hr) = Φ :=
  (rfl)

/-- `Diffeomorph.toModelProd` has the same inverse. -/
@[simp]
theorem coe_toModelProd_symm (Φ : (H × G) ≃ₘ^n⟮I.prod J, I'⟯ X) (hr : r ≤ n) :
    ⇑(Φ.toModelProd hr).symm = Φ.symm :=
  (rfl)

/-- `Diffeomorph.toModelProd` has the same underlying homeomorphism. -/
@[simp]
theorem toHomeomorph_toModelProd (Φ : (H × G) ≃ₘ^n⟮I.prod J, I'⟯ X) (hr : r ≤ n) :
    (Φ.toModelProd hr).toHomeomorph = Φ.toHomeomorph :=
  (rfl)

end Diffeomorph

end ModelProd
