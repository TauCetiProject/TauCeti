/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Topology.FiberBundle.Pullback.Section
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Coordinates of sections of pullback bundles

A section of the pullback bundle `f *ᵖ B` is a section of `B` along `f`. The preferred
trivialization of the pullback bundle at `x` is the pullback of the preferred trivialization of
`B` at `f x`, so the coordinate reading of the total-space section agrees near `x` with the
coordinate reading `sectionCoord` in the trivialization of `B` at `f x`. Hence a section of
`f *ᵖ B` differentiable into the total space has a differentiable coordinate reading
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback`). Conversely, a
section of `B` along a map `g`, differentiable into the total space of `B`, is differentiable as a
section of `g *ᵖ B`
(`TauCeti.Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt`); in particular the pullback
of a section of `B` differentiable at `g x`, along a map `g` differentiable at `x`, is
differentiable at `x` (`TauCeti.Manifold.mdifferentiableAt_sectionPullback`). On a
boundaryless source, a section of `g *ᵖ B` along a `C^n` map `g`, `C^n` into the total space, read
in any trivialization of `B` containing the image point through an inverse chart of the source, is
`C^n` in the ordinary sense
(`TauCeti.Manifold.contDiffAt_sectionCoord_comp_extChartAt_symm_of_contMDiffAt_pullback`), and
likewise for differentiability
(`differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback`).

Near a point over the base set of a trivialization `e` of `B`, a section of `g *ᵖ B` is the
combination of the pullbacks of the constant sections of `e` given by a basis of the model fibre
(`TauCeti.Manifold.eventually_eq_sum_repr_smul_sectionPullback`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N] (f : C(N, M))

/-- A section of the pullback bundle `f *ᵖ B` that is differentiable into the total space at `x`
has a differentiable coordinate reading, as a section of `B` along `f`, in the preferred
trivialization of `B` at `f x`. -/
theorem mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback
    {σ : ∀ x, ((f : N → M) *ᵖ B) x} {x : N}
    (hσ : MDifferentiableAt J (J.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := (f : N → M) *ᵖ B) y (σ y)) x) :
    MDifferentiableAt J 𝓘(𝕜, F₀) (sectionCoord 𝕜 (F := F₀) (V := B) f σ (f x)) x := by
  rw [mdifferentiableAt_section_iff] at hσ
  refine hσ.congr_of_eventuallyEq ?_
  filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt F₀ B (f x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₀ B (f x)))] with y hy
  -- `σ y : (f *ᵖ B) y` is `B (f y)` only after unfolding, so the lemmas about `B` and its total
  -- space are applied as terms rather than by `rw`.
  refine (sectionCoord_apply (𝕜 := 𝕜) (F := F₀) (V := B) f σ (f x) y).trans
    (((trivializationAt F₀ B (f x)).continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y)).trans ?_)
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply]
  exact congrArg (fun z ↦ (FiberBundle.trivializationAt' (f x) z).2)
    (Pullback.lift_mk (F := F₀) (E := B) f y (σ y)).symm

omit [VectorBundle 𝕜 F₀ B] in
/-- Near a point over the base set of a linear trivialization `e` of `B`, a section `σ` of the
pullback bundle `g *ᵖ B` expands in the pullbacks of the constant sections `y ↦ e.symm y (b k)`, for
a finite basis `b` of the model fibre. The coefficients are the coordinates in `b` of the reading of
`σ` in `e`. -/
theorem eventually_eq_sum_repr_smul_sectionPullback {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 F₀) (e : Trivialization F₀ (TotalSpace.proj : TotalSpace F₀ B → M))
    [e.IsLinear 𝕜] {g : N → M} (σ : ∀ y, (g *ᵖ B) y) {x : N} (hg : ContinuousAt g x)
    (hx : g x ∈ e.baseSet) :
    ∀ᶠ z in 𝓝 x, σ z = ∑ k, b.repr (e ⟨g z, σ z⟩).2 k •
      sectionPullback g (fun y ↦ e.symm y (b k)) z := by
  filter_upwards [hg.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with z hz
  -- The fibre of `g *ᵖ B` over `z` is `B (g z)`, where this is the expansion of `σ z` in the frame.
  have h := e.sum_repr_smul_symmL b hz (σ z)
  have hv : e.continuousLinearMapAt 𝕜 (g z) (σ z) = (e ⟨g z, σ z⟩).2 :=
    e.continuousLinearMapAt_apply_of_mem 𝕜 hz (σ z)
  simp only [e.symmL_apply hz, hv] at h
  simp only [sectionPullback_apply]
  exact h.symm

section Regularity

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} [ChartedSpace HM M]
  {K : Type*} [FunLike K N M] [ContinuousMapClass K N M]

/-- On a boundaryless source, a section of the pullback bundle `g *ᵖ B` that is `C^n` into the
total space at the point over `z`, with `g` also `C^n` there, has a `C^n` coordinate reading at
`z` when parametrized by the inverse chart at `p`, in any trivialization of `B` whose base set
contains the image point. The section is read in `B` by composing it with `Pullback.lift g`. -/
theorem contDiffAt_sectionCoord_comp_extChartAt_symm_of_contMDiffAt_pullback {n : ℕ∞ω}
    [ContMDiffVectorBundle n F₀ B I] [IsManifold J n N] [J.Boundaryless] (g : K)
    {σ : ∀ y, ((g : N → M) *ᵖ B) y} {p : N} {q : M} {z : F}
    (hz : z ∈ (extChartAt J p).target)
    (hg : ContMDiffAt J I n g ((extChartAt J p).symm z))
    (hσ : ContMDiffAt J (J.prod 𝓘(𝕜, F₀)) n
      (fun y ↦ TotalSpace.mk' F₀ (E := (g : N → M) *ᵖ B) y (σ y)) ((extChartAt J p).symm z))
    (hq : g ((extChartAt J p).symm z) ∈ (trivializationAt F₀ B q).baseSet) :
    ContDiffAt 𝕜 n (sectionCoord 𝕜 (F := F₀) (V := B) g σ q ∘ (extChartAt J p).symm) z := by
  -- Composing with `Pullback.lift g` reads `σ` as a section of `B` along `g`: the composite sends
  -- `y` to `Pullback.lift g ⟨y, σ y⟩`, which unfolds to `⟨g y, σ y⟩`.
  have hlift : ContMDiffAt J (I.prod 𝓘(𝕜, F₀)) n
      (fun y ↦ TotalSpace.mk' F₀ (E := B) (g y) (σ y)) ((extChartAt J p).symm z) := by
    have h := (Bundle.Pullback.contMDiffAt_lift g hg).comp _ hσ
    simpa only [Function.comp_def, Bundle.Pullback.lift] using h
  exact contDiffAt_sectionCoord_comp_extChartAt_symm (F := F₀) g σ hz hlift hq

/-- On a boundaryless source, a section of the pullback bundle `g *ᵖ B` that is differentiable into
the total space at the point over `z`, with `g` also differentiable there, has a differentiable
coordinate reading at `z` when parametrized by the inverse chart at `p`, in any trivialization of
`B` whose base set contains the image point. The section is read in `B` by composing it with
`Pullback.lift g`. -/
theorem differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
    [ContMDiffVectorBundle 1 F₀ B I] [IsManifold J 1 N] [J.Boundaryless] (g : K)
    {σ : ∀ y, ((g : N → M) *ᵖ B) y} {p : N} {q : M} {z : F}
    (hz : z ∈ (extChartAt J p).target)
    (hg : MDifferentiableAt J I g ((extChartAt J p).symm z))
    (hσ : MDifferentiableAt J (J.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := (g : N → M) *ᵖ B) y (σ y)) ((extChartAt J p).symm z))
    (hq : g ((extChartAt J p).symm z) ∈ (trivializationAt F₀ B q).baseSet) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F₀) (V := B) g σ q ∘ (extChartAt J p).symm) z := by
  -- As in the `C^n` form, the composite with `Pullback.lift g` unfolds to `y ↦ ⟨g y, σ y⟩`.
  have hlift : MDifferentiableAt J (I.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := B) (g y) (σ y)) ((extChartAt J p).symm z) := by
    have h := (Bundle.Pullback.mdifferentiableAt_lift g hg).comp _ hσ
    simpa only [Function.comp_def, Bundle.Pullback.lift] using h
  exact differentiableAt_sectionCoord_comp_extChartAt_symm (F := F₀) g σ hz hlift hq

omit [∀ x, Module 𝕜 (B x)] [VectorBundle 𝕜 F₀ B] in
/-- A section of `B` along a map `g` which is differentiable at `x` into the total space of `B` is
differentiable at `x` as a section of the pullback bundle `g *ᵖ B`. -/
theorem mdifferentiableAt_pullback_of_mdifferentiableAt (g : K) {σ : ∀ y, ((g : N → M) *ᵖ B) y}
    {x : N}
    (hσ : MDifferentiableAt J (I.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := B) (g y) (σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := (g : N → M) *ᵖ B) y (σ y)) x := by
  rw [mdifferentiableAt_totalSpace_iff] at hσ ⊢
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply]
  exact ⟨mdifferentiableAt_id, hσ.2⟩

omit [∀ x, Module 𝕜 (B x)] [VectorBundle 𝕜 F₀ B] in
/-- The pullback along a map `g` differentiable at `x` of a section of `B` differentiable at `g x`
is differentiable at `x` as a section of `g *ᵖ B`. -/
theorem mdifferentiableAt_sectionPullback (g : K) {s : ∀ y, B y} {x : N}
    (hg : MDifferentiableAt J I g x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (fun y ↦ TotalSpace.mk' F₀ y (s y)) (g x)) :
    MDifferentiableAt J (J.prod 𝓘(𝕜, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (E := (g : N → M) *ᵖ B) y (sectionPullback g s y)) x := by
  simpa only [sectionPullback_apply] using
    mdifferentiableAt_pullback_of_mdifferentiableAt g (hs.comp x hg)

end Regularity

end TauCeti.Manifold
