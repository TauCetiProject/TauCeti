/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Complex manifolds are complex analytic spaces

A finite-dimensional complex manifold `X` without boundary, with its sheaf of holomorphic
functions, is a complex analytic space: near every point it is isomorphic, over
`Spec (ULift ℂ)`, to the local model of the zero ideal on an open subset of `ℂⁿ`, namely to the
open subset itself with its holomorphic functions. The isomorphism is given by a coordinate chart.

## Main definitions and results

* `TauCeti.holomorphicStructureSheaf.toOver I X`: the holomorphic locally ringed space of `X`,
  lifted to universe `u`, over `Spec (ULift ℂ)` through its constant functions.
* `TauCeti.holomorphicStructureSheaf.chartImmersion I x`: the inverse chart at `x`, read in
  linear coordinates, as an open immersion
  (`TauCeti.holomorphicStructureSheaf.isOpenImmersion_chartImmersion`) of the local model of the
  zero ideal on the chart target `TauCeti.holomorphicStructureSheaf.chartOpens I x` into `X`, whose
  range contains `x` (`TauCeti.holomorphicStructureSheaf.mem_range_chartImmersion`).
* `TauCeti.holomorphicStructureSheaf.isComplexAnalyticSpace_toOver`: the local-model condition.
* `TauCeti.ComplexAnalyticSpace.ofManifold I X`: the complex manifold `X` as a complex analytic
  space.

For a point `x`, the inverse of the chart at `x`, read in linear coordinates `E ≃ ℂⁿ`, is a
holomorphic open embedding of the chart target `U ⊆ ℂⁿ` into `X`, because the extended chart
is a diffeomorphism onto its target (`TauCeti.extChartAtDiffeomorph`). Composed with the inclusion
`TauCeti.closedAnalyticSubspace.ι` of the local model of the zero ideal on `U`, it is an open
immersion of locally ringed spaces, by Mathlib's criterion
`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.of_stalk_iso`: its stalk maps are the
quotient maps by the zero ideal (`TauCeti.closedAnalyticSubspace.stalkMap_ι_bot_bijective`)
followed by pullback of germs along the inverse chart, which the chart inverts
(`TauCeti.holomorphicStructureSheaf.stalkPullback_bijective`). Its universe lift
(`AlgebraicGeometry.LocallyRingedSpace.uliftMap`) is then isomorphic to the restriction of the
lifted space of `X` to its range. Pullback of functions preserves the constant functions, so these
open immersions lie over `Spec (ULift ℂ)`. No Hausdorff or second-countability assumption is
needed, as none is part of the definition of complex analytic spaces.

## References

* Gerd Fischer, *Complex Analytic Geometry*, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (complex manifolds as complex spaces).
* Hans Grauert and Reinhold Remmert, *Coherent Analytic Sheaves*, Grundlehren der mathematischen
  Wissenschaften 265, Springer, 1984, Chapter 1.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- **A complex manifold over `Spec ℂ`.** The holomorphic locally ringed space of `X`, lifted to
universe `u`, over `Spec (ULift ℂ)` through its constant functions.

The body is exposed because the statement of `toOver_hom` gives the structure morphism as a
morphism out of the universe lift, which typechecks only when the underlying space of `toOver I X`
is definitionally that universe lift (`toOver_left`). -/
@[expose] def toOver : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
  Over.mk ((locallyRingedSpace I X).ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))).ulift ≫
        ((locallyRingedSpace I X).uliftΓIso.{u}).inv))

/-- The underlying locally ringed space of `toOver I X` is the universe lift of the holomorphic
locally ringed space of `X`. -/
@[simp]
theorem toOver_left : (toOver.{u} I X).left = (locallyRingedSpace I X).ulift.{u} :=
  (rfl)

/-- The structure morphism of `toOver I X` is induced by the constant functions. -/
theorem toOver_hom : (toOver.{u} I X).hom = (locallyRingedSpace I X).ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))).ulift ≫
        ((locallyRingedSpace I X).uliftΓIso.{u}).inv) :=
  (rfl)

/-! ### Charts as open immersions of local models -/

section Chart

variable {X} [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω X] (x : X)

/-- Linear coordinates on the model space. -/
private abbrev coordEquiv : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The target of the chart at `x`, in linear coordinates: an open subset of `ℂⁿ`, where `n` is
the complex dimension of `X`. -/
def chartOpens : Opens (Fin (Module.finrank ℂ E) → ℂ) :=
  ⟨coordEquiv.symm ⁻¹' (extChartAt I x).target,
    (isOpen_extChartAt_target x).preimage coordEquiv.symm.continuous⟩

/-- The inverse of the chart at `x`, read in linear coordinates. -/
private def chartInv (w : chartOpens I x) : X :=
  (extChartAt I x).symm (coordEquiv.symm w.val)

/-- The linear coordinates identify `chartOpens I x` with the chart target. -/
private def chartCoordHomeomorph : chartOpens I x ≃ₜ extChartTargetOpens I x :=
  coordEquiv.symm.toHomeomorph.subtype fun _ ↦ mem_extChartTargetOpens.symm

/-- The inverse chart in linear coordinates is the inverse of the chart diffeomorphism
`extChartAtDiffeomorph`, after the linear change of coordinates. -/
private theorem chartInv_eq : chartInv I x =
    Subtype.val ∘ (extChartAtDiffeomorph (I := I) ω x).symm ∘ chartCoordHomeomorph I x :=
  funext fun w ↦
    (coe_extChartAtDiffeomorph_symm_apply (n := ω) x (chartCoordHomeomorph I x w)).symm

private theorem contMDiff_chartInv :
    ContMDiff 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) I ω (chartInv I x) := by
  have hcoord : ContMDiff 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) 𝓘(ℂ, E) ω
      (chartCoordHomeomorph I x) :=
    (ContMDiff.subtypeVal_comp_iff (extChartTargetOpens I x) _).mp
      ((coordEquiv (E := E)).symm.contDiff.contMDiff.comp contMDiff_subtypeVal)
  rw [chartInv_eq]
  exact contMDiff_subtypeVal.comp ((extChartAtDiffeomorph ω x).symm.contMDiff.comp hcoord)

/-- The point of the chart target at which the inverse chart takes the value `x`. -/
private def chartPoint : chartOpens I x :=
  ⟨coordEquiv (extChartAt I x x), by
    simp [chartOpens]⟩

omit [IsManifold I ω X] in
private theorem chartInv_chartPoint : chartInv I x (chartPoint I x) = x := by
  simp [chartInv, chartPoint]

private theorem isOpenEmbedding_chartInv : IsOpenEmbedding (chartInv I x) := by
  rw [chartInv_eq]
  exact (chartSourceOpens H x).isOpen.isOpenEmbedding_subtypeVal.comp
    ((extChartAtDiffeomorph (I := I) ω x).symm.toHomeomorph.isOpenEmbedding.comp
      (chartCoordHomeomorph I x).isOpenEmbedding)

/-- Pullback of germs along the inverse chart is bijective: the chart is a local analytic
inverse. -/
private theorem stalkPrecomp_chartInv_bijective (w : chartOpens I x) :
    Function.Bijective (stalkPrecomp 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartOpens I x)
      (chartInv I x) (contMDiff_chartInv I x) w) := by
  classical
  rw [← stalkPullback_eq_stalkPrecomp]
  have hsrc : ∀ v : chartOpens I x, chartInv I x v ∈ (extChartAt I x).source :=
    fun v ↦ (extChartAt I x).map_target v.property
  let g : X → chartOpens I x := fun y ↦ if h : y ∈ (extChartAt I x).source then
    ⟨coordEquiv (extChartAt I x y), by simpa [chartOpens] using (extChartAt I x).map_source h⟩
    else chartPoint I x
  have hnhds : ∀ᶠ y in 𝓝 (chartInv I x w), y ∈ (extChartAt I x).source :=
    (isOpen_extChartAt_source x).mem_nhds (hsrc w)
  refine stalkPullback_bijective _ (g := g) ?_ (Eventually.of_forall fun v ↦ ?_) ?_
  · filter_upwards [hnhds] with y hy
    refine (ContMDiffAt.subtypeVal_comp_iff (chartOpens I x) g y).mp ?_
    refine (coordEquiv.contDiff.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with y' hy'
    simp only [g, hy', ↓reduceDIte, Function.comp_apply]
  · have hv := hsrc v
    simp only [chartInv] at hv
    apply Subtype.ext
    simp only [g, chartInv, hv, ↓reduceDIte, (extChartAt I x).right_inv v.property,
      ContinuousLinearEquiv.apply_symm_apply]
  · filter_upwards [hnhds] with y hy
    simp only [g, hy, ↓reduceDIte, chartInv, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I x).left_inv hy]

/-- The zero ideal of holomorphic functions on the chart target. -/
private abbrev chartIdeal : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
    (chartOpens I x)).presheaf.obj (op ⊤)) := ⊥

/-- **The chart at `x` as an open immersion.** The inverse chart at `x`, read in linear
coordinates, from the local model of the zero ideal on the chart target `chartOpens I x ⊆ ℂⁿ`.
It is an open immersion of locally ringed spaces whose range contains `x`
(`mem_range_chartImmersion`). -/
def chartImmersion : closedAnalyticSubspace (⊥ : Ideal ((holomorphicStructureSheaf
    𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartOpens I x)).presheaf.obj (op ⊤))) ⟶
      locallyRingedSpace I X :=
  closedAnalyticSubspace.ι (chartIdeal I x) ≫
    locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)

/-- The inverse chart at `x` is an open immersion of the local model of the zero ideal. -/
instance isOpenImmersion_chartImmersion :
    LocallyRingedSpace.IsOpenImmersion (chartImmersion I x) := by
  refine LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ ?_ (stalk_iso := fun z ↦ ?_)
  · have hopen : IsOpen (closedAnalyticSubspace.zeroLocus (chartIdeal I x)) := by
      rw [closedAnalyticSubspace.zeroLocus_bot]
      exact isOpen_univ
    exact (isOpenEmbedding_chartInv I x).comp hopen.isOpenEmbedding_subtypeVal
  · have h₁ : IsIso ((locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)).stalkMap
        ((closedAnalyticSubspace.ι (chartIdeal I x)).base z)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have h : ⇑((locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)).stalkMap
          ((closedAnalyticSubspace.ι (chartIdeal I x)).base z)).hom =
          stalkPrecomp _ _ (chartInv I x) (contMDiff_chartInv I x) z.val :=
        funext (stalkMap_locallyRingedSpaceHom_apply _ _ z.val)
      exact h ▸ stalkPrecomp_chartInv_bijective I x z.val
    have h₂ : IsIso ((closedAnalyticSubspace.ι (chartIdeal I x)).stalkMap z) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (closedAnalyticSubspace.stalkMap_ι_bot_bijective z)
    have key : IsIso ((locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)).stalkMap
        ((closedAnalyticSubspace.ι (chartIdeal I x)).base z) ≫
          (closedAnalyticSubspace.ι (chartIdeal I x)).stalkMap z) := inferInstance
    exact (LocallyRingedSpace.stalkMap_comp _ _ z) ▸ key

/-- The range of the open immersion of the chart at `x` contains `x`. -/
theorem mem_range_chartImmersion : x ∈ Set.range (chartImmersion I x).base :=
  ⟨⟨chartPoint I x, by rw [closedAnalyticSubspace.zeroLocus_bot]; trivial⟩,
    chartInv_chartPoint I x⟩

/-- The inverse chart pulls constant functions back to constant functions. -/
private theorem chartImmersion_c_app_top_algebraMap (c : ℂ) :
    (chartImmersion I x).c.app (op ⊤)
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c) =
        closedAnalyticSubspace.constRingHom (chartIdeal I x) c := by
  have hpre : precomp 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartOpens I x) (chartInv I x)
      (contMDiff_chartInv I x) (op ⊤)
        (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c) =
      algebraMap ℂ ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
        (chartOpens I x)).presheaf.obj (op ⊤)) c :=
    holomorphicStructureSheaf.ext fun w ↦
      (precomp_apply _ _ _ _ _ _ w).trans
        ((algebraMap_apply _ c _).trans (algebraMap_apply _ c _).symm)
  rw [chartImmersion, LocallyRingedSpace.comp_c_app]
  -- The sections of the two locally ringed spaces are those of the structure sheaves only up to
  -- unfolding, so these rewrites need `erw`.
  erw [CommRingCat.comp_apply]
  rw [locallyRingedSpaceHom_c_app]
  erw [hpre, closedAnalyticSubspace.ι_c_app]
  rw [closedAnalyticSubspace.constRingHom_apply]
  -- Both sides restrict the constant function `c` on the chart target: its preimage of `⊤` is `⊤`.
  rfl

end Chart

/-! ### The local-model condition -/

variable [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω X]

/-- The universe lift of the inverse chart at `x` is a morphism over `Spec (ULift ℂ)`. -/
private theorem uliftMap_chartImmersion_comp_hom (x : X) :
    LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) ≫ (toOver.{u} I X).hom =
      (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).hom := by
  have hnat : LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) ≫
      (locallyRingedSpace I X).ulift.{u}.toΓSpec =
      (closedAnalyticSubspace (chartIdeal I x)).ulift.{u}.toΓSpec ≫
        Spec.locallyRingedSpaceMap
          (LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x)).op) :=
    identityToΓSpec.naturality _
  have hconst : CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))) ≫
        LocallyRingedSpace.Γ.map (chartImmersion I x).op =
      CommRingCat.ofHom (closedAnalyticSubspace.constRingHom (chartIdeal I x)) := by
    ext c
    exact chartImmersion_c_app_top_algebraMap I x c
  have hring : CommRingCat.ofHom
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))).ulift ≫
        ((locallyRingedSpace I X).uliftΓIso.{u}).inv ≫
          LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x)).op =
      CommRingCat.ofHom (closedAnalyticSubspace.constRingHom (chartIdeal I x)).ulift ≫
        ((closedAnalyticSubspace (chartIdeal I x)).uliftΓIso.{u}).inv := by
    -- The constant functions are typed through the sections of the structure sheaf, and the
    -- universe lift of the global sections through `Γ`; the two agree only up to unfolding.
    erw [LocallyRingedSpace.uliftΓIso_inv_comp_Γ_map_uliftMap]
    exact congrArg (· ≫ ((closedAnalyticSubspace (chartIdeal I x)).uliftΓIso.{u}).inv)
      ((CommRingCat.uliftFunctor.{u}.map_comp _ _).symm.trans
        (congrArg CommRingCat.uliftFunctor.{u}.map hconst))
  rw [toOver_hom, closedAnalyticSubspace.toOver_hom]
  -- As above, the structure morphisms are typed only up to unfolding `Γ`.
  erw [reassoc_of% hnat, ← Spec.locallyRingedSpaceMap_comp, Category.assoc, hring]
  -- The two sides now differ only in how the global sections of the local model are typed.
  rfl

/-- **Complex manifolds satisfy the local-model condition.** Near every point, a
finite-dimensional complex manifold without boundary is isomorphic over `Spec (ULift ℂ)` to the
local model of the zero ideal on an open subset of `ℂⁿ`, through the chart at that point. -/
theorem isComplexAnalyticSpace_toOver : IsComplexAnalyticSpace (toOver.{u} I X) := by
  refine (isComplexAnalyticSpace_iff _).mpr fun ⟨(x : X)⟩ ↦ ?_
  let F : (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).left ⟶ (toOver.{u} I X).left :=
    LocallyRingedSpace.uliftMap.{u} (chartImmersion I x)
  have hF : LocallyRingedSpace.IsOpenImmersion F :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x)))
  let W : Opens (toOver.{u} I X).left := ⟨Set.range F.base, hF.base_open.isOpen_range⟩
  let R := (toOver.{u} I X).left.ofRestrict W.isOpenEmbedding
  have hR : Set.range R.base = Set.range F.base := Subtype.range_coe
  obtain ⟨z, hz⟩ := mem_range_chartImmersion I x
  refine ⟨W, ⟨ULift.up z, congrArg ULift.up hz⟩, _, chartOpens I x, chartIdeal I x,
    Submodule.fg_bot, ⟨Over.isoMk
      { hom := LocallyRingedSpace.IsOpenImmersion.lift F R hR.le
        inv := LocallyRingedSpace.IsOpenImmersion.lift R F hR.ge
        hom_inv_id := by
          rw [← cancel_mono R]
          simp only [Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
            Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono F]
          simp only [Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
            Category.id_comp] } ?_⟩⟩
  -- Unfold the structure morphisms of the two objects of `Over.mk` and of the local model.
  change LocallyRingedSpace.IsOpenImmersion.lift F R hR.le ≫
    (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).hom = R ≫ (toOver.{u} I X).hom
  have hFhom : F ≫ (toOver.{u} I X).hom =
      (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).hom :=
    uliftMap_chartImmersion_comp_hom I X x
  rw [← hFhom, ← Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac]

end TauCeti.holomorphicStructureSheaf

namespace TauCeti.ComplexAnalyticSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]

/-- **A complex manifold as a complex analytic space.** A finite-dimensional complex manifold
without boundary, with its sheaf of holomorphic functions, in universe `u`. -/
def ofManifold : ComplexAnalyticSpace.{u} :=
  ⟨holomorphicStructureSheaf.toOver.{u} I X,
    holomorphicStructureSheaf.isComplexAnalyticSpace_toOver I X⟩

/-- The underlying object over `Spec (ULift ℂ)` of the complex analytic space of a complex
manifold. -/
@[simp]
theorem ofManifold_obj : (ofManifold.{u} I X).obj = holomorphicStructureSheaf.toOver.{u} I X :=
  (rfl)

end TauCeti.ComplexAnalyticSpace
