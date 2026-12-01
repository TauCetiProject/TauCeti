/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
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
  zero ideal on the chart target `TauCeti.holomorphicStructureSheaf.chartTargetOpens I x`
  (`TauCeti.holomorphicStructureSheaf.mem_chartTargetOpens`) into `X`. On points it is the
  inverse chart (`TauCeti.holomorphicStructureSheaf.chartImmersion_base_apply`), and its range is
  the chart source (`TauCeti.holomorphicStructureSheaf.range_chartImmersion`), which contains `x`
  (`TauCeti.holomorphicStructureSheaf.mem_range_chartImmersion`).
* `TauCeti.holomorphicStructureSheaf.chartImmersionOver I X x`: the universe lift of
  `chartImmersion I x` as a morphism over `Spec (ULift ℂ)`
  (`TauCeti.holomorphicStructureSheaf.uliftMap_chartImmersion_comp_hom`).
* `TauCeti.holomorphicStructureSheaf.isComplexAnalyticSpace_toOver`: the local-model condition.
* `TauCeti.ComplexAnalyticSpace.ofManifold I X`: the complex manifold `X` as a complex analytic
  space.

For a point `x`, the inverse of the chart at `x`, read in linear coordinates `E ≃ ℂⁿ`, is a
holomorphic open embedding of the chart target `U ⊆ ℂⁿ` into `X`, because the extended chart
is a diffeomorphism onto its target (`TauCeti.extChartAtDiffeomorph`). Composed with the inclusion
`TauCeti.closedAnalyticSubspace.ι` of the local model of the zero ideal on `U`, which is an open
immersion (`TauCeti.closedAnalyticSubspace.isOpenImmersion_ι_bot`), it is an open immersion of
locally ringed spaces: the chart is an analytic local inverse of the inverse chart, so the
inverse chart is an open immersion by
`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom`. Its universe lift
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
def chartTargetOpens : Opens (Fin (Module.finrank ℂ E) → ℂ) :=
  ⟨coordEquiv.symm ⁻¹' (extChartAt I x).target,
    (isOpen_extChartAt_target x).preimage coordEquiv.symm.continuous⟩

/-- The inverse of the chart at `x`, read in linear coordinates. -/
private def chartInv (w : chartTargetOpens I x) : X :=
  (extChartAt I x).symm (coordEquiv.symm w.val)

/-- The linear coordinates identify `chartTargetOpens I x` with the chart target. -/
private def chartCoordHomeomorph : chartTargetOpens I x ≃ₜ extChartTargetOpens I x :=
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
private def chartPoint : chartTargetOpens I x :=
  ⟨coordEquiv (extChartAt I x x), by
    simp [chartTargetOpens]⟩

private theorem isOpenEmbedding_chartInv : IsOpenEmbedding (chartInv I x) := by
  rw [chartInv_eq]
  exact (chartSourceOpens H x).isOpen.isOpenEmbedding_subtypeVal.comp
    ((extChartAtDiffeomorph (I := I) ω x).symm.toHomeomorph.isOpenEmbedding.comp
      (chartCoordHomeomorph I x).isOpenEmbedding)

open scoped Classical in
/-- The chart at `x`, read in linear coordinates, extended by `chartPoint` outside its source: an
analytic local inverse of `chartInv`. -/
private def chartCoord (y : X) : chartTargetOpens I x :=
  if h : y ∈ (extChartAt I x).source then
    ⟨coordEquiv (extChartAt I x y), by
      simpa [chartTargetOpens] using (extChartAt I x).map_source h⟩
  else chartPoint I x

omit [IsManifold I ω X] in
private theorem chartCoord_chartInv (v : chartTargetOpens I x) :
    chartCoord I x (chartInv I x v) = v := by
  have hv : chartInv I x v ∈ (extChartAt I x).source := (extChartAt I x).map_target v.property
  simp only [chartInv] at hv
  apply Subtype.ext
  simp only [chartCoord, chartInv, hv, ↓reduceDIte, (extChartAt I x).right_inv v.property,
    ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I ω X] in
private theorem chartInv_chartCoord {y : X} (hy : y ∈ (extChartAt I x).source) :
    chartInv I x (chartCoord I x y) = y := by
  simp only [chartCoord, hy, ↓reduceDIte, chartInv, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I x).left_inv hy]

private theorem contMDiffAt_chartCoord {y : X} (hy : y ∈ (extChartAt I x).source) :
    ContMDiffAt I 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ω (chartCoord I x) y := by
  refine (ContMDiffAt.subtypeVal_comp_iff (chartTargetOpens I x) _ y).mp ?_
  refine (coordEquiv.contDiff.contMDiff.contMDiffAt.comp y
    (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with y' hy'
  simp only [chartCoord, hy', ↓reduceDIte, Function.comp_apply]

/-- The zero ideal of holomorphic functions on the chart target. -/
private abbrev chartIdeal : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
    (chartTargetOpens I x)).presheaf.obj (op ⊤)) := ⊥

/-- **The chart at `x` as an open immersion.** The inverse chart at `x`, read in linear
coordinates, from the local model of the zero ideal on the chart target
`chartTargetOpens I x ⊆ ℂⁿ`. It is an open immersion of locally ringed spaces whose range contains
`x` (`mem_range_chartImmersion`). -/
def chartImmersion : closedAnalyticSubspace (⊥ : Ideal ((holomorphicStructureSheaf
    𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartTargetOpens I x)).presheaf.obj (op ⊤))) ⟶
      locallyRingedSpace I X :=
  closedAnalyticSubspace.ι (chartIdeal I x) ≫
    locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)

/-- The inverse chart at `x` is an open immersion of the local model of the zero ideal: it is the
inclusion of the local model, followed by the inverse chart, which is an analytic open embedding
with the analytic local inverse `chartCoord`. -/
instance isOpenImmersion_chartImmersion :
    LocallyRingedSpace.IsOpenImmersion (chartImmersion I x) := by
  have := isOpenImmersion_locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)
    (isOpenEmbedding_chartInv I x) fun w ↦ ⟨chartCoord I x,
      (isOpen_extChartAt_source x).eventually_mem ((extChartAt I x).map_target w.property)
        |>.mono fun _ ↦ contMDiffAt_chartCoord I x,
      Eventually.of_forall (chartCoord_chartInv I x)⟩
  unfold chartImmersion
  infer_instance

omit [IsManifold I ω X] in
/-- A point of `ℂⁿ` lies in the chart target `chartTargetOpens I x` if and only if it corresponds
to a point of the target of the extended chart at `x` under the linear coordinates `E ≃ ℂⁿ`. -/
theorem mem_chartTargetOpens {w : Fin (Module.finrank ℂ E) → ℂ} :
    w ∈ chartTargetOpens I x ↔ (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).symm w ∈ (extChartAt I x).target :=
  Iff.rfl

/-- On points, the open immersion of the chart at `x` is the inverse of the extended chart at `x`,
read in the linear coordinates `E ≃ ℂⁿ`. -/
@[simp]
theorem chartImmersion_base_apply (z : closedAnalyticSubspace.zeroLocus (⊥ : Ideal
    ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      (chartTargetOpens I x)).presheaf.obj (op ⊤)))) :
    (chartImmersion I x).base z = (extChartAt I x).symm
      ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
        E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).symm z.val.val) :=
  (rfl)

/-- The range of the open immersion of the chart at `x` is the source of the chart at `x`. -/
theorem range_chartImmersion : Set.range (chartImmersion I x).base = (extChartAt I x).source := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact (extChartAt I x).map_target ((mem_chartTargetOpens I x).mp z.val.property)
  · intro hy
    exact ⟨⟨chartCoord I x y, by rw [closedAnalyticSubspace.zeroLocus_bot]; trivial⟩,
      chartInv_chartCoord I x hy⟩

/-- The range of the open immersion of the chart at `x` contains `x`. -/
theorem mem_range_chartImmersion : x ∈ Set.range (chartImmersion I x).base :=
  (range_chartImmersion I x).symm ▸ mem_extChartAt_source x

/-- The inverse chart pulls constant functions back to constant functions. -/
private theorem chartImmersion_c_app_top_algebraMap (c : ℂ) :
    (chartImmersion I x).c.app (op ⊤)
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c) =
        closedAnalyticSubspace.constRingHom (chartIdeal I x) c := by
  have hpre : (locallyRingedSpaceHom (chartInv I x) (contMDiff_chartInv I x)).c.app (op ⊤)
      (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c) =
      algebraMap ℂ ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
        (chartTargetOpens I x)).presheaf.obj (op ⊤)) c :=
    holomorphicStructureSheaf.ext fun w ↦
      (locallyRingedSpaceHom_c_app_apply _ _ (op ⊤) _ w).trans
        ((algebraMap_apply _ c _).trans (algebraMap_apply _ c _).symm)
  -- The sections of a composite are pulled back along the second map and then along the first,
  -- and the preimage of `⊤` is `⊤`, so `ι` is applied to `hpre` by unification.
  exact (ConcreteCategory.congr_arg ((closedAnalyticSubspace.ι (chartIdeal I x)).c.app (op ⊤))
    hpre).trans (closedAnalyticSubspace.constRingHom_apply _ c).symm

end Chart

/-! ### The local-model condition -/

variable [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω X]

/-- The universe lift of the open immersion of the chart at `x` is a morphism over
`Spec (ULift ℂ)`: it pulls the constant functions on `X` back to the constant functions on the
local model. -/
theorem uliftMap_chartImmersion_comp_hom (x : X) :
    LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) ≫ (toOver.{u} I X).hom =
      (closedAnalyticSubspace.toOver.{u} (⊥ : Ideal ((holomorphicStructureSheaf
        𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) (chartTargetOpens I x)).presheaf.obj (op ⊤)))).hom := by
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

/-- **The chart at `x` over `Spec (ULift ℂ)`.** The universe lift of the open immersion of the chart
at `x` (`chartImmersion`), as a morphism over `Spec (ULift ℂ)` from the local model of the zero
ideal on the chart target `chartTargetOpens I x` to `toOver I X`. -/
def chartImmersionOver (x : X) : closedAnalyticSubspace.toOver.{u} (⊥ : Ideal
    ((holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
      (chartTargetOpens I x)).presheaf.obj (op ⊤))) ⟶ toOver.{u} I X :=
  Over.homMk (LocallyRingedSpace.uliftMap.{u} (chartImmersion I x))
    (uliftMap_chartImmersion_comp_hom I X x)

/-- The underlying morphism of `chartImmersionOver I X x` is the universe lift of the open
immersion of the chart at `x`. -/
@[simp]
theorem chartImmersionOver_left (x : X) :
    (chartImmersionOver.{u} I X x).left = LocallyRingedSpace.uliftMap.{u} (chartImmersion I x) :=
  (rfl)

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
  let e : (toOver.{u} I X).left.restrict W.isOpenEmbedding ≅
      (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).left :=
    LocallyRingedSpace.isoOfSheafedSpaceIso
      (SheafedSpace.isoMk (PresheafedSpace.IsOpenImmersion.isoOfRangeEq R.toHom F.toHom hR))
  have he : e.hom ≫ F = R :=
    LocallyRingedSpace.Hom.ext' (PresheafedSpace.IsOpenImmersion.lift_fac F.toHom R.toHom hR.le)
  refine ⟨W, ⟨ULift.up z, congrArg ULift.up hz⟩, _, chartTargetOpens I x, chartIdeal I x,
    Submodule.fg_bot, ⟨Over.isoMk e ?_⟩⟩
  -- Unfold the structure morphisms of the two objects of `Over.mk` and of the local model.
  change e.hom ≫ (closedAnalyticSubspace.toOver.{u} (chartIdeal I x)).hom = R ≫ (toOver.{u} I X).hom
  rw [← uliftMap_chartImmersion_comp_hom I X x]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (toOver.{u} I X).hom) he)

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
