/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic

/-!
# The weak differential of a section of a vector bundle

Let `s` be a continuous section of a vector bundle `V → M` with a weak differential `Ds`, as a map
from `M` to the total space of `V`; by `TauCeti.isSobolevMap_mk_iff_exists_represents` and
`TauCeti.IsSobolevMap.exists_hasWeakMFDerivMap` this is the case for the continuous representatives
of the elements of `W^{1,p}(V)`. This file shows that at almost every point `x` there is a section
`t`, differentiable at `x` in the classical sense, with the same value and the same differential at
`x` as `s` (`TauCeti.ae_exists_section_mfderiv_eq`). In a chart of `V` in which `s` reads as `u`,
with weak derivative `Du`, the section `t` reads as `z ↦ u y + Du y (z - y)`.

Consequently every pointwise identity between the value, the differential and the covariant
derivative of a section differentiable at a point holds almost everywhere for Sobolev sections.

## Main results

* `TauCeti.HasWeakMFDerivMap.chartTangentHom_mk_ae`: in a bundle chart, the weak differential of a
  section with reading `u` is `(id, Du)`.
* `TauCeti.ae_exists_section_mfderiv_eq`: almost everywhere, the weak differential of a section is
  the differential of a section differentiable at the point.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)

local notation "IE" => 𝓘(ℝ, E)
local notation "IV" => ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, F)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] in
/-- Over the image of chart `i`, sections take values in the source of the chart of the total space
over chart `i`. -/
private theorem mk_extend_symm_mem_source {i : Fin A.n} {y : E} (hy : y ∈ A.image i)
    (t : ∀ x, V x) : TotalSpace.mk' F (((A.chart i).extend IE).symm y)
      (t (((A.chart i).extend IE).symm y)) ∈
        (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).source := by
  obtain ⟨hyt, hyb⟩ := A.image_subset_target_inter_preimage_baseSet i hy
  simp only [mfld_simps]
  exact A.mk_mem_chartAt_source i ((A.chart i).map_target hyt) hyb _

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, E) 1 M] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] in
/-- In chart `i`, a section `t` with reading `u`, as a map to the total space, is `y ↦ (y, u y)`. -/
private theorem extend_comp_mk_comp_extend_symm {i : Fin A.n} {y : E} (hy : y ∈ A.image i)
    (t : ∀ x, V x) : ((chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).extend IV ∘
      (fun x ↦ TotalSpace.mk' F x (t x)) ∘ ((A.chart i).extend IE).symm) y =
        (y, A.coord i t y) := by
  obtain ⟨hyt, hyb⟩ := A.image_subset_target_inter_preimage_baseSet i hy
  simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq] using A.extend_chartAt_mk_chart_symm t i hyt hyb

/-- **The weak differential of a section in a bundle chart.** In chart `i`, the weak differential of
a continuous section whose reading has the weak derivative `Du`, as a map to the total space, is
`(id, Du)` almost everywhere. For the classical differential this is
`TauCeti.FiniteBundleAtlas.chartTangentHom_mfderiv_mk`. -/
theorem HasWeakMFDerivMap.chartTangentHom_mk_ae {s : ∀ x, V x}
    (hc : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    {Ds : (x : M) → TangentSpace IE x →L[ℝ] TangentSpace IV (TotalSpace.mk' F x (s x))}
    (hDs : HasWeakMFDerivMap IE IV (fun x ↦ TotalSpace.mk' F x (s x)) Ds)
    (i : Fin A.n) {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i) (A.coord i s) Du) :
    ∀ᵐ y ∂volume.restrict (A.image i : Set E), chartTangentHom IE IV (A.chart i)
      (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V))
        (fun x ↦ TotalSpace.mk' F x (s x)) Ds y = (ContinuousLinearMap.id ℝ E).prod (Du y) := by
  have : IsManifold IV 1 (TotalSpace F V) := Bundle.TotalSpace.isManifold (IB := IE) F V
  have hw₁ := (hDs.hasWeakFDerivOn_extend_comp_extend_symm hc
    (IsManifold.chart_mem_maximalAtlas (A.center i))
    (IsManifold.chart_mem_maximalAtlas (⟨A.center i, 0⟩ : TotalSpace F V))).mono
      (Ω' := A.image i) (interior_maximal (fun y hy ↦
        ⟨by simpa only [mfld_simps] using (A.image_subset_target_inter_preimage_baseSet i hy).1,
          mk_extend_symm_mem_source A hy s⟩) (A.image i).isOpen)
  have hid := hasWeakFDerivOn_of_eqOn_continuousLinearMap (μ := volume) (Ω := A.image i)
    (u := id) (A := .id ℝ E) fun _ _ ↦ rfl
  exact (hw₁.congr_ae ((ae_restrict_iff' (A.image i).isOpen.measurableSet).2
    (.of_forall fun y hy ↦ extend_comp_mk_comp_extend_symm A hy s))).ae_eq (hid.prodMk hDu)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- If a linear map at a value of the section `s` has the chart expression `(id, D)`, then it is the
differential of the section with reading `z ↦ u y + D (z - y)`, for the reading `u` of `s`. -/
private theorem exists_section_mfderiv_eq {s : ∀ x, V x}
    {Ds : (x : M) → TangentSpace IE x →L[ℝ] TangentSpace IV (TotalSpace.mk' F x (s x))}
    {i : Fin A.n} {y : E} (hy : y ∈ A.image i) {D : E →L[ℝ] F}
    (hD : chartTangentHom IE IV (A.chart i)
      (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V))
        (fun x ↦ TotalSpace.mk' F x (s x)) Ds y = (ContinuousLinearMap.id ℝ E).prod D) :
    ∃ t : ∀ x, V x, MDifferentiableAt IE IV (fun x ↦ TotalSpace.mk' F x (t x))
        ((A.chart i).symm y) ∧
      t ((A.chart i).symm y) = s ((A.chart i).symm y) ∧
      (∀ v : E, (mfderiv IE IV (fun x ↦ TotalSpace.mk' F x (t x)) ((A.chart i).symm y) v : E × F) =
        Ds ((A.chart i).symm y) v) ∧
      fderiv ℝ (A.coord i t) y = D := by
  have : IsManifold IV 1 (TotalSpace F V) := Bundle.TotalSpace.isManifold (IB := IE) F V
  have hem := IsManifold.chart_mem_maximalAtlas (I := IE) (n := 1) (A.center i)
  have hψm := IsManifold.chart_mem_maximalAtlas (I := IV) (n := 1)
    (⟨A.center i, 0⟩ : TotalSpace F V)
  have hyt := (A.image_subset_target_inter_preimage_baseSet i hy).1
  let G : E → F := fun z ↦ A.coord i s y + D (z - y)
  have hG : HasFDerivAt G D y := D.hasFDerivAt_const_add_comp_sub (A.coord i s y) y y
  -- Near the point with coordinate `y` the section is affine in chart `i`.
  have hx := A.symm_mem_dom hy
  have ht : MDifferentiableAt IE IV (fun x ↦ TotalSpace.mk' F x (A.chartSection i G x))
      ((A.chart i).symm y) :=
    FirstJetBundle.mdifferentiableAt_of_eventually_trivializationAt_eq_affine IE F
      (i := A.center i) (w := A.coord i s y) (A := D)
      ((FirstJetBundle.mem_baseSet_iff F V).2
        ⟨A.dom_subset_baseSet i hx, A.dom_subset_chart_source i hx⟩) (by
        filter_upwards [(A.isOpen_dom i).mem_nhds hx] with z hz
        refine (A.triv_chartSection G hz).trans ?_
        simp only [G, mfld_simps]
        rw [(A.chart i).right_inv hyt])
  have hcoord : A.coord i (A.chartSection i G) =ᶠ[𝓝 y] G := by
    filter_upwards [(A.image i).isOpen.mem_nhds hy] with z hz using A.coord_chartSection G hz
  have hval : A.chartSection i G ((A.chart i).symm y) = s ((A.chart i).symm y) :=
    A.eq_of_coord_chart_eq (A.symm_mem_dom hy) (by
      rw [(A.chart i).right_inv hyt, A.coord_chartSection G hy]; simp [G])
  refine ⟨A.chartSection i G, ht, hval, ?_, hcoord.fderiv_eq.trans hG.fderiv⟩
  set σ : M → TotalSpace F V := fun x ↦ TotalSpace.mk' F x (A.chartSection i G x)
  have hex : ((A.chart i).extend IE).symm y = (A.chart i).symm y := by simp only [mfld_simps]
  have hyt' : y ∈ ((A.chart i).extend IE).target := by simpa only [mfld_simps] using hyt
  -- The differential of `σ` has the same chart expression as `Ds`.
  have hσ : chartTangentHom IE IV (A.chart i) (chartAt (ModelProd E F)
      (⟨A.center i, 0⟩ : TotalSpace F V)) σ (fun x ↦ mfderiv IE IV σ x) y =
        (ContinuousLinearMap.id ℝ E).prod D :=
    A.chartTangentHom_mfderiv_mk hy ht (hG.congr_of_eventuallyEq hcoord)
  have hmap := chartTangentHom_congr_map (J := IE) (I := IV) (φ := A.chart i)
    (ψ := chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)) (z := y)
    (du' := fun x ↦ (tangentSpaceCast IV (σ x)
      (TotalSpace.mk' F x (s x))).toContinuousLinearMap.comp (mfderiv IE IV σ x))
    (by rw [hex]; exact congrArg (TotalSpace.mk' F ((A.chart i).symm y)) hval) rfl
  have heq := (chartTangentHom_eq_iff hem hψm hyt' (mk_extend_symm_mem_source A hy s)).1
    ((hmap.symm.trans hσ).trans hD.symm)
  rw [hex] at heq
  exact fun v ↦ DFunLike.congr_fun heq v -- `tangentSpaceCast` is the identity on `E × F`

/-- **Weak differentials of sections are almost everywhere classical.** Let `s` be a continuous
section of `V` with a weak differential `Ds`, as a map to the total space, and let `Du` be a weak
derivative of its reading in chart `i`. At almost every point `y` of the chart image there is a
section `t`, differentiable at the point `x` with coordinate `y`, with the same value at `x` as `s`,
with differential `Ds x` at `x`, and whose reading has the derivative `Du y` at `y`. -/
theorem ae_exists_section_mfderiv_eq {s : ∀ x, V x}
    (hc : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    {Ds : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ]
      TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (TotalSpace.mk' F x (s x))}
    (hDs : HasWeakMFDerivMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) Ds)
    (i : Fin A.n) {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume (A.image i) (A.coord i s) Du) :
    ∀ᵐ y ∂volume.restrict (A.image i : Set E), ∃ t : ∀ x, V x,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (t x))
        ((A.chart i).symm y) ∧
      t ((A.chart i).symm y) = s ((A.chart i).symm y) ∧
      (∀ v : E, (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (t x))
        ((A.chart i).symm y) v : E × F) = Ds ((A.chart i).symm y) v) ∧
      fderiv ℝ (A.coord i t) y = Du y := by
  filter_upwards [hDs.chartTangentHom_mk_ae A hc i hDu,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hyD hy
  exact exists_section_mfderiv_eq A hy hyD

end TauCeti
