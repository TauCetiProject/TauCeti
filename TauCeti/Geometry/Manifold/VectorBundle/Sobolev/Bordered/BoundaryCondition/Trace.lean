/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Trace.FlatSegment
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.BoundaryCondition

/-!
# Trace boundary conditions on bordered Sobolev sections

For a section in `W^{1,p}` over a surface with boundary, a chart reading can be restricted
to a half-disc around a boundary point and transported to the model half-disc. Applying
a real linear functional of the model fibre and taking the flat boundary trace gives
a continuous linear map to `L^p` of the flat segment, for every finite `p ≥ 1`.

An atlas whose bundle frames describe the boundary conditions by fixed real subspaces
`L i` has a closed domain of sections with trace in those subspaces. In each chart,
the trace maps of all real functionals annihilating `L i` vanish on every admissible
half-disc. This is the planar condition `TauCeti.HasRealAxisTraceIn` applied
to the chart readings. For continuous representatives it is exactly the pointwise
boundary condition in each chart.

## Main definitions

* `TauCeti.BorderedSobolevSection.halfDiscChartTraceL`: the bounded scalar chart trace.
* `TauCeti.BorderedSobolevSection.withBoundaryTraceIn`: the closed real trace domain.

## Main results

* `TauCeti.BorderedSobolevSection.mem_withBoundaryTraceIn_iff_hasRealAxisTraceIn`: equivalence
  with the planar trace condition.
* `TauCeti.BorderedSobolevSection.mem_withBoundaryTraceIn_iff_of_continuousRepresentative`:
  agreement with pointwise boundary values of continuous representatives.
* `TauCeti.BorderedSobolevSection.withBoundaryTraceIn_eq_withBoundaryIn`: agreement with the
  pointwise Sobolev domain for a boundary-adapted atlas and finite `p > 2`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 and Appendix C.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.BorderedSobolevSection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

section ChartData

variable {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData ℂ F S)

/-- Applying a model-fibre functional to the order-one data in a chart. -/
private def chartFunctionalL (i : Fin C.n) (ℓ : F →L[ℝ] ℝ) :
    C.SobolevData volume p 1 →L[ℝ] Wkp volume (C.image i) p 1 :=
  ∑ j, ℓ (finBasis ℝ F j) •
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (finrank ℝ F) ↦ Wkp volume (C.image i) p 1) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun a : Fin C.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp volume (C.image a) p 1) i))

private theorem value_chartFunctionalL_ae (i : Fin C.n) (ℓ : F →L[ℝ] ℝ)
    (w : C.SobolevData volume p 1) :
    W1p.value (chartFunctionalL C i ℓ w) =ᵐ[volume.restrict (C.image i : Set ℂ)]
      fun z ↦ ℓ (C.chartValueL volume p 1 i w z) := by
  have h : chartFunctionalL C i ℓ w = ∑ j, ℓ (finBasis ℝ F j) • w i j := by
    simp only [chartFunctionalL, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h, ← Wkp.value_one]
  filter_upwards [Wkp.value_finsetSum_ae (mu := volume) 1 Finset.univ
      (fun j ↦ ℓ (finBasis ℝ F j) • w i j),
    C.chartValueL_apply_ae volume p 1 i w,
    ae_all_iff.2 fun j ↦ Wkp.value_smul_ae (mu := volume) 1 (ℓ (finBasis ℝ F j)) (w i j)]
    with z hz hv hsmul
  rw [hz, hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul j, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end ChartData

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
private theorem upperHalfDisc_le_halfImage (i : Fin A.n) {x : ℂ} {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) :
    upperHalfDisc x r ≤ A.halfImage i :=
  fun _ hz ↦ A.mem_halfImage.2 ⟨(A.mem_halfClosedImage.1
    (hxr (coe_upperHalfDisc_subset_closedBall_inter x r hz))).1,
    (Opens.mem_upperHalf.1 hz).2⟩

/-- The reading of a Sobolev section on a half-disc within one chart, after acting on its value
by a model-fibre functional and transporting it to the model half-disc. -/
def halfDiscChartFunctionalL (i : Fin A.n) {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) (ℓ : F →L[ℝ] ℝ) :
    BorderedSobolevSection A p 1 →L[ℝ] W1p volume (halfDisc r) p :=
  (W1p.compAffineIsometryEquivL (halfDiscChart x).symm (halfDiscChart_symm_preimage hx r)).comp
    ((Wkp.restrictL (upperHalfDisc_le_halfImage A i hxr) 1).comp
      ((chartFunctionalL A.halfSectionChartData i ℓ).comp
        (A.halfSectionChartData.sobolevSections volume p 1).subtypeL))

/-- Transport and restriction give exactly the scalar chart reading on the model half-disc. -/
theorem value_halfDiscChartFunctionalL_ae (i : Fin A.n) {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) (ℓ : F →L[ℝ] ℝ)
    (w : BorderedSobolevSection A p 1) :
    W1p.value (halfDiscChartFunctionalL A i hx hxr ℓ w) =ᵐ[
      volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun y ↦ ℓ (A.halfSectionChartData.chartValueL volume p 1 i w ((halfDiscChart x).symm y)) := by
  let hsub := upperHalfDisc_le_halfImage A i hxr
  let u : Wkp volume (A.halfImage i) p 1 := chartFunctionalL A.halfSectionChartData i ℓ w.val
  have hres : W1p.value (Wkp.restrictL hsub 1 u) =ᵐ[volume.restrict (upperHalfDisc x r)]
      W1p.value u := by
    rw [← Wkp.value_one (Wkp.restrictL hsub 1 u), ← Wkp.value_one u]
    exact Wkp.value_restrictL_ae hsub 1 u
  exact (W1p.value_compAffineIsometryEquivL_ae (halfDiscChart x).symm
    (halfDiscChart_symm_preimage hx r) (Wkp.restrictL hsub 1 u)).trans
    (ae_eq_comp_halfDiscChart_symm hx (r := r) subset_rfl (hres.trans
      (ae_restrict_of_ae_restrict_of_subset hsub
        (value_chartFunctionalL_ae A.halfSectionChartData i ℓ w.val))))

/-- The bounded trace of the scalar reading of a bordered Sobolev section, on the flat segment
of the model half-disc around a point on the real axis of one chart. -/
def halfDiscChartTraceL (hp : p ≠ ⊤) (i : Fin A.n) {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) (ℓ : F →L[ℝ] ℝ) :
    BorderedSobolevSection A p 1 →L[ℝ] Lp ℝ p
      (((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (halfDisc r : Set (WithLp 2 (ℝ × ℝ))))).restrict (halfDiscFlatSegment r)) :=
  (W1p.halfDiscFlatTrace hp r).comp (halfDiscChartFunctionalL A i hx hxr ℓ)

/-- Computing the scalar chart trace amounts to applying the model half-disc trace to the
restricted chart functional. -/
theorem halfDiscChartTraceL_apply (hp : p ≠ ⊤) (i : Fin A.n) {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) (ℓ : F →L[ℝ] ℝ)
    (w : BorderedSobolevSection A p 1) :
    halfDiscChartTraceL A hp i hx hxr ℓ w =
      W1p.halfDiscFlatTrace hp r (halfDiscChartFunctionalL A i hx hxr ℓ w) :=
  (rfl)

/-- The real subspace of order-one Sobolev sections whose trace in each chart lies in the
specified closed subspace of the model fibre. -/
def withBoundaryTraceIn (hp : p ≠ ⊤) (L : Fin A.n → ClosedSubmodule ℝ F) :
    Submodule ℝ (BorderedSobolevSection A p 1) :=
  ⨅ i, ⨅ (ℓ : F →L[ℝ] ℝ) (_ : ∀ v ∈ L i, ℓ v = 0),
    ⨅ (x : ℂ) (hx : x.im = 0) (r : ℝ) (_ : 0 < r)
      (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i),
      (halfDiscChartTraceL A hp i hx hxr ℓ).ker

/-- Membership in the chart trace domain is vanishing of the scalar traces of all
functionals annihilating the prescribed subspace. -/
@[simp]
theorem mem_withBoundaryTraceIn_iff {hp : p ≠ ⊤} {L : Fin A.n → ClosedSubmodule ℝ F}
    {w : BorderedSobolevSection A p 1} :
    w ∈ withBoundaryTraceIn A hp L ↔
      ∀ i (ℓ : F →L[ℝ] ℝ), (∀ v ∈ L i, ℓ v = 0) →
        ∀ (x : ℂ) (hx : x.im = 0) (r : ℝ), 0 < r →
          ∀ (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i),
            halfDiscChartTraceL A hp i hx hxr ℓ w = 0 := by
  simp only [withBoundaryTraceIn, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- The atlas-local trace domain is closed in the order-one bordered Sobolev space. -/
theorem isClosed_withBoundaryTraceIn (hp : p ≠ ⊤) (L : Fin A.n → ClosedSubmodule ℝ F) :
    IsClosed (withBoundaryTraceIn A hp L : Set (BorderedSobolevSection A p 1)) := by
  simp only [withBoundaryTraceIn, Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ isClosed_iInter fun r ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun hxr ↦
        (halfDiscChartTraceL A hp i (x := x) hx (r := r) hxr ℓ).isClosed_ker

/-- The trace domain of a complete bordered Sobolev space is complete. -/
instance instCompleteSpaceWithBoundaryTraceIn [CompleteSpace (BorderedSobolevSection A p 1)]
    (hp : p ≠ ⊤) (L : Fin A.n → ClosedSubmodule ℝ F) :
    CompleteSpace (withBoundaryTraceIn A hp L) :=
  (isClosed_withBoundaryTraceIn A hp L).completeSpace_coe

/-- The chart trace is the planar real-axis trace condition for the chart readings of the
Sobolev section, including at exponents for which the section need not be continuous. -/
theorem mem_withBoundaryTraceIn_iff_hasRealAxisTraceIn (hp : p ≠ ⊤)
    (L : Fin A.n → ClosedSubmodule ℝ F) (w : BorderedSobolevSection A p 1) :
    w ∈ withBoundaryTraceIn A hp L ↔
      ∀ i, HasRealAxisTraceIn hp (A.halfClosedImage i) (L i)
        (A.halfSectionChartData.chartValueL volume p 1 i w) := by
  rw [mem_withBoundaryTraceIn_iff]
  simp only [hasRealAxisTraceIn_def]
  constructor
  · intro h i ℓ hℓ
    rw [hasZeroRealAxisTrace_def]
    intro x hx r hr hxr
    refine ⟨halfDiscChartFunctionalL A i hx hxr ℓ w, ?_,
      value_halfDiscChartFunctionalL_ae A i hx hxr ℓ w⟩
    apply (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_halfDiscFlatTrace_eq_zero hp).2
    simpa only [halfDiscChartTraceL_apply] using h i ℓ hℓ x hx r hr hxr
  · intro h i ℓ hℓ x hx r hr hxr
    rw [halfDiscChartTraceL_apply]
    exact (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_halfDiscFlatTrace_eq_zero hp).1 <|
      (h i ℓ hℓ).mem_of_value_ae_eq hx hr hxr (value_halfDiscChartFunctionalL_ae A i hx hxr ℓ w)

/-- For a continuous representative, the order-one trace boundary condition is exactly its
pointwise boundary condition in each chart. -/
theorem mem_withBoundaryTraceIn_iff_of_continuousRepresentative (hp : p ≠ ⊤)
    (L : Fin A.n → ClosedSubmodule ℝ F) (w : BorderedSobolevSection A p 1) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    w ∈ withBoundaryTraceIn A hp L ↔
      ∀ i z, z ∈ A.halfClosedImage i → z.im = 0 → A.halfCoord i s z ∈ L i := by
  rw [mem_withBoundaryTraceIn_iff_hasRealAxisTraceIn]
  refine forall_congr' fun i ↦ ?_
  have hAE := (hw i).filter_mono (ae_mono (Measure.restrict_mono_ae
    (A.halfClosedImage_ae_le_halfImage i)))
  have h := memWkpLoc_halfCoord w hw i
  have hc := A.continuousOn_halfCoord hs i
  rw [A.halfClosedImage_eq_inter i] at h hAE hc ⊢
  exact ⟨fun ht z hz hzi ↦
    (h.hasRealAxisTraceIn_iff_of_continuousOn hc (Filter.EventuallyEq.rfl)).1
      (ht.congr_ae hAE) z hz.1 hzi,
    fun ht ↦ ((h.hasRealAxisTraceIn_iff_of_continuousOn hc (Filter.EventuallyEq.rfl)).2
      fun z hz hzi ↦ ht z ⟨hz, hzi.ge⟩ hzi).congr_ae hAE.symm⟩

/-- The trace of a scalar chart reading agrees with the restriction of a continuous
representative to the flat segment of the model half-disc. -/
theorem halfDiscChartTraceL_ae_eq_of_continuousRepresentative
    (hp : p ≠ ⊤) (i : Fin A.n) {x : ℂ} (hx : x.im = 0) {r : ℝ}
    (hxr : closedBall x r ∩ {z | 0 ≤ z.im} ⊆ A.halfClosedImage i) (ℓ : F →L[ℝ] ℝ)
    (w : BorderedSobolevSection A p 1) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    halfDiscChartTraceL A hp i hx hxr ℓ w =ᵐ[
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (halfDiscFlatSegment r)]
      fun y ↦ ℓ (A.halfCoord i s ((halfDiscChart x).symm y)) := by
  have hs' := (ℓ.continuous.comp_continuousOn (A.continuousOn_halfCoord hs i)).comp
    (halfDiscChart x).symm.continuous.continuousOn
    (halfDiscChart_symm_mapsTo_closure hx |>.mono_right hxr)
  rw [halfDiscChartTraceL_apply]
  exact W1p.halfDiscFlatTrace_ae_eq_of_continuousOn hp hs'
    ((value_halfDiscChartFunctionalL_ae A i hx hxr ℓ w).trans
      (ae_eq_comp_halfDiscChart_symm hx (upperHalfDisc_le_halfImage A i hxr) (hw.fun_comp ℓ)))

/-- A `C¹` section satisfies the atlas-local trace condition exactly when it satisfies the
pointwise condition in the chosen chart frames. -/
theorem ofContMDiffSection_mem_withBoundaryTraceIn_iff
    [IsManifold closedUpperHalfPlaneModel (1 : ℕ) M]
    [ContMDiffVectorBundle (1 : ℕ) F V closedUpperHalfPlaneModel]
    (hp : p ≠ ⊤) (L : Fin A.n → ClosedSubmodule ℝ F)
    (s : Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    ofContMDiffSection A p 1 s ∈ withBoundaryTraceIn A hp L ↔
      ∀ i z, z ∈ A.halfClosedImage i → z.im = 0 → A.halfCoord i s z ∈ L i :=
  mem_withBoundaryTraceIn_iff_of_continuousRepresentative A hp L _
    s.contMDiff.continuous (chartValueL_ofContMDiffSection_ae A p 1 s)

section BoundaryFrame

variable [IsManifold closedUpperHalfPlaneModel 1 M]

/-- If the bundle frames of the atlas identify a family of boundary subspaces with the
prescribed model subspaces, the trace condition for a continuous representative is the
pointwise condition in the bundle. -/
theorem mem_withBoundaryTraceIn_iff_of_boundaryFrame (hp : p ≠ ⊤)
    (L : Fin A.n → ClosedSubmodule ℝ F) (K : ∀ x, Submodule ℝ (V x))
    (hL : ∀ i x, x ∈ A.dom i → x ∉ borderedInterior M →
      ∀ v : V x, (A.triv i ⟨x, v⟩).2 ∈ L i ↔ v ∈ K x)
    (w : BorderedSobolevSection A p 1) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    w ∈ withBoundaryTraceIn A hp L ↔ ∀ x ∉ borderedInterior M, s x ∈ K x := by
  rw [mem_withBoundaryTraceIn_iff_of_continuousRepresentative A hp L w hs hw]
  have hboundary (i : Fin A.n) (x : M) (hx : x ∈ A.dom i) :
      (A.chart i x : ℂ).im = 0 ↔ x ∉ borderedInterior M :=
    im_eq_zero_iff_notMem_borderedInterior (IsManifold.chart_mem_maximalAtlas _)
      (A.dom_subset_chart_source i hx)
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := A.exists_mem_dom x
    have hm : (A.chart i x : ℂ) ∈ A.halfClosedImage i :=
      A.coe_mem_halfClosedImage.2 (A.mem_image.2 ⟨x, hi, rfl⟩)
    exact (hL i x hi hx (s x)).1 <|
      (A.halfCoord_coe_chart s hi) ▸ h i _ hm ((hboundary i x hi).2 hx)
  · intro h i z hz hz0
    rw [A.halfClosedImage_eq_image_val i] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    rw [A.halfCoord_coe_chart s hx]
    exact (hL i x hx ((hboundary i x hx).1 hz0) (s x)).2 (h x ((hboundary i x hx).1 hz0))

/-- For finite `p > 2`, the trace domain in a boundary-adapted atlas is the existing
pointwise boundary subspace defined by the Morrey representative. -/
theorem withBoundaryTraceIn_eq_withBoundaryIn (hp : p ≠ ⊤) (hp₂ : 2 < p)
    (L : Fin A.n → ClosedSubmodule ℝ F) (K : ∀ x, Submodule ℝ (V x))
    (hL : ∀ i x, x ∈ A.dom i → x ∉ borderedInterior M →
      ∀ v : V x, (A.triv i ⟨x, v⟩).2 ∈ L i ↔ v ∈ K x) :
    withBoundaryTraceIn A hp L = withBoundaryIn A hp₂ K := by
  ext w
  rw [mem_withBoundaryIn_iff]
  exact mem_withBoundaryTraceIn_iff_of_boundaryFrame A hp L K hL w
    (continuous_toSection hp₂ w) (chartValueL_ae_eq_halfCoord_toSection hp₂ w)

end BoundaryFrame

end TauCeti.BorderedSobolevSection
