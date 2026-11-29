/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Antilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SMul
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart

/-!
# Sobolev `(0,1)`-forms over a complex curve

Let `M` be a boundaryless complex curve (modelled on `ℂ`) and `V → M` a complex vector bundle
with finite-dimensional fibre `F`, regarded as a real bundle. A `V`-valued one-form
`η : T_x M → V x` is a `(0,1)`-form when `η (i v) = -(i • η v)`
(`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm` for `ofComplexManifold ℂ M`). We construct
`W^{k,p}(Σ, Λ^{0,1} ⊗_ℂ V)` as a closed complemented Banach subspace of
`TauCeti.SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k` for a finite bundle atlas `A` of `V`.

Instantiating the chart-data theory of `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Antilinear`
on `(A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData` and using
`TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart` yields
`TauCeti.zeroOneSobolevSections A μ p k`, `TauCeti.zeroOnePartSobolevL`,
`TauCeti.zeroOneLowerOrdersL`, and `TauCeti.zeroOneContMDiffSMulL`.

## Main definitions

* `TauCeti.zeroOneSobolevSections`, `TauCeti.zeroOnePartSobolevL`, `TauCeti.zeroOneLowerOrdersL`,
  `TauCeti.zeroOneContMDiffSMulL`: native `(0,1)`-forms, `(0,1)`-projection, order inclusions,
  and multiplication by smooth real functions.

## Main results

* `TauCeti.FiniteBundleAtlas.complexAntilinearPartL_coordChangeL_comp`: taking the complex
  antilinear part commutes with the one-form coordinate change `η ↦ g ∘ η ∘ dτ` on overlaps.
* `TauCeti.FiniteBundleAtlas.isZeroOneForm_smul_chartSection`: a one-form read in a chart as
  antilinear maps, cut off outside the chart domain, is a `(0,1)`-form.
* `TauCeti.mem_zeroOneSobolevSections_iff`, `TauCeti.mem_zeroOneSobolevSections_iff_isZeroOneForm`,
  `TauCeti.mem_zeroOneSobolevSections_of_isZeroOneForm`,
  `TauCeti.ofContMDiffSection_mem_zeroOneSobolevSections`,
  `TauCeti.isClosed_zeroOneSobolevSections`,
  `TauCeti.zeroOneSobolevSections.instCompleteSpace`,
  `TauCeti.zeroOneSobolevSections.instNormedAddCommGroup`,
  `TauCeti.zeroOneSobolevSections.instNormedSpace`,
  `TauCeti.closedComplemented_zeroOneSobolevSections`: membership, closedness, completeness,
  normed-space structure, and complementedness.
* `TauCeti.zeroOnePartSobolevL_coe`, `TauCeti.zeroOnePartSobolevL_eq_zero_iff`,
  `TauCeti.chartValueL_zeroOnePartSobolevL_ae`,
  `TauCeti.chartValueL_zeroOnePartSobolevL_ae_coord`: properties of the `(0,1)`-projection.
* `TauCeti.zeroOneLowerOrdersL_zeroOnePartSobolevL`,
  `TauCeti.zeroOneLowerOrdersL_zero`, `TauCeti.zeroOneLowerOrdersL_zeroOneLowerOrdersL`,
  `TauCeti.zeroOneLowerOrdersL_injective`,
  `TauCeti.zeroOneContMDiffSMulL_zeroOnePartSobolevL`: order inclusions, commutation with the
  projection, and smooth real multiplication.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix C.1–C.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### Chart data of one-forms -/

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure

section TangentHomSmul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (A : FiniteBundleAtlas E M F V)

variable [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- A real multiple of the one-form that reads in chart `i` as `G`, and vanishes off the chart
domain, is a `(0,1)`-form if `G` takes complex antilinear values on the chart image. -/
theorem isZeroOneForm_smul_chartSection {i : Fin A.n} {G : E → E →L[ℝ] F}
    (hG : ∀ z ∈ A.image i, ∀ v, G z (Complex.I • v) = -(Complex.I • G z v)) (c : ℝ) (x : M) :
    (ofComplexManifold E M).IsZeroOneForm
      (c • (A.tangentHom 𝓘(ℝ, E)).chartSection i G x) := by
  set η := (A.tangentHom 𝓘(ℝ, E)).chartSection i G
  have hηx : (ofComplexManifold E M).IsZeroOneForm (η x) := by
    by_cases hx : x ∈ A.dom i
    · have hy : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
      have hη : (A.tangentHom 𝓘(ℝ, E)).coord i η (A.chart i x) = G (A.chart i x) :=
        coord_chartSection _ (by rwa [image_tangentHom])
      have h := (A.isZeroOneForm_iff_coord_tangentHom i η hy).2 fun v ↦ by
        rw [hη]; exact hG _ hy v
      rwa [(A.chart i).left_inv (A.dom_subset_chart_source i hx)] at h
    · have h0 : η x = 0 := chartSection_eq_zero fun h ↦ (hx h).elim
      rw [h0]
      exact isZeroOneForm_iff.2 fun v ↦ by simp
  refine isZeroOneForm_iff.2 fun v ↦ ?_
  simp only [smul_apply, isZeroOneForm_iff.1 hηx v, smul_neg, smul_comm c Complex.I]

end TangentHomSmul
section TangentHom

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas ℂ M F V)


variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]

/-- On the overlap of charts `i` and `i'`, the complex antilinear part commutes with the
coordinate change of one-forms: `∂bar (g ∘ L ∘ dτ) = g ∘ ∂bar L ∘ dτ`, since both the coordinate
change `g` of the complex vector bundle `V` and the derivative of the holomorphic chart transition
`τ` are complex linear. -/
theorem complexAntilinearPartL_coordChangeL_comp {i i' : Fin A.n} {y : ℂ}
    (hy : y ∈ A.overlap i i') (L : ℂ →L[ℝ] F) :
    complexAntilinearPartL (((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) :
        F →L[ℝ] F).comp (L.comp (fderiv ℝ (A.transition i i') y))) =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((complexAntilinearPartL L).comp (fderiv ℝ (A.transition i i') y)) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hτ : A.transition i i' y ∈ (A.tangentHom 𝓘(ℝ, ℂ)).image i := by
    rw [image_tangentHom]
    exact A.overlap_subset_image i' i (A.transition_mem_overlap hy)
  set θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x :=
    fun x ↦ ((A.tangentHom 𝓘(ℝ, ℂ)).triv i).symm x L
  have h₁ := A.coord_tangentHom_eq_coordChange θ hy
  have h₂ := A.coord_tangentHom_eq_coordChange
    (fun x ↦ (ofComplexManifold ℂ M).zeroOnePart (θ x)) hy
  rw [A.coord_tangentHom_zeroOnePart, A.coord_tangentHom_zeroOnePart, h₁,
    (A.tangentHom 𝓘(ℝ, ℂ)).coord_triv_symm L hτ] at h₂
  exact h₂

end TangentHom

end FiniteBundleAtlas

/-! ### The Sobolev space of `(0,1)`-forms over a boundaryless complex curve -/

section ZeroOne

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOneForm : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)

omit [FiniteDimensional ℝ F] in
variable {A} in
private theorem mem_image_of_mem_image_tangentHom {i : Fin A.n} {y : ℂ}
    (hy : y ∈ (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i) : y ∈ A.image i :=
  A.mem_image.2 ((A.tangentHom 𝓘(ℝ, ℂ)).mem_image.1 hy)

variable [∀ x, ContinuousSMul ℂ (V x)] in
omit [FiniteDimensional ℝ F] in
private theorem sectionChartData_coord_zeroOnePart
    (i : Fin (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.n)
    (θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) {y : ℂ}
    (hy : y ∈ (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i) :
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.coord i
        (fun x ↦ (ofComplexManifold ℂ M).zeroOnePart (θ x)) y =
      complexAntilinearPartL ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.coord i θ y) := by
  rw [(A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData_coord_of_mem _ hy,
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData_coord_of_mem _ hy]
  exact A.coord_tangentHom_zeroOnePart i θ y

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The `(0,1)`-forms in the Sobolev space `W^{k,p}` of `V`-valued one-forms on a complex curve,
the space `W^{k,p}(Σ, Λ^{0,1} ⊗_ℂ V)`: the elements whose chart data are complex antilinear almost
everywhere on the image of every chart (`TauCeti.mem_zeroOneSobolevSections_iff`). -/
def zeroOneSobolevSections : Submodule ℝ (SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) :=
  (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.antilinearSobolevSections μ p k

instance zeroOneSobolevSections.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (zeroOneSobolevSections A μ p k) :=
  Submodule.isTopologicalAddGroup (zeroOneSobolevSections A μ p k)

variable {A μ p k}

/-- An element of `W^{k,p}` of `V`-valued one-forms is a `(0,1)`-form exactly when its chart data
are complex antilinear almost everywhere on the image of every chart. -/
theorem mem_zeroOneSobolevSections_iff {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k} :
    w ∈ zeroOneSobolevSections A μ p k ↔
      ∀ i, ∀ᵐ y ∂μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i), ∀ v : ℂ,
        (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w y (Complex.I • v) =
          -(Complex.I • (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w y v) :=
  SectionChartData.mem_antilinearSobolevSections_iff

/-- An element of `W^{k,p}` of `V`-valued one-forms whose chart data are the readings of a
one-form `θ` is a `(0,1)`-form exactly when `θ` is a `(0,1)`-form almost everywhere in every
chart. -/
theorem mem_zeroOneSobolevSections_iff_isZeroOneForm
    {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hw : ∀ i, (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i)]
        (A.tangentHom 𝓘(ℝ, ℂ)).coord i θ) :
    w ∈ zeroOneSobolevSections A μ p k ↔
      ∀ i, ∀ᵐ y ∂μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i),
        (ofComplexManifold ℂ M).IsZeroOneForm (θ ((A.chart i).symm y)) := by
  rw [mem_zeroOneSobolevSections_iff]
  refine forall_congr' fun i ↦ Filter.eventually_congr ?_
  filter_upwards [hw i,
    ae_restrict_mem ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i).isOpen.measurableSet]
    with y h hy
  rw [h, A.isZeroOneForm_iff_coord_tangentHom i θ (mem_image_of_mem_image_tangentHom hy)]

/-- An element of `W^{k,p}` of `V`-valued one-forms whose chart data are the readings of a
`(0,1)`-form is a `(0,1)`-form. -/
theorem mem_zeroOneSobolevSections_of_isZeroOneForm
    {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hw : ∀ i, (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i)]
        (A.tangentHom 𝓘(ℝ, ℂ)).coord i θ)
    (hθ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) :
    w ∈ zeroOneSobolevSections A μ p k :=
  (mem_zeroOneSobolevSections_iff_isZeroOneForm hw).2 fun _ ↦ .of_forall fun _ ↦ hθ _

/-- **`Cᵏ` `(0,1)`-forms are Sobolev `(0,1)`-forms.** The element of `W^{k,p}` of a `Cᵏ` `V`-valued
one-form which is a `(0,1)`-form at every point is a `(0,1)`-form. -/
theorem ofContMDiffSection_mem_zeroOneSobolevSections [IsManifold 𝓘(ℝ, ℂ) k M]
    [ContMDiffVectorBundle k (ℂ →L[ℝ] F) (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) 𝓘(ℝ, ℂ)]
    {σ : Cₛ^k⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (hσ : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (σ x)) :
    SobolevSection.ofContMDiffSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k σ ∈
      zeroOneSobolevSections A μ p k :=
  mem_zeroOneSobolevSections_of_isZeroOneForm (fun i ↦
    (SobolevSection.chartValueL_ofContMDiffSection_ae
      (A.tangentHom 𝓘(ℝ, ℂ)) μ p k σ i).filter_mono
      (ae_mono (Measure.restrict_mono
        ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData_image i).le le_rfl))) hσ

/-- The `(0,1)`-forms form a closed subspace: it is the intersection of the kernels of continuous
linear maps. -/
theorem isClosed_zeroOneSobolevSections :
    IsClosed
      (zeroOneSobolevSections A μ p k : Set (SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k)) :=
  SectionChartData.isClosed_antilinearSobolevSections

/-- **Completeness.** The Sobolev `(0,1)`-forms form a Banach space. -/
instance zeroOneSobolevSections.instCompleteSpace :
    CompleteSpace (zeroOneSobolevSections A μ p k) :=
  SectionChartData.antilinearSobolevSections.instCompleteSpace

/-- The Sobolev `(0,1)`-forms are a normed group, with the norm of `W^{k,p}` of one-forms. This is
`Submodule.normedAddCommGroup`, given directly: nested instance search for it, for instance below
the operator norm of a functional, fails to unfold `SobolevSection`. -/
instance zeroOneSobolevSections.instNormedAddCommGroup :
    NormedAddCommGroup (zeroOneSobolevSections A μ p k) :=
  Submodule.normedAddCommGroup _

/-- The Sobolev `(0,1)`-forms are a real normed space, given directly for the same reason. -/
instance zeroOneSobolevSections.instNormedSpace :
    NormedSpace ℝ (zeroOneSobolevSections A μ p k) :=
  Submodule.normedSpace _

/-! ### The `(0,1)`-projection -/

variable (A μ p k) in
/-- **The `(0,1)`-projection.** The continuous projection of `W^{k,p}` of `V`-valued one-forms onto
the `(0,1)`-forms, applying `η ↦ ½ (η + i • η ∘ i)` to the chart data. It lifts the pointwise
`(0,1)`-projection `TauCeti.SmoothAlmostComplexStructure.zeroOnePart`
(`TauCeti.chartValueL_zeroOnePartSobolevL_ae_coord`) and fixes the `(0,1)`-forms
(`TauCeti.zeroOnePartSobolevL_coe`). -/
def zeroOnePartSobolevL :
    SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k →L[ℝ] zeroOneSobolevSections A μ p k :=
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.antilinearPartSobolevL μ p k
    (fun θ x ↦ (ofComplexManifold ℂ M).zeroOnePart (θ x))
    (fun i θ _ hy ↦ sectionChartData_coord_zeroOnePart A i θ hy)

/-- The components of the `(0,1)`-projection of `w` are those of `w` transformed by the matrix of
the complex antilinear part `ContinuousLinearMap.complexAntilinearPartL` of the model fibre. -/
@[simp]
theorem coe_coe_zeroOnePartSobolevL (w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) :
    ((zeroOnePartSobolevL A μ p k w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) :
        (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.SobolevData μ p k) =
      (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.constMapData μ p k complexAntilinearPartL w :=
  SectionChartData.coe_coe_antilinearPartSobolevL _ _ w

/-- The chart data of the `(0,1)`-projection of `w` are the `(0,1)`-projections
`η ↦ ½ (η + i • η ∘ i)` of the chart data of `w`. -/
theorem chartValueL_zeroOnePartSobolevL_ae (w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k)
    (i : Fin A.n) :
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i (zeroOnePartSobolevL A μ p k w)
      =ᵐ[μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i)] fun y ↦
        complexAntilinearPartL ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w y) :=
  SectionChartData.chartValueL_antilinearPartSobolevL_ae _ _ w i

/-- The chart data of the zero `(0,1)`-form vanish almost everywhere on the chart image. -/
theorem chartValueL_zero_zeroOneSobolevSections_ae (i : Fin A.n) :
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i
        (((0 : zeroOneSobolevSections A μ p k) :
            SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) :
          (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] 0 := by
  simp only [ZeroMemClass.coe_zero, map_zero]
  exact (FiniteBundleAtlas.ae_image_tangentHom_iff A μ i).1
    (Lp.coeFn_zero (ℂ →L[ℝ] F) p
      (μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i : Set ℂ)))

/-- The `(0,1)`-projection of `w` vanishes exactly when the chart data of `w` are complex linear
almost everywhere on the image of every chart. -/
theorem zeroOnePartSobolevL_eq_zero_iff {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k} :
    zeroOnePartSobolevL A μ p k w = 0 ↔
      ∀ i, ∀ᵐ y ∂μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i), ∀ v : ℂ,
        (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w y (Complex.I • v) =
          Complex.I • (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w y v :=
  SectionChartData.antilinearPartSobolevL_eq_zero_iff _ _

variable [∀ x, ContinuousSMul ℂ (V x)] in
/-- **Lifting the pointwise projection.** If the chart data of `w` in chart `i` are the readings of
a one-form `θ`, the chart data of its `(0,1)`-projection in chart `i` are the readings of the
`(0,1)`-part of `θ`. -/
theorem chartValueL_zeroOnePartSobolevL_ae_coord
    {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} {i : Fin A.n}
    (hw : (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i)]
        (A.tangentHom 𝓘(ℝ, ℂ)).coord i θ) :
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.chartValueL μ p k i (zeroOnePartSobolevL A μ p k w)
      =ᵐ[μ.restrict ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.image i)]
        (A.tangentHom 𝓘(ℝ, ℂ)).coord i fun x ↦ (ofComplexManifold ℂ M).zeroOnePart (θ x) := by
  have hcoord := (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData_coord_ae_eq μ i
  exact (SectionChartData.chartValueL_antilinearPartSobolevL_ae_coord _ _
    (hw.trans (hcoord θ).symm)).trans (hcoord _)

/-- The `(0,1)`-projection fixes the `(0,1)`-forms. -/
@[simp]
theorem zeroOnePartSobolevL_coe (w : zeroOneSobolevSections A μ p k) :
    zeroOnePartSobolevL A μ p k w = w :=
  SectionChartData.antilinearPartSobolevL_coe _ _ w

/-- An element of `W^{k,p}` of `V`-valued one-forms is fixed by the `(0,1)`-projection exactly when
it is a `(0,1)`-form. -/
@[simp]
theorem coe_zeroOnePartSobolevL_eq_self_iff {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k} :
    (zeroOnePartSobolevL A μ p k w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) = w ↔
      w ∈ zeroOneSobolevSections A μ p k :=
  SectionChartData.coe_antilinearPartSobolevL_eq_self_iff _ _

/-- The `(0,1)`-projection is onto the `(0,1)`-forms. -/
theorem zeroOnePartSobolevL_surjective : Function.Surjective (zeroOnePartSobolevL A μ p k) :=
  SectionChartData.antilinearPartSobolevL_surjective _ _

/-- **Complemented.** The `(0,1)`-forms are a complemented subspace of `W^{k,p}` of `V`-valued
one-forms, with the `(0,1)`-projection as a continuous projection onto it. -/
theorem closedComplemented_zeroOneSobolevSections :
    (zeroOneSobolevSections A μ p k).ClosedComplemented :=
  ⟨zeroOnePartSobolevL A μ p k, zeroOnePartSobolevL_coe⟩

/-! ### Lowering the order -/

/-- Forgetting derivatives preserves the native `(0,1)` condition. -/
theorem lowerOrdersL_mem_zeroOneSobolevSections (d : ℕ)
    {w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p (k + d)}
    (hw : w ∈ zeroOneSobolevSections A μ p (k + d)) :
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.lowerOrdersL μ p k d w ∈
      zeroOneSobolevSections A μ p k :=
  SectionChartData.lowerOrdersL_mem_antilinearSobolevSections d hw

variable (A μ p k) in
/-- The continuous inclusion of native `(0,1)`-forms from order `k + d` to order `k`. -/
def zeroOneLowerOrdersL (d : ℕ) :
    zeroOneSobolevSections A μ p (k + d) →L[ℝ] zeroOneSobolevSections A μ p k :=
  (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.antilinearLowerOrdersL μ p k d

/-- As a function, the native order inclusion is the restriction of the canonical order map. -/
theorem coeFn_zeroOneLowerOrdersL_eq_codRestrict (d : ℕ) :
    ⇑(zeroOneLowerOrdersL A μ p k d) =
      Set.codRestrict
        (⇑((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.lowerOrdersL μ p k d) ∘
          ⇑(zeroOneSobolevSections A μ p (k + d)).subtypeL)
        (zeroOneSobolevSections A μ p k)
        (fun w ↦ lowerOrdersL_mem_zeroOneSobolevSections d w.property) :=
  funext fun w ↦ Subtype.ext (SectionChartData.coe_antilinearLowerOrdersL d w)

/-- The inclusion acts by the canonical order inclusion on the underlying one-form. -/
@[simp]
theorem coe_zeroOneLowerOrdersL (d : ℕ) (w : zeroOneSobolevSections A μ p (k + d)) :
    (zeroOneLowerOrdersL A μ p k d w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) =
      (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.lowerOrdersL μ p k d w :=
  SectionChartData.coe_antilinearLowerOrdersL d w

/-- Forgetting zero derivatives is the identity. -/
@[simp]
theorem zeroOneLowerOrdersL_zero (w : zeroOneSobolevSections A μ p k) :
    zeroOneLowerOrdersL A μ p k 0 w = w :=
  SectionChartData.antilinearLowerOrdersL_zero w

omit k in
/-- Coercion to one-forms commutes with equality transport of the Sobolev order. -/
@[simp]
theorem coe_zeroOneSobolevSections_eqRec {a b : ℕ} (h : a = b)
    (w : zeroOneSobolevSections A μ p a) :
    ((h ▸ w : zeroOneSobolevSections A μ p b) : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p b) =
      h ▸ (w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p a) :=
  SectionChartData.coe_antilinearSobolevSections_eqRec h w

/-- Native order inclusions compose, with the source order reassociated by `Nat.add_assoc`. -/
@[simp]
theorem zeroOneLowerOrdersL_zeroOneLowerOrdersL (d e : ℕ)
    (w : zeroOneSobolevSections A μ p ((k + d) + e)) :
    zeroOneLowerOrdersL A μ p k d (zeroOneLowerOrdersL A μ p (k + d) e w) =
      zeroOneLowerOrdersL A μ p k (d + e) ((Nat.add_assoc k d e) ▸ w) :=
  SectionChartData.antilinearLowerOrdersL_antilinearLowerOrdersL d e w

/-- Forgetting `d + 1` derivatives first forgets the highest derivative. -/
theorem zeroOneLowerOrdersL_succ (d : ℕ) :
    zeroOneLowerOrdersL A μ p k (d + 1) =
      (zeroOneLowerOrdersL A μ p k d).comp (zeroOneLowerOrdersL A μ p (k + d) 1) :=
  SectionChartData.antilinearLowerOrdersL_succ d

/-- The native order inclusion is injective. -/
theorem zeroOneLowerOrdersL_injective (d : ℕ) :
    Function.Injective (zeroOneLowerOrdersL A μ p k d) :=
  SectionChartData.antilinearLowerOrdersL_injective d

/-- The native `(0,1)` projection commutes with forgetting derivatives. -/
theorem zeroOneLowerOrdersL_zeroOnePartSobolevL (d : ℕ)
    (w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p (k + d)) :
    zeroOneLowerOrdersL A μ p k d (zeroOnePartSobolevL A μ p (k + d) w) =
      zeroOnePartSobolevL A μ p k
        ((A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.lowerOrdersL μ p k d w) :=
  SectionChartData.antilinearLowerOrdersL_antilinearPartSobolevL d _ _ w

/-! ### Multiplication by smooth real functions -/

section SMul

variable {φ ψ : M → ℝ}

variable (A μ p k) in
/-- Multiplication by a smooth real function `φ : M → ℝ` on the Sobolev `(0,1)`-forms
`zeroOneSobolevSections A μ p k`. -/
def zeroOneContMDiffSMulL (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ) :
    zeroOneSobolevSections A μ p k →L[ℝ] zeroOneSobolevSections A μ p k :=
  (SobolevSection.contMDiffSMulL (A.tangentHom 𝓘(ℝ, ℂ)) μ p k hφ).restrict fun _ ↦
    (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.mem_antilinearSobolevSections_of_chartValueL_ae_smul
      (SobolevSection.chartValueL_contMDiffSMulL_ae hφ)

@[simp]
theorem coe_zeroOneContMDiffSMulL (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (w : zeroOneSobolevSections A μ p k) :
    (zeroOneContMDiffSMulL A μ p k hφ w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) =
      SobolevSection.contMDiffSMulL (A.tangentHom 𝓘(ℝ, ℂ)) μ p k hφ w :=
  ContinuousLinearMap.coe_restrict_apply _ w

@[simp]
theorem zeroOneContMDiffSMulL_const (c : ℝ) :
    zeroOneContMDiffSMulL A μ p k (contMDiff_const (c := c)) = c • ContinuousLinearMap.id ℝ _ := by
  ext1 w
  apply Subtype.ext
  simp

theorem zeroOneContMDiffSMulL_add (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ψ) :
    zeroOneContMDiffSMulL A μ p k (hφ.add hψ) =
      zeroOneContMDiffSMulL A μ p k hφ + zeroOneContMDiffSMulL A μ p k hψ := by
  ext1 w
  apply Subtype.ext
  simp [SobolevSection.contMDiffSMulL_add hφ hψ]

theorem zeroOneContMDiffSMulL_mul (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ψ) :
    zeroOneContMDiffSMulL A μ p k (hφ.mul hψ) =
      (zeroOneContMDiffSMulL A μ p k hφ).comp (zeroOneContMDiffSMulL A μ p k hψ) := by
  ext1 w
  apply Subtype.ext
  simp [SobolevSection.contMDiffSMulL_mul hφ hψ]

/-- Smooth real multiplication commutes with forgetting derivatives on `(0,1)`-forms. -/
theorem zeroOneLowerOrdersL_zeroOneContMDiffSMulL (d : ℕ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (w : zeroOneSobolevSections A μ p (k + d)) :
    zeroOneLowerOrdersL A μ p k d (zeroOneContMDiffSMulL A μ p (k + d) hφ w) =
      zeroOneContMDiffSMulL A μ p k hφ (zeroOneLowerOrdersL A μ p k d w) :=
  SectionChartData.antilinearLowerOrdersL_restrict d
    (fun m ↦ SobolevSection.contMDiffSMulL (A.tangentHom 𝓘(ℝ, ℂ)) μ p m hφ)
    (fun _ _ ↦
      (A.tangentHom 𝓘(ℝ, ℂ)).sectionChartData.mem_antilinearSobolevSections_of_chartValueL_ae_smul
        (SobolevSection.chartValueL_contMDiffSMulL_ae hφ))
    (fun _ ↦ SobolevSection.lowerOrderL_contMDiffSMulL hφ) w

/-- Smooth real multiplication commutes with the `(0,1)`-projection. -/
theorem zeroOneContMDiffSMulL_zeroOnePartSobolevL (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (w : SobolevSection (A.tangentHom 𝓘(ℝ, ℂ)) μ p k) :
    zeroOneContMDiffSMulL A μ p k hφ (zeroOnePartSobolevL A μ p k w) =
      zeroOnePartSobolevL A μ p k
        (SobolevSection.contMDiffSMulL (A.tangentHom 𝓘(ℝ, ℂ)) μ p k hφ w) :=
  SectionChartData.restrict_antilinearPartSobolevL_of_chartValueL_ae_smul
    (SobolevSection.chartValueL_contMDiffSMulL_ae hφ) _ _ w

end SMul

end ZeroOne

end TauCeti
