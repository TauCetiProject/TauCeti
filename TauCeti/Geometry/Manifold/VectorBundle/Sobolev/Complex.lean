/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.FiberMap

/-!
# The complex structure of Sobolev sections of a complex vector bundle

Let `M` be a complex curve and `V → M` a complex vector bundle with finite-dimensional model fibre
`F`, with a finite bundle atlas `A`. The Sobolev space `TauCeti.SobolevSection A μ p k` of sections
of `V` is a real Banach space. Multiplication by `i` in the fibres of `V` makes it a complex vector
space, and this file constructs this complex structure as an almost complex structure
`TauCeti.SobolevSection.almostComplexStructure A μ p k` (`TauCeti.AlmostComplexStructure`).

The trivializations of a complex vector bundle are complex linear, so in every chart it acts on the
chart data by multiplication by `i` in the model fibre `F`
(`TauCeti.SobolevSection.chartValueL_complexStructureL_ae`): it is the constant fibre map
`TauCeti.SectionChartData.constMapL` of the reading `TauCeti.FiniteBundleAtlas.coord_smul`.
It is continuous, but not an isometry for the norm of the Sobolev space, which is built from real
components in a basis of `F`. When the elements of the Sobolev space have continuous
representatives, it multiplies the continuous representative by `i`
(`TauCeti.SobolevSection.toSection_complexStructureL`), so evaluation at a point turns it into
multiplication by `i` in the fibre. It commutes with lowering the exponent
(`TauCeti.SobolevSection.ofExponentLEL_complexStructureL`), so the inclusions between Sobolev
spaces of different exponents are complex linear. It does not depend on the atlas: the change of
atlas `TauCeti.SobolevSection.changeAtlas`, the identity on the underlying sections, commutes with
it (`TauCeti.SobolevSection.changeAtlas_almostComplexStructure`). So does the action of a smooth
complex linear bundle map (`TauCeti.SobolevSection.bundleMapL_almostComplexStructure`).

## Main definitions

* `TauCeti.SobolevSection.almostComplexStructure`: multiplication by `i` on Sobolev sections.

## Main results

* `TauCeti.SobolevSection.changeAtlas_almostComplexStructure`: the change of atlas is complex
  linear.
* `TauCeti.SobolevSection.bundleMapL_almostComplexStructure`: the action of a complex linear bundle
  map is complex linear.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ENNReal ContDiff

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevComplex : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace SobolevSection

/-- Multiplication by `i` on the Sobolev sections of the complex vector bundle `V`: in every chart
it multiplies the chart data by `i` (`TauCeti.SobolevSection.chartValueL_complexStructureL_ae`). -/
def complexStructureL : SobolevSection A μ p k →L[ℝ] SobolevSection A μ p k :=
  SectionChartData.constMapL μ p k (Complex.I • ContinuousLinearMap.id ℝ F)
    (fun s x ↦ Complex.I • s x) fun i s y hy ↦ by
      rw [A.sectionChartData_coord_of_mem _ hy, A.sectionChartData_coord_of_mem _ hy]
      exact A.coord_smul i Complex.I s hy

variable {A μ p k}

/-- In every chart, the chart data of `i • w` are `i` times the chart data of `w`. -/
theorem chartValueL_complexStructureL_ae (w : SobolevSection A μ p k) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (complexStructureL A μ p k w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Complex.I • A.sectionChartData.chartValueL μ p k i w y :=
  SectionChartData.chartValueL_constMapL_ae μ p k _ w i

/-- If the chart data of `w` are the readings of a section `s`, the chart data of `i • w` are the
readings of `i • s`. -/
theorem chartValueL_complexStructureL_ae_coord {w : SobolevSection A μ p k} {i : Fin A.n}
    {s : ∀ x, V x}
    (hw : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s) :
    A.sectionChartData.chartValueL μ p k i (complexStructureL A μ p k w)
      =ᵐ[μ.restrict (A.image i)] A.coord i fun x ↦ Complex.I • s x :=
  (SectionChartData.chartValueL_constMapL_ae_coord _
    (hw.trans (A.sectionChartData_coord_ae_eq μ i s).symm)).trans
    (A.sectionChartData_coord_ae_eq μ i _)

/-- Multiplying a Sobolev section twice by `i` negates it. -/
@[simp]
theorem complexStructureL_complexStructureL (w : SobolevSection A μ p k) :
    complexStructureL A μ p k (complexStructureL A μ p k w) = -w := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  filter_upwards [chartValueL_complexStructureL_ae (complexStructureL A μ p k w) i,
    chartValueL_complexStructureL_ae w i,
    Lp.coeFn_neg (A.sectionChartData.chartValueL μ p k i w)] with y h₁ h₂ h₃
  rw [h₁, h₂, Submodule.coe_neg, map_neg, h₃, Pi.neg_apply, smul_smul, Complex.I_mul_I,
    neg_one_smul]

variable (A μ p k) in
/-- **The complex structure of Sobolev sections.** Multiplication by `i` in the fibres of the
complex vector bundle `V` is an almost complex structure on the Sobolev space `W^{k,p}(Σ, V)`. -/
def almostComplexStructure : AlmostComplexStructure (SobolevSection A μ p k) where
  toLinearMap := complexStructureL A μ p k
  square_neg := LinearMap.ext fun w ↦ complexStructureL_complexStructureL w

@[simp]
theorem almostComplexStructure_apply (w : SobolevSection A μ p k) :
    almostComplexStructure A μ p k w = complexStructureL A μ p k w :=
  (rfl)

/-- The complex structure of Sobolev sections is continuous. -/
theorem continuous_almostComplexStructure : Continuous (almostComplexStructure A μ p k) :=
  (complexStructureL A μ p k).continuous

/-- **Lowering the exponent commutes with multiplication by `i`.** For `p ≤ q`, the `W^{k,p}`
copy of `i • w` is `i` times the `W^{k,p}` copy of `w`. -/
theorem ofExponentLEL_complexStructureL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : SobolevSection A μ q k) :
    A.sectionChartData.ofExponentLEL μ k hpq (complexStructureL A μ q k w) =
      complexStructureL A μ p k (A.sectionChartData.ofExponentLEL μ k hpq w) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  filter_upwards [chartValueL_complexStructureL_ae w i,
    chartValueL_complexStructureL_ae (A.sectionChartData.ofExponentLEL μ k hpq w) i] with y h₁ h₂
  rw [SectionChartData.coeFn_chartValueL_ofExponentLEL, h₁, h₂,
    SectionChartData.coeFn_chartValueL_ofExponentLEL]

/-- **The change of atlas is complex linear.** Changing the finite bundle atlas of a Sobolev
section (`TauCeti.SobolevSection.changeAtlas`) commutes with multiplication by `i`. -/
theorem changeAtlas_almostComplexStructure [IsManifold 𝓘(ℝ, ℂ) 1 M]
    {A' : FiniteBundleAtlas ℂ M F V} (h : TransfersTo A A' μ p k) (w : SobolevSection A μ p k) :
    changeAtlas h (almostComplexStructure A μ p k w) =
      almostComplexStructure A' μ p k (changeAtlas h w) := by
  rw [almostComplexStructure_apply, almostComplexStructure_apply]
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  exact changeAtlas_eq_of_ae_eq_coord h (fun i ↦ chartValueL_complexStructureL_ae_coord (hs i))
    fun i' ↦ chartValueL_complexStructureL_ae_coord (chartValueL_changeAtlas_ae h hs i')

/-- **Complex bundle maps are complex linear on Sobolev sections.** The map
`W^{k,p}(V) → W^{k,p}(W)` induced by a smooth complex bundle map `Φ`
(`TauCeti.SobolevSection.bundleMapL`) commutes with multiplication by `i`. -/
theorem bundleMapL_almostComplexStructure [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℂ G W]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
    [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet)
    {Φ : ∀ x, V x →L[ℂ] W x}
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x ((Φ x).restrictScalars ℝ))
    (w : SobolevSection A μ p k) :
    bundleMapL A h hΦ μ p k (almostComplexStructure A μ p k w) =
      almostComplexStructure (A.ofBaseSet h) μ p k (bundleMapL A h hΦ μ p k w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [almostComplexStructure_apply, almostComplexStructure_apply]
  refine eq_of_ae_eq_coord (s := fun x ↦ Complex.I • Φ x (s x)) (fun i ↦ ?_) fun i ↦
    chartValueL_complexStructureL_ae_coord (chartValueL_bundleMapL_ae_coord hs i)
  simpa using chartValueL_bundleMapL_ae_coord (h := h) (hΦ := hΦ)
    (fun j ↦ chartValueL_complexStructureL_ae_coord (hs j)) i

/-- **Multiplication by `i` on continuous representatives.** When the elements of `W^{k,p}(V)`
have continuous representatives (`TauCeti.SobolevSection.toSection`), the continuous
representative of `i • w` is `i` times that of `w`. So evaluation at a point turns the complex
structure of Sobolev sections into multiplication by `i` in the fibre. -/
theorem toSection_complexStructureL (h : HasContinuousRepresentatives A μ p k)
    (w : SobolevSection A μ p k) :
    toSection (complexStructureL A μ p k w) = fun x ↦ Complex.I • toSection w x := by
  refine (eq_toSection ?_ fun i ↦
    chartValueL_complexStructureL_ae_coord (chartValueL_ae_eq_coord_toSection h w i)).symm
  -- Continuity of `x ↦ i • s x`, read with `M` as a complex manifold, over which `V` is a complex
  -- vector bundle.
  exact contMDiff_zero_iff.1 (ContMDiff.const_smul_section (I := 𝓘(ℂ, ℂ)) (a := Complex.I)
    (contMDiff_zero_iff.2 (continuous_toSection h w)))

end SobolevSection

end TauCeti
