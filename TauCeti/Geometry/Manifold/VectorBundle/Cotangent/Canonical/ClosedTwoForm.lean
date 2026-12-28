/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical.ClosedTwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ModelSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange


/-!
# Closed canonical forms on a complex surface

Holomorphic sections of the existing canonical bundle correspond to closed real
J-anti-invariant two-forms on the same manifold. The comparison uses native charts
and intertwines biholomorphic pullback; flat examples check the sign and closedness.
-/


public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CanonicalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

attribute [local instance] canonicalVectorBundle_real

/-- The actual inverse native chart on its open target. -/
@[expose]
def canonicalChartInverse (x₀ : M) : extChartTargetOpens 𝓘(ℂ, E) x₀ → M :=
  fun z ↦ ((extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm z : M)

/-- The native chart inverse is holomorphic on its actual open domain. -/
theorem contMDiff_canonicalChartInverse_complex (x₀ : M) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (canonicalChartInverse (E := E) x₀) :=
  contMDiff_subtypeVal.comp (extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm.contMDiff

/-- The same native chart inverse is smooth over the underlying real manifold. -/
theorem contMDiff_canonicalChartInverse_real (x₀ : M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (canonicalChartInverse (E := E) x₀) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_canonicalChartInverse_complex (E := E) x₀).restrictScalars ℝ

/-- The inverse native chart is the restriction of the actual ambient inverse chart. -/
theorem canonicalChartInverse_eq (x₀ : M) :
    canonicalChartInverse (E := E) x₀ = (extChartAt 𝓘(ℂ, E) x₀).symm ∘
      (Subtype.val : extChartTargetOpens 𝓘(ℂ, E) x₀ → E) := by
  funext z
  exact coe_extChartAtDiffeomorph_symm_apply (n := ∞) x₀ z

/-- The inverse chart takes values in the source of the same original chart. -/
theorem canonicalChartInverse_mem_source (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    canonicalChartInverse (E := E) x₀ z ∈ (chartAt E x₀).source := by
  simpa only [canonicalChartInverse, mem_chartSourceOpens] using
    ((extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm z).property

/-- The actual native chart and its inverse agree on the original open target. -/
theorem extChartAt_canonicalChartInverse (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    extChartAt 𝓘(ℂ, E) x₀ (canonicalChartInverse (E := E) x₀ z) = z := by
  rw [canonicalChartInverse_eq]
  exact (extChartAt 𝓘(ℂ, E) x₀).right_inv (mem_extChartTargetOpens.1 z.property)

/-- The actual complex derivative of the native inverse chart is the inverse original
canonical tangent trivialization. -/
theorem mfderiv_canonicalChartInverse_complex (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (canonicalChartInverse (E := E) x₀) z =
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ
        (canonicalChartInverse (E := E) x₀ z) := by
  rw [TangentBundle.symmL_trivializationAt (canonicalChartInverse_mem_source x₀ z),
    extChartAt_canonicalChartInverse]
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [canonicalChartInverse_eq]
  ext v
  exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply v

/-- The real derivative of the same inverse native chart is the inverse original real
tangent trivialization on the same vectors. -/
theorem mfderiv_canonicalChartInverse_real_apply (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x₀) z v =
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        (canonicalChartInverse (E := E) x₀ z) v := by
  have hf := ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)) z
  have h := congrArg (fun L : E →L[ℂ] E ↦ L v) (mfderiv_canonicalChartInverse_complex x₀ z)
  exact (hf.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).trans
    (h.trans (symmL_tangent_real_eq_complex (canonicalChartInverse_mem_source x₀ z) v).symm)

/-- Native chart pullback of a smooth form in the original canonical top degree. -/
@[expose]
def canonicalChartTopForm
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)) (x₀ : M) :
    SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ (Module.finrank ℂ E) :=
  SmoothForm.mpullback (canonicalChartInverse (E := E) x₀)
    (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω

/-- Evaluation of the actual chart pullback uses the original inverse tangent trivialization. -/
theorem canonicalChartTopForm_apply
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)) (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) (v : Fin (Module.finrank ℂ E) → E) :
    (canonicalChartTopForm Ω x₀).val z v = Ω.val (canonicalChartInverse (E := E) x₀ z)
      (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        (canonicalChartInverse (E := E) x₀ z) (v i)) := by
  have h := SmoothForm.mpullback_apply (canonicalChartInverse (E := E) x₀)
    (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω z v
  refine h.trans ?_
  congr 1
  funext i
  exact mfderiv_canonicalChartInverse_real_apply x₀ z (v i)

/-- The coefficient of the actual native canonical section equals that of the actual native
chart pullback, read on the same basis vectors. -/
theorem canonicalCoefficient_eq_chartTopForm
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    canonicalCoefficient (canonicalSectionOfType Ω hΩ) x₀ b
      (canonicalChartInverse (E := E) x₀ z) = (canonicalChartTopForm Ω x₀).val z b := by
  have h := canonicalSectionOfType_trivialization Ω hΩ (canonicalChartInverse_mem_source x₀ z)
  have he := congrArg (fun A : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ ↦ A b) h
  rw [canonicalChartTopForm_apply]
  simpa only [canonicalCoefficient,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    ContinuousAlternatingMap.coe_restrictScalars,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using he

/-- In complex dimension two, closed native top-degree forms have vanishing Dolbeault
derivative, retaining their original degree and carrier. -/
theorem delBar_eq_zero_of_top_closed (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    (ofComplexManifold E M).delBar Ω = 0 := by
  have H : ∀ η : SmoothForm 𝓘(ℝ, E) M ℂ 2,
      η.IsOfType (ofComplexManifold E M) 2 0 →
      mextDerivₗ 𝓘(ℝ, E) 2 η = (ofComplexManifold E M).delBar η :=
    fun η hη ↦ mextDeriv_eq_delBar hE hη
  rw [← hE] at H
  exact (H Ω hΩ).symm.trans hd

/-- Closedness makes every coefficient of the actual top-degree chart pullback holomorphic. -/
theorem mdifferentiable_canonicalChartTopForm_coeff_of_closed
    (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0)
    (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦ (canonicalChartTopForm Ω x₀).val z b) := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp))
  have ht := hΩ.mpullback (contMDiff_canonicalChartInverse_real (E := E) x₀) hJ
  apply ht.mdifferentiable_apply_of_delBar_eq_zero
  rw [← SmoothAlmostComplexStructure.mpullback_delBar
    (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀))
    (contMDiff_canonicalChartInverse_real (E := E) x₀) hJ,
    delBar_eq_zero_of_top_closed hE hΩ hd, map_zero]

/-- A closed native canonical type-form gives a holomorphic section of the existing
canonical bundle. Local holomorphic coefficients are transported by the actual chart
diffeomorphism. -/
theorem mdifferentiable_canonicalSectionOfType_of_closed
    (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    MDifferentiable 𝓘(ℂ, E)
      (𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ))
      (fun x ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
        x (canonicalSectionOfType Ω hΩ x)) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  intro x₀
  let b := Module.finBasis ℂ E
  apply (mdifferentiableAt_canonicalSection_iff_coefficient _ x₀ b).2
  let e := extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀
  have hc := (mdifferentiable_canonicalChartTopForm_coeff_of_closed hE hΩ hd x₀ b).comp
    (e.contMDiff.mdifferentiable (by simp))
  have he : (fun p : chartSourceOpens E x₀ ↦ (canonicalChartTopForm Ω x₀).val (e p) b) =
      canonicalCoefficient (canonicalSectionOfType Ω hΩ) x₀ b ∘ Subtype.val := by
    funext p
    rw [← canonicalCoefficient_eq_chartTopForm Ω hΩ x₀ b]
    have hi : canonicalChartInverse (E := E) x₀ (e p) = (p : M) := by
      change (e.symm (e p) : M) = (p : M)
      rw [e.symm_apply_apply]
    rw [hi]
    rfl
  change MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
    (fun p : chartSourceOpens E x₀ ↦ (canonicalChartTopForm Ω x₀).val (e p) b) at hc
  rw [he] at hc
  let p : chartSourceOpens E x₀ := ⟨x₀, mem_chartSourceOpens.2 (mem_chart_source E x₀)⟩
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 (hc p)

/-- A closed type-form gives an actual native holomorphic smooth canonical section. -/
@[expose]
def holomorphicCanonicalSectionOfClosed (hE : Module.finrank ℂ E = 2)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  exact ⟨canonicalSectionOfType Ω hΩ,
    (mdifferentiable_canonicalSectionOfType_of_closed hE hΩ hd).contMDiff⟩

/-- A native holomorphic canonical section has holomorphic coefficients in every original
canonical trivialization on its actual chart source. -/
theorem mdifferentiableOn_canonicalCoefficient
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (canonicalCoefficient s x₀ b) (chartAt E x₀).source := by
  have h := ((FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
    (CanonicalBundle 𝓘(ℂ, E) M) x₀).contMDiffOn_section_iff
      (chartAt E x₀).open_source (by simp)).1 s.contMDiff.contMDiffOn
  have hc := b.topFormEquiv.toContinuousLinearMap.mdifferentiable.comp_mdifferentiableOn
    (h.mdifferentiableOn (by simp))
  apply hc.congr
  intro x _
  exact (Module.Basis.topFormEquiv_apply b _).symm

/-- Restriction of the real-smooth native holomorphic section to a chart has holomorphic
canonical-form coefficients in the original open chart target. -/
theorem mdifferentiable_chartTopForm_of_holomorphicSection
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦
      (canonicalChartTopForm (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))
        x₀).val z b) := by
  let Ω := smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)
  have hΩ := isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)
  have hs : canonicalSectionOfType Ω hΩ = (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) := by
    funext x
    ext v
    rfl
  have hc : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (canonicalCoefficient s x₀ b ∘ canonicalChartInverse (E := E) x₀) := by
    intro z
    have h := (mdifferentiableOn_canonicalCoefficient s x₀ b).mdifferentiableAt
      ((chartAt E x₀).open_source.mem_nhds (canonicalChartInverse_mem_source x₀ z))
    exact h.comp z
      (((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)) z)
  convert hc using 1
  funext z
  have h := canonicalCoefficient_eq_chartTopForm Ω hΩ x₀ b z
  rw [hs] at h
  exact h.symm

/-- A pure native two-form on an open model domain is closed when its actual basis
coefficient is holomorphic. -/
theorem closed_of_mdifferentiable_opens_basis
    (hE : Module.finrank ℂ E = 2) {U : TopologicalSpace.Opens E}
    (b : Module.Basis (Fin 2) ℂ E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : U ↦ η.val z b)) :
    mextDerivₗ 𝓘(ℝ, E) 2 η = 0 := by
  apply (closed_iff_mdifferentiable_opensCoefficient hE b hη).2
  convert hf using 1
  funext z
  rw [opensCoefficient_apply _ _ hη]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- A holomorphic native canonical section gives a closed form in every actual canonical chart. -/
theorem closed_chartTopForm_of_holomorphicSection
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E)
      (canonicalChartTopForm (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))
        x₀) = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  have H : ∀ (b : Module.Basis (Fin 2) ℂ E)
      (η : SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ 2),
      η.IsOfType (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀)) 2 0 →
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z ↦ η.val z b) → mextDerivₗ 𝓘(ℝ, E) 2 η = 0 :=
    fun b η hη hf ↦ closed_of_mdifferentiable_opens_basis hE b hη hf
  rw [← hE] at H
  apply H (Module.finBasis ℂ E)
  · exact (isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)).mpullback
      (contMDiff_canonicalChartInverse_real (E := E) x₀)
      (isPseudoholomorphic_ofComplexManifold_iff.2
        ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)))
  · exact mdifferentiable_chartTopForm_of_holomorphicSection s x₀ _

/-- The real inverse-chart derivative read as an endomorphism of the same model space. -/
@[expose]
def canonicalChartRealDerivative (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x₀) z

/-- The inverse native chart fixes tangent vectors at its own centre. -/
theorem mfderiv_canonicalChartInverse_centre (x : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x)
    (hz : canonicalChartInverse (E := E) x z = x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x) z v = v := by
  have h := mfderiv_canonicalChartInverse_real_apply x z v
  change canonicalChartRealDerivative x z v =
    (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ
      (canonicalChartInverse (E := E) x z) v at h
  rw [hz, TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source E x)] at h
  change canonicalChartRealDerivative x z v = tangentCoordChange 𝓘(ℝ, E) x x x v at h
  rw [tangentCoordChange_self (mem_extChartAt_source x)] at h
  exact h

/-- Closedness of the actual native canonical chart pullbacks implies closedness on the
original manifold. Each centre has the same tangent vectors and the native chart inverse
derivative. -/
theorem closed_of_canonicalChartTopForms
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hd : ∀ x₀ : M, mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) (canonicalChartTopForm Ω x₀) = 0) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0 := by
  apply Subtype.ext
  funext x
  let A : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ :=
    (mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω).val x
  change A = (0 : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ)
  ext v
  let e := extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x
  let p : chartSourceOpens E x := ⟨x, mem_chartSourceOpens.2 (mem_chart_source E x)⟩
  let z := e p
  have hz : canonicalChartInverse (E := E) x z = x := by
    change (e.symm (e p) : M) = x
    rw [e.symm_apply_apply]
  have h := hd x
  rw [canonicalChartTopForm, SmoothForm.mextDerivₗ_mpullback] at h
  have hc := congrArg (fun η : SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x) ℂ
    (Module.finrank ℂ E + 1) ↦ (η.val z : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ) v) h
  have hp := SmoothForm.mpullback_apply (canonicalChartInverse (E := E) x)
    (contMDiff_canonicalChartInverse_real (E := E) x)
    (mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω) z v
  have he := hp.symm.trans hc
  change ((mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω).val
    (canonicalChartInverse (E := E) x z) : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ)
      (fun i ↦ canonicalChartRealDerivative x z (v i)) = 0 at he
  have hv : (fun i ↦ canonicalChartRealDerivative x z (v i)) = v := by
    funext i
    exact mfderiv_canonicalChartInverse_centre x z hz (v i)
  rw [hz, hv] at he
  exact he

/-- A holomorphic section of the native canonical bundle gives a closed complex two-form
on the same underlying real manifold. -/
theorem closed_smoothFormOfHolomorphicSection
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E)
      (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) = 0 :=
  closed_of_canonicalChartTopForms _ (closed_chartTopForm_of_holomorphicSection hE s)

/-- Native canonical type-forms that are closed, with their original smooth-form carrier. -/
@[expose]
def closedCanonicalTypeForms (k : ℕ) : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℂ k) :=
  ((ofComplexManifold E M).typeForms (F := ℂ) k 0).restrictScalars ℝ ⊓
    LinearMap.ker (mextDerivₗ 𝓘(ℝ, E) k)

/-- Closed native canonical type-forms and actual native holomorphic canonical sections
are real-linearly equivalent, on the original bundle and manifold. -/
@[expose]
def closedCanonicalSectionEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) (Module.finrank ℂ E) ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) where
  toFun Ω := holomorphicCanonicalSectionOfClosed hE Ω.val
    (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1)
    (LinearMap.mem_ker.1 Ω.property.2)
  invFun s := ⟨smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s),
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2
      (isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)),
      LinearMap.mem_ker.2 (closed_smoothFormOfHolomorphicSection hE s)⟩⟩
  left_inv Ω := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    rfl
  right_inv s := by
    apply DFunLike.ext
    intro x
    ext v
    rfl
  map_add' Ω Ψ := by
    apply DFunLike.ext
    intro x
    ext v
    rfl
  map_smul' c Ω := by
    apply DFunLike.ext
    intro x
    ext v
    rfl

/-- Transport only the degree index of the native closed-section equivalence. -/
@[expose]
def closedCanonicalSectionEquivOfDegree
    (hE : Module.finrank ℂ E = 2) {k : ℕ} (hk : Module.finrank ℂ E = k) :
    closedCanonicalTypeForms (E := E) (M := M) k ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  cases hk
  exact closedCanonicalSectionEquiv hE

/-- Degree transport of the inverse preserves the original native fibre form. -/
theorem closedCanonicalSectionEquivOfDegree_symm_val
    (hE : Module.finrank ℂ E = 2) {k : ℕ} (hk : Module.finrank ℂ E = k)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ((closedCanonicalSectionEquivOfDegree hE hk).symm s).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hk
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) := by
  cases hk
  rfl

/-- The native closed-section equivalence in degree two on an actual complex surface. -/
@[expose]
def surfaceClosedCanonicalSectionEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) 2 ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  exact closedCanonicalSectionEquivOfDegree hE hE

/-- Closed native real two-forms that are anti-invariant under the original complex structure. -/
@[expose]
def closedAntiInvariantForms : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ 2) :=
  antiInvariantForms (E := E) (M := M) ⊓ LinearMap.ker (mextDerivₗ 𝓘(ℝ, E) 2)

/-- Real part and the native inverse identify closed canonical type-forms with closed real
J-anti-invariant two-forms on the same manifold. -/
@[expose]
def closedRealPartEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) 2 ≃ₗ[ℝ]
      closedAntiInvariantForms (E := E) (M := M) where
  toFun Ω := ⟨SmoothForm.mapCoeff Complex.reCLM Ω.val,
    ⟨realPart_mem_antiInvariant (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1),
      LinearMap.mem_ker.2 (by
        have hd := LinearMap.mem_ker.1 Ω.property.2
        rw [SmoothForm.mextDerivₗ_mapCoeff, hd, map_zero])⟩⟩
  invFun α := ⟨fromReal α.val,
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2 (isOfType_fromReal α.val),
      LinearMap.mem_ker.2 (by
        apply (realPart_closed_iff hE (isOfType_fromReal α.val)).1
        rw [realPart_fromReal ⟨α.val,α.property.1⟩]
        exact LinearMap.mem_ker.1 α.property.2)⟩⟩
  left_inv Ω := Subtype.ext (fromReal_realPart
    (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1))
  right_inv α := Subtype.ext (realPart_fromReal ⟨α.val,α.property.1⟩)
  map_add' Ω Ψ := Subtype.ext (map_add _ Ω.val Ψ.val)
  map_smul' c Ω := Subtype.ext (map_smul _ c Ω.val)

/-- Holomorphic sections of the existing canonical bundle are real-linearly equivalent to
closed real J-anti-invariant two-forms on the same underlying manifold. No metric or compactness
assumption is used. -/
@[expose]
def holomorphicRealPartEquiv (hE : Module.finrank ℂ E = 2) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) ≃ₗ[ℝ] closedAntiInvariantForms (E := E) (M := M) :=
  (surfaceClosedCanonicalSectionEquiv hE).symm.trans (closedRealPartEquiv hE)

/-- The inverse surface equivalence is the real-smooth native canonical fibre form, with
only the degree equality transported. -/
theorem surfaceClosedCanonicalSectionEquiv_symm_val
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ((surfaceClosedCanonicalSectionEquiv hE).symm s).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hE
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) :=
  closedCanonicalSectionEquivOfDegree_symm_val hE hE s

/-- The equivalence is exactly real part of the same native complex canonical fibre form. -/
theorem holomorphicRealPartEquiv_apply (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    (holomorphicRealPartEquiv hE s).val = SmoothForm.mapCoeff Complex.reCLM
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hE
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))) := by
  change SmoothForm.mapCoeff Complex.reCLM ((surfaceClosedCanonicalSectionEquiv hE).symm s).val = _
  rw [surfaceClosedCanonicalSectionEquiv_symm_val]

/-- On the actual section inverse, the degree-two fibre form is the original native inverse
of real part, not an auxiliary section with a replacement carrier. -/
theorem holomorphicRealPartEquiv_symm_form
    (hE : Module.finrank ℂ E = 2) (α : closedAntiInvariantForms (E := E) (M := M)) :
    ((surfaceClosedCanonicalSectionEquiv hE).symm ((holomorphicRealPartEquiv hE).symm α)).val =
      fromReal α.val := by
  have h := (surfaceClosedCanonicalSectionEquiv hE).symm_apply_apply
    ((closedRealPartEquiv hE).symm α)
  exact congrArg Subtype.val h

/-- The inverse actual holomorphic section has the required negative imaginary fibre formula. -/
theorem holomorphicRealPartEquiv_symm_apply
    (hE : Module.finrank ℂ E = 2) (α : closedAntiInvariantForms (E := E) (M := M))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (((surfaceClosedCanonicalSectionEquiv hE).symm ((holomorphicRealPartEquiv hE).symm α)).val).val
      x ![v,w] =
      (α.val.val x ![v,w] : ℂ) - Complex.I * α.val.val x ![ofComplexManifold E M x v,w] := by
  rw [holomorphicRealPartEquiv_symm_form]
  exact fromReal_apply_antiInvariant ⟨α.val,α.property.1⟩ x v w

section HolomorphicNaturality

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Real smoothness of an actual native biholomorphism. -/
theorem contMDiff_real_biholomorphism (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := by
  simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff.restrictScalars ℝ

/-- Pullback of closed canonical type-forms by the same actual biholomorphism. -/
@[expose]
def closedCanonicalPullback (k : ℕ) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    closedCanonicalTypeForms (E := E) (M := N) k →ₗ[ℝ]
      closedCanonicalTypeForms (E := E) (M := M) k where
  toFun Ω := ⟨SmoothForm.mpullback e (contMDiff_real_biholomorphism e) Ω.val,
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2
      ((((ofComplexManifold E N).mem_typeForms _ _ _).1 Ω.property.1).mpullback
        (contMDiff_real_biholomorphism e)
        (isPseudoholomorphic_ofComplexManifold_iff.2 (e.contMDiff.mdifferentiable (by simp)))),
      LinearMap.mem_ker.2 (by
        have hd := LinearMap.mem_ker.1 Ω.property.2
        rw [SmoothForm.mextDerivₗ_mpullback, hd, map_zero])⟩⟩
  map_add' Ω Ψ := Subtype.ext (map_add _ Ω.val Ψ.val)
  map_smul' c Ω := Subtype.ext (map_smul _ c Ω.val)

/-- Native holomorphic canonical-section pullback, constructed through the verified closed
form equivalence and the actual smooth pullback. -/
@[expose]
def holomorphicCanonicalPullback (hE : Module.finrank ℂ E = 2)
    (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N) →ₗ[ℝ]
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) :=
  (closedCanonicalSectionEquiv (M := M) hE).toLinearMap.comp
    ((closedCanonicalPullback (Module.finrank ℂ E) e).comp
      (closedCanonicalSectionEquiv (M := N) hE).symm.toLinearMap)

/-- This is the canonical pullback by the actual complex derivative of the biholomorphism. -/
theorem holomorphicCanonicalPullback_eq (hE : Module.finrank ℂ E = 2)
    (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    (holomorphicCanonicalPullback hE e s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) =
      canonicalPullback e s := by
  funext x
  let A : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ := holomorphicCanonicalPullback hE e s x
  let B : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ := canonicalPullback e s x
  change A = B
  ext v
  change (SmoothForm.mpullback e (contMDiff_real_biholomorphism e)
    (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))).val x v =
      s (e x) (fun i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x (v i))
  have hp := SmoothForm.mpullback_apply e (contMDiff_real_biholomorphism e)
    (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) x v
  refine hp.trans ?_
  change s (e x) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (v i)) = _
  congr 1
  funext i
  exact ((e.contMDiff.mdifferentiable (by simp) x)
    .mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (v i))

/-- The canonical form of the native holomorphic section pullback is the actual real smooth
pullback of the same complex fibre form. -/
theorem smoothFormOfHolomorphicCanonicalPullback
    (hE : Module.finrank ℂ E = 2) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    smoothFormOfCanonicalSection
      (realSmoothOfHolomorphicSection (holomorphicCanonicalPullback hE e s)) =
      SmoothForm.mpullback e (contMDiff_real_biholomorphism e)
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) := by
  have h := (closedCanonicalSectionEquiv (M := M) hE).symm_apply_apply
    (closedCanonicalPullback (Module.finrank ℂ E) e
      ((closedCanonicalSectionEquiv (M := N) hE).symm s))
  exact congrArg Subtype.val h

/-- The real comparison intertwines the actual biholomorphic canonical pullback and native
pullback of closed real forms. This includes marked holomorphic deck actions. -/
theorem holomorphicRealPartEquiv_mpullback
    (hE : Module.finrank ℂ E = 2) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    (holomorphicRealPartEquiv hE (holomorphicCanonicalPullback hE e s)).val =
      SmoothForm.mpullback e (contMDiff_real_biholomorphism e)
        (holomorphicRealPartEquiv hE s).val := by
  rw [holomorphicRealPartEquiv_apply, holomorphicRealPartEquiv_apply,
    SmoothForm.mpullback_mapCoeff, SmoothForm.mpullback_cast,
    smoothFormOfHolomorphicCanonicalPullback]

end HolomorphicNaturality

/-- The actual two-form in a native canonical chart, on that chart's open target. -/
@[expose]
def canonicalChartTwoForm (Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2) (x₀ : M) :
    SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ 2 :=
  SmoothForm.mpullback (canonicalChartInverse (E := E) x₀)
    (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω

/-- Native canonical-chart pullback preserves type (2,0). -/
theorem isOfType_canonicalChartTwoForm {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) (x₀ : M) :
    (canonicalChartTwoForm Ω x₀).IsOfType
      (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀)) 2 0 :=
  hΩ.mpullback (contMDiff_canonicalChartInverse_real (E := E) x₀)
    (isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)))

/-- Closedness gives holomorphic native chart coefficients by the existing degree-zero CR
criterion, without compactness or a metric. -/
theorem mdifferentiable_canonicalChart_coeff_of_closed
    (hE : Module.finrank ℂ E = 2) {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) 2 Ω = 0) (x₀ : M) (w : Fin 2 → E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦ (canonicalChartTwoForm Ω x₀).val z w) := by
  apply (isOfType_canonicalChartTwoForm hΩ x₀).mdifferentiable_apply_of_delBar_eq_zero
  rw [← mextDeriv_eq_delBar hE (isOfType_canonicalChartTwoForm hΩ x₀),
    canonicalChartTwoForm, SmoothForm.mextDerivₗ_mpullback, hd, map_zero]

namespace FlatChecks

/-- The actual flat canonical form dz₁ ∧ dz₂ on ℂ². -/
@[expose]
def flatTwoForm : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ 2 :=
  SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
    (SmoothForm.dz (0 : Fin 2)) (SmoothForm.dz (1 : Fin 2))

/-- The actual flat form read in its native model fibre. -/
@[expose]
def flatModelForm (z : Fin 2 → ℂ) : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ := flatTwoForm.val z

/-- Native coordinate covectors evaluate as the actual coordinate projections. -/
theorem dz_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    ((SmoothForm.dz i).val z : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) ![v] = v i := by
  have h := congrArg (fun φ : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ φ ![v])
    (SmoothForm.dz_val i z)
  exact h.trans (by simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, ContinuousLinearMap.proj_apply])

/-- The native wedge is the usual two-coordinate determinant. -/
theorem flatTwoForm_apply (z v w : Fin 2 → ℂ) :
    (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v,w] = v 0 * w 1 - w 0 * v 1 := by
  have h := SmoothForm.wedgeWith_apply_one_one (ContinuousLinearMap.mul ℝ ℂ)
    (SmoothForm.dz (0 : Fin 2)) (SmoothForm.dz (1 : Fin 2)) z v w
  refine h.trans ?_
  rw [dz_apply, dz_apply, dz_apply, dz_apply]
  rfl

/-- The actual flat canonical form has native type (2,0). -/
theorem isOfType_flatTwoForm :
    flatTwoForm.IsOfType (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) 2 0 :=
  (SmoothForm.isOfType_dz (0 : Fin 2)).wedgeWith
    (μ := ContinuousLinearMap.mul ℝ ℂ) (fun c a b ↦ by simp [smul_eq_mul, mul_assoc])
    (fun c a b ↦ by simp [smul_eq_mul, mul_left_comm]) (SmoothForm.isOfType_dz (1 : Fin 2))

/-- The actual flat canonical form is closed. -/
theorem mextDeriv_flatTwoForm : mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 flatTwoForm = 0 := by
  have hc : flatTwoForm = SmoothForm.const (flatModelForm 0) := by
    apply Subtype.ext
    funext z
    ext v
    have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, SmoothForm.const_apply]
    simp only [NormedSpace.fromTangentSpace_apply]
    change (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v 0,v 1] =
      (flatTwoForm.val 0 : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v 0,v 1]
    exact (flatTwoForm_apply z (v 0) (v 1)).trans (flatTwoForm_apply 0 (v 0) (v 1)).symm
  apply (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
  rw [hc]
  exact SmoothForm.isClosed_const _

/-- The real part of the actual flat canonical form is closed. -/
theorem mextDeriv_realPart_flatTwoForm :
    mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 (SmoothForm.mapCoeff Complex.reCLM flatTwoForm) = 0 :=
  (realPart_closed_iff (by simp) isOfType_flatTwoForm).2 mextDeriv_flatTwoForm

/-- The native complex structure has the positive imaginary sign on the first coordinate. -/
theorem flatTwoForm_nativeJ (z : Fin 2 → ℂ) :
    (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![
      ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).toEndomorphism z :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) (Pi.single 0 1), Pi.single 1 1] = Complex.I := by
  rw [toEndomorphism_ofComplexManifold]
  change (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    ![Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)), Pi.single (1 : Fin 2) (1 : ℂ)] = Complex.I
  have he : (Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)) : Fin 2 → ℂ) 0 *
      (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 -
        (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 *
      (Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)) : Fin 2 → ℂ) 1 = Complex.I := by simp
  exact (flatTwoForm_apply z (Complex.I • Pi.single 0 1) (Pi.single 1 1)).trans he

/-- The real-linear model field of conjugate(z₁) dz₁ ∧ dz₂. -/
@[expose]
def badComplexModel : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℂ).flip (flatModelForm 0)).comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0))

/-- The nonholomorphic canonical coefficient still gives an actual smooth form on the same
carrier. -/
@[expose]
def badComplex : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ 2 :=
  ⟨badComplexModel, (isSmoothForm_modelSpace_iff.2 badComplexModel.contDiff).mem_smoothBundleForms⟩

/-- The negative example is precisely conjugate(z₁) times the native flat canonical form. -/
theorem badComplexModel_apply (z v w : Fin 2 → ℂ) :
    badComplexModel z ![v,w] = star (z 0) * (v 0 * w 1 - w 0 * v 1) := by
  change star (z 0) * flatModelForm 0 ![v,w] = _
  exact congrArg (fun c : ℂ ↦ star (z 0) * c) (flatTwoForm_apply 0 v w)

/-- The conjugate coefficient does not change the native canonical type of the smooth form. -/
theorem isOfType_badComplex :
    badComplex.IsOfType (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) 2 0 := by
  apply SmoothForm.isOfType_iff_forall.2
  refine ⟨by decide, fun z ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  have h := isOfType_flatTwoForm.apply 0
  rw [toEndomorphism_ofComplexManifold] at h
  change (badComplexModel z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)) 2 0
  have hp : badComplexModel z = star (z 0) • flatModelForm 0 := rfl
  rw [hp]
  exact h.smul (star (z 0))

/-- The conjugate coefficient determines an actual real-smooth section of the original
canonical bundle, on the same flat complex carrier. -/
@[expose]
def badCanonicalSection :
    ContMDiffSection 𝓘(ℝ, Fin 2 → ℂ)
      ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  surfaceSmoothCanonicalSectionEquiv (by simp)
    ⟨badComplex, ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).mem_typeForms _ _ _).2
      isOfType_badComplex⟩

/-- The real part of the negative example is an actual native smooth real two-form. -/
@[expose]
def badReal : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 2 :=
  SmoothForm.mapCoeff Complex.reCLM badComplex

/-- The native exterior derivative of the negative example is the flat exterior derivative
of the same linear model field. -/
theorem mextDeriv_badComplex (z : Fin 2 → ℂ) :
    (mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badComplex).val z = extDeriv badComplexModel z := by
  rw [mextDerivₗ_apply]
  exact mextDeriv_eq_extDeriv _ _

/-- The actual flat derivative of the conjugate-coefficient two-form on three tangent vectors. -/
theorem extDeriv_badComplexModel_apply (z u v w : Fin 2 → ℂ) :
    extDeriv badComplexModel z ![u,v,w] =
      star (u 0) * (v 0 * w 1 - w 0 * v 1) -
      star (v 0) * (u 0 * w 1 - w 0 * u 1) +
      star (w 0) * (u 0 * v 1 - v 0 * u 1) := by
  simp only [extDeriv_apply_triple, ContinuousLinearMap.fderiv, badComplexModel_apply]

/-- The actual real coordinate covectors on the flat complex model. -/
@[expose]
def flatDx (i : Fin 2) : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1 :=
  SmoothForm.mapCoeff Complex.reCLM (SmoothForm.dz i)

/-- The native imaginary coordinate covectors on the flat complex model. -/
@[expose]
def flatDy (i : Fin 2) : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1 :=
  SmoothForm.mapCoeff Complex.imCLM (SmoothForm.dz i)

/-- Real-coordinate evaluation in the actual native tangent fibre. -/
theorem flatDx_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    (flatDx i).val z ![v] = (v i).re := by
  rw [flatDx, SmoothForm.mapCoeff_val_apply]
  exact congrArg Complex.re (dz_apply i z v)

/-- Imaginary-coordinate evaluation in the actual native tangent fibre. -/
theorem flatDy_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    (flatDy i).val z ![v] = (v i).im := by
  rw [flatDy, SmoothForm.mapCoeff_val_apply]
  exact congrArg Complex.im (dz_apply i z v)

/-- A flat real form read in its original model fibre. -/
@[expose]
def flatRealModel {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ k) (z : Fin 2 → ℂ) :
    (Fin 2 → ℂ) [⋀^Fin k]→L[ℝ] ℝ := α.val z

/-- The native real wedge of a covector and a two-form has the alternating triple formula. -/
theorem flat_wedge_one_two_apply
    (α : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1)
    (β : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 2)
    (z u v w : Fin 2 → ℂ) :
    (SmoothForm.wedge α β).val z ![u,v,w] =
      α.val z ![u] * β.val z ![v,w] - α.val z ![v] * β.val z ![u,w] +
        α.val z ![w] * β.val z ![u,v] := by
  let A : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℝ := α.val z
  let B : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := β.val z
  let a : (Fin 2 → ℂ) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm A
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply a B ![u,v,w]
  have h₀ : (0 : Fin 3).removeNth ![u,v,w] = ![v,w] := by ext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := by ext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := by ext i; fin_cases i <;> rfl
  have ha : ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) a = A :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).apply_symm_apply A
  have hv : ![u,v,w] ∘ Fin.cast (show 1 + 2 = 2 + 1 by rfl) = ![u,v,w] := by ext i; rfl
  rw [ha, hv] at h
  have he (t : Fin 2 → ℂ) : a t = A ![t] := by
    have ht : (fun _ : Fin 1 ↦ t) = ![t] := by ext i; fin_cases i; rfl
    simpa only [a, ht] using (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply
      ℝ (Fin 2 → ℂ) ℝ (0 : Fin 1) A t)
  have hs := SmoothForm.coe_wedge α β
  rw [RoughForm.wedge_def] at hs
  have hm : flatRealModel (SmoothForm.wedge α β) z =
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ A B := by
    exact (congrFun hs z).trans
      (RoughForm.wedgeWith_apply' (ContinuousLinearMap.mul ℝ ℝ) α.val β.val z)
  have hp : ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp [smul_eq_mul]
  rw [hp] at h
  change flatRealModel (SmoothForm.wedge α β) z ![u,v,w] =
    A ![u] * B ![v,w] - A ![v] * B ![u,w] + A ![w] * B ![u,v]
  rw [hm, ← h]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
    ContinuousLinearMap.smulRight_apply, h₀, h₁, h₂, he, sub_eq_add_neg]

/-- The negative-example volume form is the actual wedge of native real coordinate covectors. -/
@[expose]
def badRealVolume : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 3 :=
  SmoothForm.wedge (flatDx 0) (SmoothForm.wedge (flatDy 0) (flatDy 1))

/-- The actual real wedge evaluates to the real-coordinate determinant. -/
theorem badRealVolume_apply (z u v w : Fin 2 → ℂ) :
    badRealVolume.val z ![u,v,w] =
      (u 0).re * ((v 0).im * (w 1).im - (w 0).im * (v 1).im) -
        (v 0).re * ((u 0).im * (w 1).im - (w 0).im * (u 1).im) +
        (w 0).re * ((u 0).im * (v 1).im - (v 0).im * (u 1).im) := by
  rw [badRealVolume, flat_wedge_one_two_apply]
  have h (a b : Fin 2 → ℂ) :
      (SmoothForm.wedge (flatDy 0) (flatDy 1)).val z ![a,b] =
        (a 0).im * (b 1).im - (b 0).im * (a 1).im := by
    have he := SmoothForm.wedge_apply_one_one (flatDy 0) (flatDy 1) z a b
    simpa only [flatDy_apply] using he
  rw [h, h, h, flatDx_apply, flatDx_apply, flatDx_apply]

/-- The derivative of the real part is −2 dx₁ ∧ dy₁ ∧ dy₂, evaluated on arbitrary vectors. -/
theorem mextDeriv_badReal_apply (z u v w : Fin 2 → ℂ) :
    ((mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val z :
      (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ) ![u,v,w] = -2 *
      ((u 0).re * ((v 0).im * (w 1).im - (w 0).im * (v 1).im) -
        (v 0).re * ((u 0).im * (w 1).im - (w 0).im * (u 1).im) +
        (w 0).re * ((u 0).im * (v 1).im - (v 0).im * (u 1).im)) := by
  rw [badReal, SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mapCoeff_val_apply, mextDeriv_badComplex]
  change Complex.re (extDeriv badComplexModel z ![u,v,w]) = _
  rw [extDeriv_badComplexModel_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im]
  ring

/-- The native exterior derivative is exactly −2 dx₁ ∧ dy₁ ∧ dy₂. -/
theorem mextDeriv_badReal :
    mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal = (-2 : ℝ) • badRealVolume := by
  apply Subtype.ext
  funext z
  let A : (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ := (mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val z
  let B : (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ := badRealVolume.val z
  change A = (-2 : ℝ) • B
  ext v
  have hv : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, smul_apply, smul_eq_mul]
  have h := badRealVolume_apply z (v 0) (v 1) (v 2)
  change B ![v 0,v 1,v 2] = _ at h
  rw [h]
  exact mextDeriv_badReal_apply z (v 0) (v 1) (v 2)

/-- The negative example has nonzero derivative on the native coordinate triple. -/
theorem mextDeriv_badReal_coordinateTriple :
    ((mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val 0 :
      (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ)
      ![Pi.single 0 1, Pi.single 0 Complex.I, Pi.single 1 Complex.I] = -2 := by
  simpa using mextDeriv_badReal_apply 0 (Pi.single 0 1)
    (Pi.single 0 Complex.I) (Pi.single 1 Complex.I)

/-- A smooth canonical coefficient need not give a closed real two-form. -/
theorem badReal_not_closed : mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal ≠ 0 := by
  intro h
  have ht := mextDeriv_badReal_coordinateTriple
  rw [h] at ht
  norm_num at ht

/-- The actual smooth canonical section with conjugate coefficient is not holomorphic on
the same original canonical bundle and manifold. -/
theorem badCanonicalSection_not_holomorphic :
    ¬ MDifferentiable 𝓘(ℂ, Fin 2 → ℂ)
      (𝓘(ℂ, Fin 2 → ℂ).prod
        𝓘(ℂ, (Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ))
      (fun z ↦ Bundle.TotalSpace.mk'
        ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) z (badCanonicalSection z)) := by
  intro hh
  let s : ContMDiffSection 𝓘(ℂ, Fin 2 → ℂ)
      ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ)) := ⟨badCanonicalSection, hh.contMDiff⟩
  have hs : realSmoothOfHolomorphicSection s = badCanonicalSection := by
    apply DFunLike.ext
    intro z
    rfl
  let hE : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have hp := (surfaceSmoothCanonicalSectionEquiv hE).symm_apply_apply
    ⟨badComplex, ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).mem_typeForms _ _ _).2
      isOfType_badComplex⟩
  have hv := congrArg Subtype.val hp
  change ((surfaceSmoothCanonicalSectionEquiv hE).symm badCanonicalSection).val = badComplex at hv
  have he : (holomorphicRealPartEquiv hE s).val = badReal := by
    rw [holomorphicRealPartEquiv_apply,
      ← smoothCanonicalSectionEquivOfDegree_symm_val, hs]
    change SmoothForm.mapCoeff Complex.reCLM
      ((surfaceSmoothCanonicalSectionEquiv hE).symm badCanonicalSection).val = badReal
    rw [hv]
    rfl
  have hd := LinearMap.mem_ker.1 (holomorphicRealPartEquiv hE s).property.2
  rw [he] at hd
  exact badReal_not_closed hd

end FlatChecks

end TauCeti.CanonicalBundle
