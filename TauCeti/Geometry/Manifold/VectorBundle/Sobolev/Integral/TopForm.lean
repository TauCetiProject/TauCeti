/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral.RiemannianVolume
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The integral of Sobolev top forms

Let `M` be a compact oriented manifold of dimension `m` without boundary. The integral `∫_M η` of
smooth top forms extends to a continuous linear functional on the Sobolev space `H^s(Λ^m T^*M)`, for
every real order `s` (`TauCeti.SquareChartPartition.sobolevIntegralTopFormL`). With respect to an
auxiliary Riemannian metric it is the integral of the function `⋆η` against the Riemannian volume
(`TauCeti.SquareChartPartition.sobolevIntegralL`). Smooth forms are dense in `H^s`, so the extension
is unique and does not depend on the metric.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevIntegralTopFormL`: the integral of top forms of class `H^s`.

## Main results

* `TauCeti.SquareChartPartition.sobolevIntegralTopFormL_ofContMDiffSection`: on smooth top forms it
  is `TauCeti.integralTopForm`.
* `TauCeti.SquareChartPartition.eq_sobolevIntegralTopFormL`: it is the only continuous linear
  functional with this property.
* `TauCeti.SquareChartPartition.sobolevIntegralTopFormL_inclusion`: it does not depend on the order
  of the Sobolev space.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] {m : ℕ}
  {ι : Type*} [Fintype ι]
  (A : SquareChartPartition ι 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x) (s : ℝ) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The coefficient of a top covector at `x` with respect to the Riemannian volume form, `⋆η`. -/
private def coefficientAt (x : M) :
    (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x) →L[ℝ] Trivial M ℝ x :=
  ContinuousAlternatingMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ ![] ∘L
    formHodgeStarCLM o (add_zero m) x

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem coefficientAt_apply (η : RoughForm 𝓘(ℝ, E) M ℝ m) (x : M) :
    coefficientAt o x (η x) = RoughForm.hodgeStar o (add_zero m) η x 0 := by
  rw [RoughForm.hodgeStar_eq_formHodgeStarCLM, Subsingleton.elim (0 : Fin 0 → _) ![], coefficientAt,
    ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The coefficient of `f vol` is `f`. -/
private theorem coefficientAt_eq_of_eq_smul {η : RoughForm 𝓘(ℝ, E) M ℝ m} {f : M → ℝ}
    (h : η = fun x ↦ f x • riemannianVolumeForm o x) (x : M) : coefficientAt o x (η x) = f x := by
  rw [coefficientAt_apply, h, RoughForm.hodgeStar_smul_riemannianVolumeForm,
    RoughForm.ofFunction_apply]

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace M] in
private theorem contMDiff_coefficientAt :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun y ↦ (TangentSpace 𝓘(ℝ, E) y [⋀^Fin m]→L[ℝ] Trivial M ℝ y) →L[ℝ] Trivial M ℝ y)
        x (coefficientAt o x)) := by
  refine (Manifold.contMDiff_hom_iff (W := Trivial M ℝ) _).2 fun η hη ↦ ?_
  obtain ⟨f, hf, h⟩ := ((isSmoothForm_def (I := 𝓘(ℝ, E)) ∞ η).2
    hη).exists_contMDiff_eq_smul_riemannianVolumeForm o
  exact Trivial.contMDiff_mk_iff.2
    ⟨contMDiff_id, hf.congr (coefficientAt_eq_of_eq_smul o h)⟩

/-- With respect to a Riemannian metric, `∫_M η` is the integral of the function `⋆η`. -/
private theorem exists_clm_of_riemannianBundle [MeasurableSpace M] [BorelSpace M] :
    ∃ L : A.sobolevSpace s →L[ℝ] ℝ, ∀ η : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin m]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x⟯,
        L (A.ofContMDiffSection s η) = integralTopForm o η := by
  obtain ⟨n, ⟨C⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  refine ⟨C.sobolevIntegralL s ∘L A.sobolevMapCLM C (contMDiff_coefficientAt o) s, fun η ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, sobolevMapCLM_ofContMDiffSection,
    sobolevIntegralL_ofContMDiffSection]
  obtain ⟨f, hf, h⟩ := ((isSmoothForm_def (I := 𝓘(ℝ, E)) ∞ (⇑η)).2
    η.contMDiff).exists_contMDiff_eq_smul_riemannianVolumeForm o
  rw [h, integralTopForm_smul_riemannianVolumeForm o hf.continuous (.of_compactSpace _)]
  exact integral_congr_ae (.of_forall fun x ↦
    (ContMDiffSection.clmApply_apply _ η x).trans (coefficientAt_eq_of_eq_smul o h x))

end Riemannian

/-- Integration of smooth top forms extends continuously to `H^s`. -/
private theorem exists_clm : ∃ L : A.sobolevSpace s →L[ℝ] ℝ,
    ∀ η : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin m]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x⟯,
        L (A.ofContMDiffSection s η) = integralTopForm o η := by
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, E)) (M := M) fun {_ _} ↦ ?_
  borelize M
  exact exists_clm_of_riemannianBundle A s o

/-- **The integral of Sobolev top forms** on a compact oriented manifold without boundary: the
continuous linear functional on `H^s(Λ^m T^*M)`, for every real order `s`, extending the integral
`∫_M η` of smooth top forms
(`TauCeti.SquareChartPartition.sobolevIntegralTopFormL_ofContMDiffSection`). Smooth forms are dense,
so it is determined by this property (`TauCeti.SquareChartPartition.eq_sobolevIntegralTopFormL`). -/
def sobolevIntegralTopFormL : A.sobolevSpace s →L[ℝ] ℝ :=
  (A.exists_clm s o).choose

/-- On a smooth top form the functional is the integral of the form. -/
@[simp]
theorem sobolevIntegralTopFormL_ofContMDiffSection
    (η : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin m]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x⟯) :
    A.sobolevIntegralTopFormL s o (A.ofContMDiffSection s η) = integralTopForm o η :=
  (A.exists_clm s o).choose_spec η

variable {A s o} in
/-- **Uniqueness of the integral of Sobolev top forms.** A continuous linear functional on `H^s`
which is the integral on smooth top forms is the integral of Sobolev top forms. -/
theorem eq_sobolevIntegralTopFormL {L : A.sobolevSpace s →L[ℝ] ℝ}
    (hL : ∀ η : Cₛ^∞⟮𝓘(ℝ, E); E [⋀^Fin m]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] Trivial M ℝ x⟯,
        L (A.ofContMDiffSection s η) = integralTopForm o η) :
    L = A.sobolevIntegralTopFormL s o :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer L.continuous
    (A.sobolevIntegralTopFormL s o).continuous <| funext fun η ↦
      (hL η).trans (A.sobolevIntegralTopFormL_ofContMDiffSection s o η).symm

/-- The integral of top forms does not depend on the order of the Sobolev space. -/
@[simp]
theorem sobolevIntegralTopFormL_inclusion {r : ℝ} (h : r ≤ s) (f : A.sobolevSpace s) :
    A.sobolevIntegralTopFormL r o (A.inclusion h f) = A.sobolevIntegralTopFormL s o f :=
  DFunLike.congr_fun (eq_sobolevIntegralTopFormL
    (L := A.sobolevIntegralTopFormL r o ∘L A.inclusion h) fun η ↦ by
      rw [ContinuousLinearMap.comp_apply, inclusion_ofContMDiffSection,
        sobolevIntegralTopFormL_ofContMDiffSection]) f

end TauCeti.SquareChartPartition
