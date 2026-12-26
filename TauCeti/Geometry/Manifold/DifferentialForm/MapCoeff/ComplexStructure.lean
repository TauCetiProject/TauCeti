/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.VectorBundle.Complex.Structure

/-!
# The complex structure of the bundle of complex-valued forms

Let `F` be a complex normed space. Multiplication by a complex constant on the values of
complex-valued `k`-forms is the coefficient map given by that multiplication on `F`, so it preserves
the regularity of forms along any map (`ContMDiffWithinAt.const_smul_sectionAlong`). For `i`, it is
a smooth map of the total space of the bundle of `k`-forms
(`TauCeti.contMDiff_totalSpace_I_smul_complexForm`). When the tangent spaces and `F` are
finite-dimensional, it is a continuous complex structure on this bundle
(`TauCeti.complexFormComplexStructure`), which makes it a complex vector bundle.
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

/-- Multiplying the values of complex-valued forms along a map `b : N → M` by a complex constant
preserves `C^n` regularity. -/
theorem _root_.ContMDiffWithinAt.const_smul_sectionAlong
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : WithTop ℕ∞}
    {b : N → M} {s : Set N} {z₀ : N} (c : ℂ)
    {φ : ∀ z, TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Trivial M F (b z)}
    (hφ : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (φ z)) s z₀) :
    ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (c • φ z)) s z₀ :=
  (hφ.compContinuousAlternatingMap_sectionAlong
    ((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ)).congr
      (fun z _ ↦ congrArg (TotalSpace.mk' _ (b z)) (ContinuousAlternatingMap.ext fun w ↦ by simp))
      (congrArg (TotalSpace.mk' _ (b z₀)) (ContinuousAlternatingMap.ext fun w ↦ by simp))

/-- Multiplication by `i` on complex-valued `k`-forms is a smooth map of the total space of the
bundle of `k`-forms. -/
theorem contMDiff_totalSpace_I_smul_complexForm {n : WithTop ℕ∞} :
    ContMDiff (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun v : TotalSpace (E [⋀^Fin k]→L[ℝ] F)
          (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) ↦
        TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) v.proj
          (Complex.I • v.snd)) := fun _ ↦
  contMDiffWithinAt_univ.1 <| contMDiffWithinAt_id.const_smul_sectionAlong Complex.I

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

/-- The bundle of complex-valued `k`-forms is a complex vector bundle: multiplication by `i` on its
fibres is a continuous complex structure. -/
def complexFormComplexStructure :
    Bundle.ContinuousComplexStructure (E [⋀^Fin k]→L[ℝ] F)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) :=
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  .ofContinuous (fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ _)
    ((contMDiff_totalSpace_I_smul_complexForm (n := 0)).continuous.congr fun v ↦ by
      simp)
    fun _ v ↦ by simp [smul_smul]

@[simp]
theorem complexFormComplexStructure_apply (x : M)
    (v : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) :
    complexFormComplexStructure (I := I) (F := F) (k := k) x v = Complex.I • v := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  simp only [complexFormComplexStructure]
  rw [Bundle.ContinuousComplexStructure.ofContinuous_apply]
  simp

end TauCeti
