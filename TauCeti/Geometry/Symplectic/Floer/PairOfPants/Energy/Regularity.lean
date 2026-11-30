/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# Regularity of the Floer energy density on the pair of pants

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, `K` a Hamiltonian
perturbation on `S = ℂ ∖ {0, 1}` jointly `C¹` on `S × M`, and `u : ℝ × ℝ → M` a `C¹` map on `S`
in real coordinates. This file records that the Floer energy density of `u` is continuous on `S`
and hence a.e. strongly measurable on `ℝ × ℝ`
(`TauCeti.SmoothTwoForm.IsNondegenerate.aestronglyMeasurable_floerEnergyDensity`).
-/

public section

open Set MeasureTheory TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The Floer energy density of a `C¹` map into a manifold is a.e. strongly measurable.**
If `K` is `C¹` on `S × M` and `u` is `C¹` on `S`, the energy density is continuous on `S` and hence
a.e. strongly measurable on `ℝ × ℝ`. -/
theorem IsNondegenerate.aestronglyMeasurable_floerEnergyDensity [FiniteDimensional ℝ E]
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    AEStronglyMeasurable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) volume := by
  have hX (v : ℂ) : ContinuousOn
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField
        (fun x ↦ K (Complex.equivRealProdCLM.symm p.1) x v) p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ) := fun q hq ↦
    (hω.contMDiffAt_hamiltonianVectorField_uncurry (n := 0) (by simp) (by
      simpa using (contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt
        hK v).contMDiffAt
        ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
          hq))).continuousAt.continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  exact (ω.continuousOn_floerEnergyDensity isOpen_thricePuncturedSphereReal hu (hX 1)
    (hX Complex.I)).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet

end TauCeti.SmoothTwoForm
