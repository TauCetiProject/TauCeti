/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Dolbeault.FormalAdjoint
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.DelBarLaplacian

/-!
# The Dolbeault Laplacian on sections

The operator `SmoothAlmostComplexStructure.delBarLaplacianSection` reads the Dolbeault Laplacian
of complex-valued forms on the complexified alternating-form bundle. Its comparison with
`SmoothAlmostComplexStructure.delBarLaplacian` identifies the operator used in geometric `L²`
spectral theory with the operator on smooth forms. The formulas include degree zero, the top
degree, and dimension zero.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §7.
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (J : SmoothAlmostComplexStructure I M)

/-- The Dolbeault Laplacian on sections of the complexified alternating-form bundle, transported
from the Laplacian on complex-valued smooth forms. -/
def delBarLaplacianSection (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module.End ℂ Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ :=
  (complexifiedFormSectionEquiv I M k).symm.toLinearMap ∘ₗ J.delBarLaplacian o hkl ∘ₗ
    (complexifiedFormSectionEquiv I M k).toLinearMap

/-- The section Laplacian is the transport of the smooth-form Laplacian. -/
theorem delBarLaplacianSection_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    J.delBarLaplacianSection o hkl =
      (complexifiedFormSectionEquiv I M k).symm.toLinearMap ∘ₗ J.delBarLaplacian o hkl ∘ₗ
        (complexifiedFormSectionEquiv I M k).toLinearMap :=
  (rfl)

/-- The form associated to the section Laplacian is the Laplacian of the associated form. -/
@[simp]
theorem complexifiedFormSectionEquiv_delBarLaplacianSection
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (s : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M k (J.delBarLaplacianSection o hkl s) =
      J.delBarLaplacian o hkl (complexifiedFormSectionEquiv I M k s) := by
  simp [delBarLaplacianSection]

/-- The section Laplacian vanishes in dimension zero. -/
@[simp]
theorem delBarLaplacianSection_zero_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + 0 = m) : J.delBarLaplacianSection o hkl = 0 := by
  ext1 s
  apply (complexifiedFormSectionEquiv I M 0).injective
  simp

/-- In degree zero and positive dimension the section Laplacian is `∂bar* ∂bar`. -/
theorem delBarLaplacianSection_zero_add_one_eq_comp
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + (l + 1) = m)
    (hkl' : 0 + 1 + l = m) :
    J.delBarLaplacianSection o hkl = J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection 0 := by
  ext1 s
  apply (complexifiedFormSectionEquiv I M 0).injective
  simp [J.delBarLaplacian_zero_add_one o hkl hkl']

/-- In positive top degree the section Laplacian is `∂bar ∂bar*`. -/
theorem delBarLaplacianSection_add_one_zero_eq_comp
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 0 = m) :
    J.delBarLaplacianSection o hkl = J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl := by
  ext1 s
  apply (complexifiedFormSectionEquiv I M (k + 1)).injective
  simp [J.delBarLaplacian_add_one_zero o hkl]

/-- In intermediate degree the section Laplacian is `∂bar ∂bar* + ∂bar* ∂bar`. -/
theorem delBarLaplacianSection_add_one_add_one_eq_comp_add_comp
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (hkl' : k + 1 + 1 + l = m) :
    J.delBarLaplacianSection o hkl =
      J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
        J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1) := by
  ext1 s
  apply (complexifiedFormSectionEquiv I M (k + 1)).injective
  simp only [complexifiedFormSectionEquiv_delBarLaplacianSection, LinearMap.add_apply,
    LinearMap.comp_apply, map_add, complexifiedFormSectionEquiv_delBarSection,
    complexifiedFormSectionEquiv_delBarCodifferentialSection,
    J.delBarLaplacian_add_one_add_one o hkl hkl']
  exact add_comm _ _

end TauCeti.SmoothAlmostComplexStructure
