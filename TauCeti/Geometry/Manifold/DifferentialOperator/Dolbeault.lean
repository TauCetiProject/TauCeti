/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz

/-!
# The Dolbeault operator as a differential operator between bundles

Let `J` be an almost complex structure on a manifold `M`. The operator `∂bar` on smooth
complex-valued forms (`TauCeti.SmoothAlmostComplexStructure.delBar`) is read here on the smooth
sections of the complexified form bundles `ℂ ⊗ Λᵏ T*M`, the carrier on which the calculus of
differential and pseudodifferential operators between complex vector bundles acts:
`TauCeti.SmoothAlmostComplexStructure.delBarSection`. The two carriers are identified by
`TauCeti.complexifiedFormSectionEquiv`.

By the Leibniz rule `∂bar (f φ) = ∂bar f ∧ φ + f ∂bar φ`, the commutator of `∂bar` with
multiplication by a complex-valued smooth function `f` is exterior multiplication by the
`(0,1)`-form `∂bar f`
(`TauCeti.SmoothAlmostComplexStructure.complexificationEquiv_smulCommutator_delBarSection_apply`).
This is linear over the smooth functions, so `∂bar` is a complex differential operator of order at
most one
(`TauCeti.SmoothAlmostComplexStructure.delBarSection_mem_differentialOperators_one`). No
integrability of `J` is needed. If the Nijenhuis tensor of `J` vanishes, then `∂bar ∘ ∂bar = 0`
(`TauCeti.SmoothAlmostComplexStructure.delBarSection_comp_delBarSection`).

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (the symbol of `∂bar`) and §5 (the Dolbeault complex as an elliptic complex).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {k : ℕ}

variable (k) in
/-- **The Dolbeault operator** `∂bar : Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M)` of an almost complex
structure on the smooth sections of the complexified form bundles: the operator
`TauCeti.SmoothAlmostComplexStructure.delBar` on complex-valued smooth forms, read through
`TauCeti.complexifiedFormSectionEquiv`. -/
def delBarSection :
    Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ :=
  (complexifiedFormSectionEquiv I M (k + 1)).symm.toLinearMap ∘ₗ J.delBar ∘ₗ
    (complexifiedFormSectionEquiv I M k).toLinearMap

/-- The form of the section `∂bar σ` is `∂bar` of the form of `σ`. -/
@[simp]
theorem complexifiedFormSectionEquiv_delBarSection
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M (k + 1) (J.delBarSection k σ) =
      J.delBar (complexifiedFormSectionEquiv I M k σ) := by
  simp [delBarSection]

/-- **`∂bar ∘ ∂bar = 0` on sections** when the Nijenhuis tensor of `J` vanishes. -/
theorem delBarSection_comp_delBarSection [FiniteDimensional ℝ E] (hJ : J.nijenhuis = 0) :
    J.delBarSection (k + 1) ∘ₗ J.delBarSection k = 0 := by
  ext1 σ
  apply (complexifiedFormSectionEquiv I M (k + 1 + 1)).injective
  simp [J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero hJ]

/-- **The commutator of `∂bar` with a function is exterior multiplication by `∂bar f`.** For a
complex-valued smooth function `f` and a smooth section `σ` of `ℂ ⊗ Λᵏ T*M`, the value at `x` of
`∂bar (f σ) - f ∂bar σ`, read as a complex-valued form, is `(∂bar f)(x) ∧ σ(x)`, where the degree
`1 + k` of the wedge is identified with `k + 1`. -/
theorem complexificationEquiv_smulCommutator_delBarSection_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x)
        (smulCommutator ℂ f (J.delBarSection k) σ x) v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ ((J.delBar (SmoothForm.ofFunction f)).val x)
        (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x) (σ x))
        (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  -- The form of `f σ` is `f` times the form of `σ`, so this is the Leibniz rule for `∂bar`.
  have h := J.delBar_apply_of_eq_smul f (φ := complexifiedFormSectionEquiv I M k σ)
    (ψ := complexifiedFormSectionEquiv I M k (f • σ))
    (fun y ↦ by simp only [complexifiedFormSectionEquiv_val_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, map_smul]) x v
  rw [← complexifiedFormSectionEquiv_delBarSection, ← complexifiedFormSectionEquiv_delBarSection,
    complexifiedFormSectionEquiv_val_apply, complexifiedFormSectionEquiv_val_apply,
    complexifiedFormSectionEquiv_val_apply] at h
  simp [smulCommutator_apply_apply, ContMDiffSection.smul_apply_of_normedAlgebra, h]

variable (k) in
/-- **`∂bar` is a complex differential operator of order at most one** between the complexified
form bundles, for every almost complex structure: its commutator with multiplication by a smooth
function `f` is exterior multiplication by `∂bar f`, which is linear over the smooth functions. -/
theorem delBarSection_mem_differentialOperators_one :
    J.delBarSection k ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦
    mem_differentialOperators_zero_iff.2 fun g σ ↦ ContMDiffSection.ext fun x ↦ ?_
  apply (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x)).injective
  ext v
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul, _root_.smul_apply,
    complexificationEquiv_smulCommutator_delBarSection_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul (d := g x)
      (ContinuousLinearMap.mul ℝ ℂ) _ (fun a b ↦ mul_smul_comm (g x) a b)]

end SmoothAlmostComplexStructure

end TauCeti
