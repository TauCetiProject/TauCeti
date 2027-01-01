/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion

/-!
# Galois automorphisms and the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension `E^{ur}`, and `σ` an element of the absolute Galois group of `E`. The field `Breve E` is
not algebraic over `E`, so it is not a subextension of the algebraic closure `E^{alg}`. This file
shows that both embed over `E^{ur}` into one field such that every `σ` extends to an automorphism of
this field which acts on `Breve E` through the restriction of `σ` to `E^{ur}`
(`TauCeti.MaxUnramifiedCompletion.galAction`). For an arithmetic Frobenius lift `σ` this action is
the Frobenius of `Breve E`. The proof uses the completion of `E^{alg}` for the spectral norm.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_isAlgClosed_forall_exists_algEquiv_extends_galAction`:
  every `σ` and its action on `Breve E` have a common extension, to an algebraically closed field
  which does not depend on `σ`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §2 and §3.
-/

public section

open ValuativeRel UniformSpace

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- An isometric embedding `i` of `E^{ur}` into a normed field `C` extends to the completions. If a
continuous self-map `τ` of the completion of `C` acts on the image of `i` as `ρ ∈ Gal(E^{ur}/E)`,
then it acts on `Breve E` as `ρ`. -/
private theorem exists_algHom_completion {C : Type*} [NormedField C] [Algebra E C]
    [UniformContinuousConstSMul E C] {i : Unramified E →ₐ[E] C} (hi : Isometry i) :
    ∃ j : Breve E →ₐ[E] Completion C, (∀ x : Unramified E, j x = (i x : Completion C)) ∧
      ∀ (τ : Completion C → Completion C) (ρ : Gal(Unramified E/E)), Continuous τ →
        (∀ x, τ (i x) = i (ρ x)) → ∀ y, τ (j y) = j (galAction ρ y) := by
  have hj := Completion.mapAlgHom_coe i hi.continuous
  have hjc := Completion.continuous_mapAlgHom i hi.continuous
  exact ⟨Completion.mapAlgHom i hi.continuous, hj, fun τ ρ hτ h ↦
    Completion.ext' (hτ.comp hjc) (hjc.comp (continuous_galAction ρ)) fun x ↦ by
      rw [hj, h, galAction_coe, hj]⟩

variable (E) in
/-- **The absolute Galois group and its action on `Breve E` have a common extension.** For a
nonarchimedean local field `E` there is an algebraically closed field `Ω` over `E` with embeddings
`ι` of the algebraic closure `E^{alg}` and `j` of `Breve E` over `E`, which agree on the maximal
unramified extension `E^{ur}`, such that every `σ` in the absolute Galois group of `E` has an
extension `τ` to an automorphism of `Ω` over `E`: it extends `σ` along `ι` and the action of `σ` on
`Breve E` along `j`. The field and the embeddings do not depend on `σ`. -/
theorem exists_isAlgClosed_forall_exists_algEquiv_extends_galAction :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω)
      (ι : AlgebraicClosure E →ₐ[E] Ω) (j : Breve E →ₐ[E] Ω),
      (∀ x : Unramified E, j x = ι x) ∧ ∀ σ : Field.absoluteGaloisGroup E, ∃ τ : Ω ≃ₐ[E] Ω,
        (τ : Ω →ₐ[E] Ω).comp ι = ι.comp (Field.absoluteGaloisGroup.toAlgEquiv σ :
          AlgebraicClosure E →ₐ[E] AlgebraicClosure E) ∧
        (τ : Ω →ₐ[E] Ω).comp j =
          j.comp (galAction (restrictMaximalUnramifiedHom E σ) : Breve E →ₐ[E] Breve E) := by
  -- `Ω` is the completion of `E^{alg}` for the spectral norm
  let _ := normalizedNontriviallyNormedField E
  have := normalizedNormedField_completeSpace E
  have := normalizedNormedField_isUltrametricDist E
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  have := algebraicExtensionNormedField_isUltrametricDist E (AlgebraicClosure E)
  let _ := spectralNorm.normedAlgebra E (Unramified E)
  let _ := spectralNorm.normedAlgebra E (AlgebraicClosure E)
  obtain ⟨j, hj, h⟩ := exists_algHom_completion (Unramified E).val.isometry
  let ι := IsScalarTower.toAlgHom E (AlgebraicClosure E) (Completion (AlgebraicClosure E))
  have hι (x : AlgebraicClosure E) : ι x = (x : Completion (AlgebraicClosure E)) := by
    rw [IsScalarTower.coe_toAlgHom', Completion.algebraMap_def, Algebra.algebraMap_self,
      RingHom.id_apply]
  refine ⟨Completion (AlgebraicClosure E), inferInstance, inferInstance, inferInstance, ι, j,
    fun x ↦ (hj x).trans (hι x).symm, fun σ ↦ ?_⟩
  let σ' : Gal(AlgebraicClosure E/E) := Field.absoluteGaloisGroup.toAlgEquiv σ
  -- `σ'` is `σ`, seen as an element of `Gal(E^{alg}/E)`, by definition of `toAlgEquiv`
  have hres (x : Unramified E) :
      (restrictMaximalUnramifiedHom E σ x : AlgebraicClosure E) = σ' x :=
    restrictMaximalUnramifiedHom_coe_apply σ x
  refine ⟨σ'.completion.toAlgEquiv, AlgHom.ext fun x ↦ ?_, AlgHom.ext fun y ↦ ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv]
    rw [hι, σ'.completion_coe, hι]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv]
    refine h _ _ σ'.completion.continuous (fun x ↦ ?_) y
    rw [IntermediateField.coe_val, σ'.completion_coe, hres]

end TauCeti.MaxUnramifiedCompletion
