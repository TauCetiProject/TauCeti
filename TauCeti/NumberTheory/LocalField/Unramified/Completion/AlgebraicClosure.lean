/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion

/-!
# Galois automorphisms and the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension `E^{ur}`, and `σ` an element of the absolute Galois group of `E`. The field `Breve E` is
not algebraic over `E`, so it is not a subextension of the algebraic closure `E^{alg}`. This file
shows that both embed over `E^{ur}` into some field with an automorphism which extends `σ` and which
acts on `Breve E` through the restriction of `σ` to `E^{ur}`
(`TauCeti.MaxUnramifiedCompletion.galAction`). For an arithmetic Frobenius lift `σ` this action is
the Frobenius of `Breve E`. The proof uses the completion of `E^{alg}` for the spectral norm.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_ringEquiv_extends_galAction`: `σ` and its action on
  `Breve E` have a common extension.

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
private theorem exists_ringHom_completion {C : Type*} [NormedField C] {i : Unramified E →+* C}
    (hi : Isometry i) {τ : Completion C → Completion C} (hτ : Continuous τ)
    {ρ : Gal(Unramified E/E)} (h : ∀ x, τ (i x) = i (ρ x)) :
    ∃ j : Breve E →+* Completion C, (∀ x : Unramified E, j x = (i x : Completion C)) ∧
      ∀ y, τ (j y) = j (galAction ρ y) := by
  let j := Completion.mapRingHom i hi.continuous
  have hj (x : Unramified E) : j x = (i x : Completion C) := Completion.mapRingHom_coe _ x
  have hjc : Continuous j := Completion.coe_mapRingHom i hi.continuous ▸ Completion.continuous_map
  exact ⟨j, hj, Completion.ext' (hτ.comp hjc) (hjc.comp (continuous_galAction ρ)) fun x ↦ by
    rw [hj, h, galAction_coe, hj]⟩

/-- **An element of the absolute Galois group and its action on `Breve E` have a common extension.**
For `σ` in the absolute Galois group of a nonarchimedean local field `E` there are a field `Ω` with
embeddings `ι` of the algebraic closure `E^{alg}` and `j` of `Breve E`, which agree on the maximal
unramified extension `E^{ur}`, and an automorphism `τ` of `Ω` which extends `σ` along `ι` and the
action of `σ` on `Breve E` along `j`. -/
theorem exists_ringEquiv_extends_galAction (σ : Field.absoluteGaloisGroup E) :
    ∃ (Ω : Type u) (_ : Field Ω) (ι : AlgebraicClosure E →+* Ω) (j : Breve E →+* Ω) (τ : Ω ≃+* Ω),
      (∀ x : Unramified E, j x = ι x) ∧
      (∀ x, τ (ι x) = ι (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ x)) ∧
      ∀ y, τ (j y) = j (galAction (restrictMaximalUnramifiedHom E σ) y) := by
  -- `Ω` is the completion of `E^{alg}` for the spectral norm
  let _ := normalizedNontriviallyNormedField E
  have := normalizedNormedField_completeSpace E
  have := normalizedNormedField_isUltrametricDist E
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  let _ := spectralNorm.normedAlgebra E (Unramified E)
  let _ := spectralNorm.normedAlgebra E (AlgebraicClosure E)
  let σ' : Gal(AlgebraicClosure E/E) := σ
  -- the structure map `E^{ur} → E^{alg}` is by definition the inclusion `(Unramified E).val`
  obtain ⟨j, hj, h⟩ := exists_ringHom_completion
    (i := algebraMap (Unramified E) (AlgebraicClosure E))
    (Unramified E).val.isometry σ'.completion.continuous fun x ↦
      (σ'.completion_coe _).trans (congrArg _ (restrictMaximalUnramifiedHom_coe_apply σ x).symm)
  -- `Completion.coeRingHom` is by definition the coercion into the completion, and the ring
  -- isomorphism underlying `σ'.completion` has the same function
  exact ⟨Completion (AlgebraicClosure E), inferInstance, Completion.coeRingHom, j,
    σ'.completion.toAlgEquiv.toRingEquiv, hj, σ'.completion_coe, h⟩

end TauCeti.MaxUnramifiedCompletion
