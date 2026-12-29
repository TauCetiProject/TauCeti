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
# Frobenius lifts and the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension `E^{ur}`, and `σ` an arithmetic Frobenius lift in the absolute Galois group of `E`. The
field `Breve E` is not algebraic over `E`, so it is not a subextension of the algebraic closure
`E^{alg}`, but both embed over `E^{ur}` into the completion of `E^{alg}` for the spectral norm. This
file shows that `σ` extends to that completion, and that the extension acts on `Breve E` as its
Frobenius.

## Main results

* `TauCeti.IsArithFrobeniusLift.exists_ringEquiv_extends_frobenius`: `σ` and the Frobenius of
  `Breve E` have a common extension.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §2 and §3.
-/

public section

open ValuativeRel UniformSpace

namespace TauCeti

open MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- An isometric embedding `i` of `E^{ur}` into a normed field `C` extends to the completions. If a
continuous self-map `τ` of the completion of `C` acts on the image of `i` as Frobenius, then it acts
on `Breve E` as Frobenius. -/
private theorem exists_ringHom_completion {C : Type*} [NormedField C] {i : Unramified E →+* C}
    (hi : Isometry i) {τ : Completion C → Completion C} (hτ : Continuous τ)
    (h : ∀ x, τ (i x) = i (unramifiedFrobenius E x)) :
    ∃ j : Breve E →+* Completion C, (∀ x : Unramified E, j x = (i x : Completion C)) ∧
      ∀ y, τ (j y) = j (frobenius E y) := by
  let j := Completion.mapRingHom i hi.continuous
  have hj (x : Unramified E) : j x = (i x : Completion C) := Completion.mapRingHom_coe _ x
  have hjc : Continuous j := Completion.coe_mapRingHom i hi.continuous ▸ Completion.continuous_map
  exact ⟨j, hj, Completion.ext' (hτ.comp hjc) (hjc.comp continuous_frobenius) fun x ↦ by
    rw [hj, h, frobenius_coe, hj]⟩

/-- **A Frobenius lift and the Frobenius of `Breve E` have a common extension.** For an arithmetic
Frobenius lift `σ` of a nonarchimedean local field `E` there are a field `Ω` with embeddings `ι` of
the algebraic closure `E^{alg}` and `j` of `Breve E`, which agree on the maximal unramified
extension `E^{ur}`, and an automorphism `τ` of `Ω` which extends `σ` along `ι` and the Frobenius of
`Breve E` along `j`. One may take for `Ω` the completion of `E^{alg}`. -/
theorem IsArithFrobeniusLift.exists_ringEquiv_extends_frobenius {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobeniusLift E σ) :
    ∃ (Ω : Type u) (_ : Field Ω) (ι : AlgebraicClosure E →+* Ω) (j : Breve E →+* Ω) (τ : Ω ≃+* Ω),
      (∀ x : Unramified E, j x = ι x) ∧
      (∀ x, τ (ι x) = ι (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ x)) ∧
      ∀ y, τ (j y) = j (frobenius E y) := by
  let _ := normalizedNontriviallyNormedField E
  have := normalizedNormedField_completeSpace E
  have := normalizedNormedField_isUltrametricDist E
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  let _ := spectralNorm.normedAlgebra E (Unramified E)
  let _ := spectralNorm.normedAlgebra E (AlgebraicClosure E)
  let σ' : Gal(AlgebraicClosure E/E) := σ
  have hσ' (x : Unramified E) : σ' x = (unramifiedFrobenius E x : AlgebraicClosure E) :=
    (restrictMaximalUnramifiedHom_coe_apply σ x).symm.trans
      (congrArg Subtype.val (DFunLike.congr_fun (isArithFrobeniusLift_def.1 hσ) x))
  -- the structure map `E^{ur} → E^{alg}` is by definition the inclusion `(Unramified E).val`
  obtain ⟨j, hj, h⟩ := exists_ringHom_completion
    (i := algebraMap (Unramified E) (AlgebraicClosure E))
    (Unramified E).val.isometry σ'.completion.continuous fun x ↦
      (σ'.completion_coe _).trans (congrArg _ (hσ' x))
  -- `Completion.coeRingHom` is by definition the coercion into the completion, and the ring
  -- isomorphism underlying `σ'.completion` has the same function
  exact ⟨Completion (AlgebraicClosure E), inferInstance, Completion.coeRingHom, j,
    σ'.completion.toAlgEquiv.toRingEquiv, hj, σ'.completion_coe, h⟩

end TauCeti
