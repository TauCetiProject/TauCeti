/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.Algebra.UniformField
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.Topology.Algebra.UniformRing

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

/-- `E`-algebra homomorphisms between algebraic extensions of `E` preserve the spectral norm. -/
private theorem isometry_algHom {M N : Type*} [Field M] [Algebra E M] [Algebra.IsAlgebraic E M]
    [Field N] [Algebra E N] [Algebra.IsAlgebraic E N] (i : M →ₐ[E] N) :
    letI := algebraicExtensionNormedField E M
    letI := algebraicExtensionNormedField E N
    Isometry i := by
  let _ := algebraicExtensionNormedField E M
  let _ := algebraicExtensionNormedField E N
  let _ := normalizedNontriviallyNormedField E
  refine AddMonoidHomClass.isometry_of_norm i fun x ↦ ?_
  rw [algebraicExtensionNormedField_norm_def, algebraicExtensionNormedField_norm_def,
    i.spectralNorm_map]

/-- An isometric automorphism `σ` of a normed field `C` which acts on an isometrically embedded
`E^{ur}` as Frobenius extends to the completion of `C`, and acts there on `Breve E` as Frobenius. -/
private theorem exists_ringEquiv_completion {C : Type*} [NormedField C] {i : Unramified E →+* C}
    (hi : Isometry i) {σ : C ≃+* C} (hσ : Isometry σ)
    (h : ∀ x, σ (i x) = i (unramifiedFrobenius E x)) :
    ∃ (j : Breve E →+* Completion C) (τ : Completion C ≃+* Completion C),
      (∀ x : Unramified E, j x = (i x : Completion C)) ∧
      (∀ x : C, τ x = (σ x : Completion C)) ∧ ∀ y, τ (j y) = j (frobenius E y) := by
  have hσ' : Continuous σ.symm := (hσ.right_inv σ.apply_symm_apply).continuous
  let j := Completion.mapRingHom i hi.continuous
  let τ := Completion.mapRingEquiv σ hσ.continuous hσ'
  have hj (x : Unramified E) : j x = (i x : Completion C) := Completion.mapRingHom_coe _ x
  have hτ (x : C) : τ x = (σ x : Completion C) := Completion.mapRingHom_coe hσ.continuous x
  refine ⟨j, τ, hj, hτ, fun y ↦ ?_⟩
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((Completion.continuous_map (f := σ)).comp (Completion.continuous_map (f := i)))
      ((Completion.continuous_map (f := i)).comp continuous_frobenius)
  | ih x => rw [hj, hτ, h, frobenius_coe, hj]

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
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  let σ' : Gal(AlgebraicClosure E/E) := σ
  obtain ⟨j, τ, hj, hτ, h⟩ := exists_ringEquiv_completion (σ := σ'.toRingEquiv)
    (i := algebraMap (Unramified E) (AlgebraicClosure E))
    (isometry_algHom (E := E) (Unramified E).val) (isometry_algHom σ'.toAlgHom)
    (fun x ↦ (restrictMaximalUnramifiedHom_coe_apply σ x).symm.trans
      (congrArg Subtype.val (DFunLike.congr_fun (isArithFrobeniusLift_def.1 hσ) x)))
  exact ⟨Completion (AlgebraicClosure E), inferInstance, Completion.coeRingHom, j, τ, hj, hτ, h⟩

end TauCeti
