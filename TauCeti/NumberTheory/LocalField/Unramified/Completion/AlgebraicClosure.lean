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

* `TauCeti.MaxUnramifiedCompletion.exists_forall_exists_ringEquiv_extends_galAction`: every `σ` and
  its action on `Breve E` have a common extension, to a field which does not depend on `σ`.
* `TauCeti.MaxUnramifiedCompletion.exists_isAlgClosed_forall_exists_algEquiv_extends_galAction`: the
  same over an algebraically closed field, for isomorphisms of `E`-algebras.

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
    (hi : Isometry i) :
    ∃ j : Breve E →+* Completion C, (∀ x : Unramified E, j x = (i x : Completion C)) ∧
      ∀ (τ : Completion C → Completion C) (ρ : Gal(Unramified E/E)), Continuous τ →
        (∀ x, τ (i x) = i (ρ x)) → ∀ y, τ (j y) = j (galAction ρ y) := by
  let j := Completion.mapRingHom i hi.continuous
  have hj (x : Unramified E) : j x = (i x : Completion C) := Completion.mapRingHom_coe _ x
  have hjc : Continuous j := Completion.coe_mapRingHom i hi.continuous ▸ Completion.continuous_map
  exact ⟨j, hj, fun τ ρ hτ h ↦
    Completion.ext' (hτ.comp hjc) (hjc.comp (continuous_galAction ρ)) fun x ↦ by
      rw [hj, h, galAction_coe, hj]⟩

variable (E) in
/-- **The absolute Galois group and its action on `Breve E` have a common extension.** For a
nonarchimedean local field `E` there is a field `Ω` with embeddings `ι` of the algebraic closure
`E^{alg}` and `j` of `Breve E`, which agree on the maximal unramified extension `E^{ur}`, such that
every `σ` in the absolute Galois group of `E` has an extension `τ` to an automorphism of `Ω`: it
extends `σ` along `ι` and the action of `σ` on `Breve E` along `j`. The embeddings do not depend
on `σ`. -/
theorem exists_forall_exists_ringEquiv_extends_galAction :
    ∃ (Ω : Type u) (_ : Field Ω) (ι : AlgebraicClosure E →+* Ω) (j : Breve E →+* Ω),
      (∀ x : Unramified E, j x = ι x) ∧ ∀ σ : Field.absoluteGaloisGroup E, ∃ τ : Ω ≃+* Ω,
        (∀ x, τ (ι x) = ι (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ x)) ∧
        ∀ y, τ (j y) = j (galAction (restrictMaximalUnramifiedHom E σ) y) := by
  -- `Ω` is the completion of `E^{alg}` for the spectral norm
  let _ := normalizedNontriviallyNormedField E
  have := normalizedNormedField_completeSpace E
  have := normalizedNormedField_isUltrametricDist E
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  let _ := spectralNorm.normedAlgebra E (Unramified E)
  let _ := spectralNorm.normedAlgebra E (AlgebraicClosure E)
  -- the structure map `E^{ur} → E^{alg}` is by definition the inclusion `(Unramified E).val`
  obtain ⟨j, hj, h⟩ := exists_ringHom_completion
    (i := algebraMap (Unramified E) (AlgebraicClosure E)) (Unramified E).val.isometry
  refine ⟨Completion (AlgebraicClosure E), inferInstance, Completion.coeRingHom, j, hj,
    fun σ ↦ ?_⟩
  let σ' : Gal(AlgebraicClosure E/E) := σ
  -- `Completion.coeRingHom` is by definition the coercion into the completion, and the ring
  -- isomorphism underlying `σ'.completion` has the same function
  exact ⟨σ'.completion.toAlgEquiv.toRingEquiv, σ'.completion_coe,
    h _ _ σ'.completion.continuous fun x ↦
      (σ'.completion_coe _).trans (congrArg _ (restrictMaximalUnramifiedHom_coe_apply σ x).symm)⟩

variable (E) in
/-- **The common extension over an algebraically closed field.** There is an algebraically closed
field `M` over `E` with embeddings `ι` of `E^{alg}` and `j` of `Breve E` over `E`, which agree on
the maximal unramified extension `E^{ur}`, such that every `σ` in the absolute Galois group of `E`
extends along `ι` to an automorphism of `M` over `E` which acts on `Breve E` through the restriction
of `σ` to `E^{ur}`. -/
theorem exists_isAlgClosed_forall_exists_algEquiv_extends_galAction :
    ∃ (M : Type u) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra E M)
      (ι : AlgebraicClosure E →ₐ[E] M) (j : Breve E →ₐ[E] M),
      (∀ x : Unramified E, j x = ι x) ∧ ∀ σ : Field.absoluteGaloisGroup E, ∃ T : M ≃ₐ[E] M,
        (T : M →ₐ[E] M).comp ι = ι.comp (Field.absoluteGaloisGroup.toAlgEquiv σ :
          AlgebraicClosure E →ₐ[E] AlgebraicClosure E) ∧
        (T : M →ₐ[E] M).comp j =
          j.comp (galAction (restrictMaximalUnramifiedHom E σ) : Breve E →ₐ[E] Breve E) := by
  obtain ⟨Ω, _, ι, j, hj, hτ⟩ := exists_forall_exists_ringEquiv_extends_galAction E
  let M := AlgebraicClosure Ω
  let i := algebraMap Ω M
  let : Algebra E M := (i.comp (ι.comp (algebraMap E _))).toAlgebra
  have hM (a : E) : algebraMap E M a = i (ι (algebraMap E _ a)) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.comp_apply]
  have hE (a : E) : j (algebraMap E (Breve E) a) = ι (algebraMap E (AlgebraicClosure E) a) := by
    rw [IsScalarTower.algebraMap_apply E (Unramified E) (AlgebraicClosure E),
      IsScalarTower.algebraMap_apply E (Unramified E) (Breve E)]
    -- The structure maps of `Breve E` and `E^{alg}` over `E^{ur}` are the coercions by definition.
    exact hj _
  let ιM : AlgebraicClosure E →ₐ[E] M := { toRingHom := i.comp ι, commutes' := fun a ↦ (hM a).symm }
  let jM : Breve E →ₐ[E] M :=
    { toRingHom := i.comp j, commutes' := fun a ↦ (congrArg i (hE a)).trans (hM a).symm }
  -- `ιM` and `jM` have the functions of `i ∘ ι` and `i ∘ j` by definition.
  have hιM (y : AlgebraicClosure E) : ιM y = i (ι y) := rfl
  have hjM (y : Breve E) : jM y = i (j y) := rfl
  refine ⟨M, inferInstance, inferInstance, inferInstance, ιM, jM,
    fun x ↦ by rw [hjM, hj, hιM], fun σ ↦ ?_⟩
  obtain ⟨τ, hτι, hτj⟩ := hτ σ
  -- `toAlgEquiv σ` is `σ`, seen as an element of `Gal(E^{alg}/E)`, by definition.
  replace hτι (y : AlgebraicClosure E) :
      τ (ι y) = ι (Field.absoluteGaloisGroup.toAlgEquiv σ y) := hτι y
  -- An automorphism of `Ω` extends to its algebraic closure.
  have hT := IsAlgClosure.equivOfEquiv_algebraMap M M τ
  let T : M ≃ₐ[E] M := AlgEquiv.ofCommutes (IsAlgClosure.equivOfEquiv M M τ) fun a ↦ by
    rw [hM, hT, hτι, AlgEquiv.commutes]
  have hT' (z : Ω) : T (i z) = i (τ z) := (AlgEquiv.ofCommutes_apply ..).trans (hT z)
  exact ⟨T, AlgHom.ext fun y ↦ by simp [hιM, hT', hτι], AlgHom.ext fun y ↦ by simp [hjM, hT', hτj]⟩

end TauCeti.MaxUnramifiedCompletion
