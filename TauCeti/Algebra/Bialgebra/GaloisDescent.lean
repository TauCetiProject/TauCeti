/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Bialgebra.ScalarConjugation
public import TauCeti.Algebra.TensorProduct.Galois
public import TauCeti.Algebra.Coalgebra.BaseChange
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Galois descent of bialgebra morphisms

Let `L/k` be an extension of fields such that `k` is the fixed field of `Gal(L/k)`, for instance a
Galois extension. A morphism between bialgebras extended to `L` descends uniquely
if and only if it commutes with the Galois action on the scalar factor. The descended algebra
morphism preserves the counit and comultiplication, since these identities can be checked after
the injective scalar extension. For Hopf algebras, antipode compatibility then follows from
the usual bialgebra-morphism theorem.

This permits descent of morphisms between affine groups from equivariant morphisms over a
splitting field, without first identifying their coordinate algebras with invariant group algebras.
Neither finite type nor commutativity of the bialgebras is required.

## Main declarations

* `BialgHom.galoisDescend`: descent of an equivariant bialgebra morphism.
* `BialgHom.map_galoisDescend`: scalar extension recovers the original morphism.
* `BialgHom.galoisDescend_id`, `BialgHom.galoisDescend_comp`: descent is functorial.
* `BialgHom.existsUnique_map_eq_iff`: equivariance characterizes unique descent.
* `BialgHom.exists_map_eq_iff_scalarConj_eq`: descent along a single automorphism, for a flat
  target over an injective extension of commutative rings.
* `BialgEquiv.galoisDescend`: descent of an equivariant bialgebra isomorphism.
* `BialgEquiv.map_galoisDescend`: scalar extension recovers the original isomorphism.
* `BialgEquiv.galoisDescend_symm`: descent commutes with inverses.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open scoped TensorProduct

namespace BialgHom

section Automorphism

variable {k L A B : Type*} [CommRing k] [CommRing L] [Algebra k L] [FaithfulSMul k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B] [Module.Flat k B]

/-- **Descent of bialgebra morphisms along one automorphism.** If the scalars fixed by the
automorphism `σ` of `L` come from `k`, for instance if `k` is the fixed field of `σ`, a morphism
between scalar extensions to `L` is defined over `k` exactly when it is fixed by scalar conjugation
by `σ`. The extension `L / k` need not be algebraic. -/
theorem exists_map_eq_iff_scalarConj_eq {σ : L ≃ₐ[k] L}
    (hσ : {x | σ x = x} = Set.range (algebraMap k L)) {F : L ⊗[k] A →ₐc[L] L ⊗[k] B} :
    (∃ f : A →ₐc[k] B, Bialgebra.TensorProduct.map (BialgHom.id L L) f = F) ↔
      F.scalarConj σ = F := by
  constructor
  · rintro ⟨f, rfl⟩
    exact scalarConj_baseChange σ f
  intro hF
  -- The element `F (1 ⊗ a)` is fixed by `σ`, hence of the form `1 ⊗ b`.
  obtain ⟨f, hf⟩ := AlgHom.exists_forall_one_tmul_eq
    ((F.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight) fun a ↦
      (TauCeti.GaloisDescent.tensorProduct_smul_eq_self_iff_exists_one_tmul_eq hσ _).mp <| by
        have h := DFunLike.congr_fun hF (1 ⊗ₜ a)
        rwa [scalarConj_one_tmul] at h
  have hf' (a : A) : F (1 ⊗ₜ a) = 1 ⊗ₜ f a := (hf a).symm
  refine ⟨.ofBaseChange (FaithfulSMul.algebraMap_injective k L) f F hf',
    coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ ?_))⟩
  simp [hf']

end Automorphism

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

variable (F : L ⊗[k] A →ₐc[L] L ⊗[k] B)
variable (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
  F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
    TensorProduct.map σ.toLinearMap LinearMap.id (F x))

/-- Descent of a bialgebra morphism commuting with the scalar-factor Galois action.
Counit and comultiplication compatibility descend along with the algebra map. -/
noncomputable def galoisDescend : A →ₐc[k] B := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  let : Module.Free k B := Module.Free.of_divisionRing k B
  exact BialgHom.ofBaseChange (algebraMap k L).injective (F.toAlgHom.galoisDescend hF) F
    (fun a ↦ (F.toAlgHom.one_tmul_galoisDescend hF a).symm)

/-- The algebra map underlying bialgebra descent is algebra descent. -/
@[simp]
theorem galoisDescend_toAlgHom :
    (F.galoisDescend hF).toAlgHom = F.toAlgHom.galoisDescend hF := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  let : Module.Free k B := Module.Free.of_divisionRing k B
  unfold galoisDescend
  exact toAlgHom_ofBaseChange _ _ _ _

/-- Descent recovers the given map on elements of the original bialgebra. -/
@[simp]
theorem one_tmul_galoisDescend (a : A) :
    1 ⊗ₜ[k] F.galoisDescend hF a = F (1 ⊗ₜ[k] a) := by
  simpa only [← coe_toAlgHom, galoisDescend_toAlgHom] using
    F.toAlgHom.one_tmul_galoisDescend hF a

/-- Extending a descended bialgebra morphism recovers the original morphism. -/
@[simp]
theorem map_galoisDescend :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (F.galoisDescend hF) = F := by
  apply BialgHom.coe_toAlgHom_injective
  simpa only [Bialgebra.TensorProduct.map_toAlgHom, id_toAlgHom,
    galoisDescend_toAlgHom] using F.toAlgHom.map_galoisDescend hF

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a bialgebra morphism
over `L` descends uniquely exactly when it commutes with the scalar-factor Galois action. In
particular this applies to coordinate Hopf algebras of affine group schemes. -/
theorem existsUnique_map_eq_iff :
    (∃! f : A →ₐc[k] B, Bialgebra.TensorProduct.map (BialgHom.id L L) f = F) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
        F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
          TensorProduct.map σ.toLinearMap LinearMap.id (F x) := by
  constructor
  · rintro ⟨f, rfl, _⟩ σ x
    exact TauCeti.ScalarAut.baseChangeMap_smul f.toAlgHom σ x
  · intro hF
    -- `includeRight_injective` needs flatness, inferred over a field from an additive group.
    let := Module.addCommMonoidToAddCommGroup k (M := B)
    refine ⟨F.galoisDescend hF, F.map_galoisDescend hF, fun f hf ↦ ?_⟩
    ext a
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    have h := DFunLike.congr_fun hf (1 ⊗ₜ[k] a)
    simpa using h.trans (F.one_tmul_galoisDescend hF a).symm

/-- The identity descends to the identity. -/
@[simp]
theorem galoisDescend_id :
    (BialgHom.id L (L ⊗[k] A)).galoisDescend (fun _ _ ↦ rfl) = BialgHom.id k A :=
  ((existsUnique_map_eq_iff _).mpr fun _ _ ↦ rfl).unique (map_galoisDescend _ _) <| by
    apply BialgHom.coe_toAlgHom_injective
    simp

/-- Descent commutes with composition. -/
theorem galoisDescend_comp {C : Type*} [Semiring C] [Bialgebra k C]
    (G : L ⊗[k] B →ₐc[L] L ⊗[k] C)
    (hG : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] B),
      G (TensorProduct.map σ.toLinearMap LinearMap.id x) =
        TensorProduct.map σ.toLinearMap LinearMap.id (G x)) :
    (G.comp F).galoisDescend
        (fun σ x ↦ by rw [comp_apply, comp_apply, hF, hG]) =
      (G.galoisDescend hG).comp (F.galoisDescend hF) := by
  refine ((existsUnique_map_eq_iff _).mpr ?_).unique (map_galoisDescend _ _) ?_
  · exact fun σ x ↦ by rw [comp_apply, comp_apply, hF, hG]
  · apply BialgHom.coe_toAlgHom_injective
    ext a
    simp [-galoisDescend_toAlgHom]

end BialgHom

namespace BialgEquiv

section Equivariant

variable {k L A B : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]

/-- If a bialgebra isomorphism commutes with an automorphism of the scalar factor, so does its
inverse. -/
theorem symm_equivariant (e : L ⊗[k] A ≃ₐc[L] L ⊗[k] B) {σ : L ≃ₐ[k] L}
    (he : ∀ x : L ⊗[k] A, e.toBialgHom (TensorProduct.map σ.toLinearMap LinearMap.id x) =
      TensorProduct.map σ.toLinearMap LinearMap.id (e.toBialgHom x)) (x : L ⊗[k] B) :
    e.symm.toBialgHom (TensorProduct.map σ.toLinearMap LinearMap.id x) =
      TensorProduct.map σ.toLinearMap LinearMap.id (e.symm.toBialgHom x) := by
  simp only [coe_toBialgHom] at he ⊢
  exact Function.Semiconj.inverse_left he e.symm_apply_apply e.apply_symm_apply x

end Equivariant

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

variable (e : L ⊗[k] A ≃ₐc[L] L ⊗[k] B)
variable (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
  e.toBialgHom (TensorProduct.map σ.toLinearMap LinearMap.id x) =
    TensorProduct.map σ.toLinearMap LinearMap.id (e.toBialgHom x))

/-- Descent of a bialgebra isomorphism commuting with the scalar-factor Galois action, where `k` is
the fixed field of `Gal(L/k)`, for instance `L/k` is Galois. -/
noncomputable def galoisDescend : A ≃ₐc[k] B :=
  .ofBialgHom (e.toBialgHom.galoisDescend he)
    (e.symm.toBialgHom.galoisDescend fun σ ↦ e.symm_equivariant (he σ))
    (by simp only [← BialgHom.galoisDescend_comp, e.comp_symm, BialgHom.galoisDescend_id])
    (by simp only [← BialgHom.galoisDescend_comp, e.symm_comp, BialgHom.galoisDescend_id])

/-- The bialgebra morphism underlying a descended isomorphism is the descended morphism. -/
@[simp]
theorem galoisDescend_toBialgHom :
    (e.galoisDescend he).toBialgHom = e.toBialgHom.galoisDescend he :=
  (rfl)

/-- Descent recovers the given isomorphism on elements of the original bialgebra. -/
@[simp]
theorem one_tmul_galoisDescend (a : A) :
    1 ⊗ₜ[k] e.galoisDescend he a = e (1 ⊗ₜ[k] a) := by
  rw [← coe_toBialgHom, galoisDescend_toBialgHom, BialgHom.one_tmul_galoisDescend, coe_toBialgHom]

/-- The inverse of a descended isomorphism is the descended inverse. -/
@[simp]
theorem galoisDescend_symm :
    (e.galoisDescend he).symm = e.symm.galoisDescend fun σ ↦ e.symm_equivariant (he σ) :=
  -- Both sides are `ofBialgHom` of the same two morphisms, as `e.symm.symm` is `e` by definition.
  ofBialgHom_symm _ _ _ _

/-- Extending a descended bialgebra isomorphism recovers the original isomorphism. -/
theorem map_galoisDescend :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (e.galoisDescend he).toBialgHom =
      e.toBialgHom := by
  rw [galoisDescend_toBialgHom, BialgHom.map_galoisDescend]

end BialgEquiv
