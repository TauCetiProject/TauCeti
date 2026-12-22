/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.TensorProduct.Galois
public import TauCeti.Algebra.Coalgebra.BaseChange
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Galois descent of bialgebra morphisms

A morphism between scalar-extended bialgebras over a Galois extension descends uniquely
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
* `BialgHom.existsUnique_map_eq_iff`: equivariance characterizes unique descent.
* `BialgEquiv.galoisDescend`: descent of an equivariant bialgebra isomorphism.
* `BialgEquiv.map_galoisDescend`: scalar extension recovers the original isomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
variable [IsGalois k L]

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

/-- Descent preserves one-sided inverses. -/
private theorem galoisDescend_comp_eq_id (G : L ⊗[k] B →ₐc[L] L ⊗[k] A)
    (hG : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] B),
      G (TensorProduct.map σ.toLinearMap LinearMap.id x) =
        TensorProduct.map σ.toLinearMap LinearMap.id (G x))
    (h : G.comp F = BialgHom.id L (L ⊗[k] A)) :
    (G.galoisDescend hG).comp (F.galoisDescend hF) = BialgHom.id k A := by
  let := Module.addCommMonoidToAddCommGroup k (M := A)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  have ha := DFunLike.congr_fun h (1 ⊗ₜ[k] a)
  rw [comp_apply, id_apply, ← F.one_tmul_galoisDescend hF, ← G.one_tmul_galoisDescend hG] at ha
  exact ha

/-- A bialgebra morphism over a Galois extension descends uniquely exactly when it
commutes with the scalar-factor Galois action. In particular this applies to coordinate Hopf
algebras of affine group schemes. -/
theorem existsUnique_map_eq_iff :
    (∃! f : A →ₐc[k] B, Bialgebra.TensorProduct.map (BialgHom.id L L) f = F) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
        F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
          TensorProduct.map σ.toLinearMap LinearMap.id (F x) := by
  constructor
  · rintro ⟨f, rfl, _⟩ σ x
    exact TauCeti.ScalarAut.baseChangeMap_smul f.toAlgHom σ x
  · intro hF
    let := Module.addCommMonoidToAddCommGroup k (M := B)
    refine ⟨F.galoisDescend hF, F.map_galoisDescend hF, fun f hf ↦ ?_⟩
    ext a
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    have h := DFunLike.congr_fun hf (1 ⊗ₜ[k] a)
    simpa using h.trans (F.one_tmul_galoisDescend hF a).symm

end BialgHom

namespace BialgEquiv

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
variable [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
variable [IsGalois k L]

variable (e : L ⊗[k] A ≃ₐc[L] L ⊗[k] B)
variable (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
  e.toBialgHom (TensorProduct.map σ.toLinearMap LinearMap.id x) =
    TensorProduct.map σ.toLinearMap LinearMap.id (e.toBialgHom x))

omit [IsGalois k L] in
include he in
/-- The inverse of an equivariant bialgebra isomorphism is equivariant. -/
private theorem symm_equivariant (σ : L ≃ₐ[k] L) (x : L ⊗[k] B) :
    e.symm.toBialgHom (TensorProduct.map σ.toLinearMap LinearMap.id x) =
      TensorProduct.map σ.toLinearMap LinearMap.id (e.symm.toBialgHom x) := by
  apply EquivLike.injective e
  exact (e.apply_symm_apply _).trans <|
    ((he σ (e.symm x)).trans (congrArg _ (e.apply_symm_apply x))).symm

/-- Descent of a bialgebra isomorphism commuting with the scalar-factor Galois action. -/
noncomputable def galoisDescend : A ≃ₐc[k] B :=
  .ofBialgHom (e.toBialgHom.galoisDescend he)
    (e.symm.toBialgHom.galoisDescend (e.symm_equivariant he))
    (BialgHom.galoisDescend_comp_eq_id _ _ _ _ e.comp_symm)
    (BialgHom.galoisDescend_comp_eq_id _ _ _ _ e.symm_comp)

/-- The bialgebra morphism underlying a descended isomorphism is the descended morphism. -/
@[simp]
theorem galoisDescend_toBialgHom :
    (e.galoisDescend he).toBialgHom = e.toBialgHom.galoisDescend he :=
  (rfl)

/-- Extending a descended bialgebra isomorphism recovers the original isomorphism. -/
theorem map_galoisDescend :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (e.galoisDescend he).toBialgHom =
      e.toBialgHom := by
  rw [galoisDescend_toBialgHom, BialgHom.map_galoisDescend]

end BialgEquiv
