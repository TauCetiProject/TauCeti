/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.ProdRing
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Quotient
import TauCeti.RingTheory.TensorProduct.Pi

/-!
# The reflex norm of a product of CM types

Let `Φ₁` and `Φ₂` be CM types on finite étale `ℚ`-algebras `E₁` and `E₂`, such as CM fields or
finite products of them, and `k ⊆ ℂ` a subfield containing both reflex fields, so that it contains
the reflex field `E₁* ⊔ E₂*` of the product type `Φ = Φ₁ × Φ₂` on `E₁ × E₂`
(`TauCeti.CMType.reflexField_prod`). The reflex norm of `Φ` is the pair of the reflex norms of its
components (`TauCeti.CMType.reflexNorm_prod`):

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`, for `a ∈ k`,

as Milne states for `E = ∏ E_j` (*Complex Multiplication*, p.16).

The same holds on `R`-points for every commutative `ℚ`-algebra `R`
(`TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`): under
`(E₁ × E₂) ⊗_ℚ R ≃ (E₁ ⊗_ℚ R) × (E₂ ⊗_ℚ R)`, for `a ∈ k ⊗_ℚ R`,

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`.

These are the case of two factors of `TauCeti.CMType.map_reflexNorm` and
`TauCeti.CMType.map_reflexNormBaseChange`, applied to the two projections.

If `V_j` is the representation of `E_j` over `k` with the type trace of `Φ_j`, then `V₁ × V₂`, with
`E₁ × E₂` acting componentwise, is the representation with the type trace of `Φ`. If the `E_j` are
number fields and `k` has finite degree, then both `V_j` have dimension `[k : ℚ] / 2` over `E_j`.

## Main results

* `TauCeti.CMType.trace_prodModule_eq_typeTrace_prod`: `V₁ × V₂` has the type trace of the product
  type.
* `TauCeti.CMType.finrank_eq_finrank_of_trace_eq_typeTrace`: for number fields `E₁`, `E₂` and `k`
  of finite degree, `V₁` and `V₂` have the same rank.
* `TauCeti.CMType.reflexNorm_prod`: the reflex norm of a product type is the pair of the reflex
  norms of its components.
* `TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`: the same on `R`-points.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

attribute [local instance] prodModule smulCommClass_prodModule isScalarTower_prodModule

section Representation

variable {k : IntermediateField ℚ ℂ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- If `V₁` and `V₂` are representations of `E₁` and `E₂` over `k` with the type traces of `Φ₁`
and `Φ₂`, then `V₁ × V₂`, with `E₁ × E₂` acting componentwise, has the type trace of
`Φ₁ × Φ₂`. -/
theorem trace_prodModule_eq_typeTrace_prod {E₁ E₂ : Type*} [CommRing E₁] [Finite (E₁ →+* ℂ)]
    [CommRing E₂] [Finite (E₂ →+* ℂ)] {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} [Module E₁ V₁]
    [SMulCommClass E₁ k V₁] [Module E₂ V₂] [SMulCommClass E₂ k V₂] [Module.Finite k V₁]
    [Module.Finite k V₂]
    (hV₁ : ∀ c : E₁, (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c)
    (hV₂ : ∀ c : E₂, (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c)
    (c : E₁ × E₂) :
    (LinearMap.trace k (V₁ × V₂) (DistribSMul.toLinearMap k (V₁ × V₂) c) : ℂ) =
      (prod Φ₁ Φ₂).typeTrace c := by
  obtain ⟨c₁, c₂⟩ := c
  have h : DistribSMul.toLinearMap k (V₁ × V₂) (c₁, c₂) =
      (DistribSMul.toLinearMap k V₁ c₁).prodMap (DistribSMul.toLinearMap k V₂ c₂) :=
    LinearMap.ext fun v ↦ prodModule_smul (c₁, c₂) v
  simp [h, LinearMap.trace_prodMap', typeTrace_prod, hV₁, hV₂]

/-- Representations `V₁` and `V₂` of `E₁` and `E₂` over the same `k` of finite degree, with the
type traces of `Φ₁` and `Φ₂`, have the same rank `[k : ℚ] / 2` over `E₁` and `E₂`. -/
theorem finrank_eq_finrank_of_trace_eq_typeTrace {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} [Module E₁ V₁]
    [SMulCommClass E₁ k V₁] [Module E₂ V₂] [SMulCommClass E₂ k V₂] [FiniteDimensional ℚ k]
    [Module ℚ V₁] [IsScalarTower ℚ E₁ V₁] [IsScalarTower ℚ k V₁] [Module ℚ V₂]
    [IsScalarTower ℚ E₂ V₂] [IsScalarTower ℚ k V₂]
    (hV₁ : ∀ c : E₁, (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c)
    (hV₂ : ∀ c : E₂, (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c) :
    Module.finrank E₁ V₁ = Module.finrank E₂ V₂ := by
  have := Φ₁.finrank_mul_two_eq_finrank hV₁
  have := Φ₂.finrank_mul_two_eq_finrank hV₂
  omega

end Representation

/-- **The reflex norm of a product of CM types** is the pair of the reflex norms of the
components: for CM types `Φ₁`, `Φ₂` on finite étale `ℚ`-algebras, such as finite products of CM
fields, and a subfield `k ⊆ ℂ` containing the reflex field of `Φ₁ × Φ₂`,
`N_{k,Φ₁×Φ₂}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`. -/
theorem reflexNorm_prod {E₁ E₂ : Type*} [CommRing E₁] [Algebra ℚ E₁] [Module.Finite ℚ E₁]
    [Algebra.Etale ℚ E₁] [CommRing E₂] [Algebra ℚ E₂] [Module.Finite ℚ E₂] [Algebra.Etale ℚ E₂]
    (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ}
    (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (a : k) :
    (prod Φ₁ Φ₂).reflexNorm hk a =
      (Φ₁.reflexNorm ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) a,
        Φ₂.reflexNorm ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) a) := by
  -- `Φ₁` and `Φ₂` are the types that `Φ₁ × Φ₂` induces along the two projections.
  refine Prod.ext ?_ ?_
  · simpa using (prod Φ₁ Φ₂).map_reflexNorm hk (f := .fst E₁ E₂) Prod.fst_surjective a
  · simpa using (prod Φ₁ Φ₂).map_reflexNorm hk (f := .snd E₁ E₂) Prod.snd_surjective a

/-- **The reflex norm of a product of CM types on `R`-points** is the pair of the reflex norms of
the components: for CM types `Φ₁`, `Φ₂` on finite étale `ℚ`-algebras, such as finite products of CM
fields, a subfield `k ⊆ ℂ` containing the reflex field of `Φ₁ × Φ₂`, a commutative `ℚ`-algebra `R`
and `a ∈ k ⊗_ℚ R`,
`N_{k,Φ₁×Φ₂}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))` under
`(E₁ × E₂) ⊗_ℚ R ≃ (E₁ ⊗_ℚ R) × (E₂ ⊗_ℚ R)`. On `R = ℚ` this is
`TauCeti.CMType.reflexNorm_prod`. -/
theorem prodLeft_reflexNormBaseChange_prod {E₁ E₂ : Type*} [CommRing E₁] [Algebra ℚ E₁]
    [Module.Finite ℚ E₁] [Algebra.Etale ℚ E₁] [CommRing E₂] [Algebra ℚ E₂] [Module.Finite ℚ E₂]
    [Algebra.Etale ℚ E₂] (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ}
    (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    TensorProduct.prodLeft ℚ ℚ E₁ E₂ R ((prod Φ₁ Φ₂).reflexNormBaseChange hk R a) =
      (Φ₁.reflexNormBaseChange ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) R a,
        Φ₂.reflexNormBaseChange ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) R a) := by
  -- The components of `prodLeft` are the base changes of the two projections.
  rw [← Algebra.TensorProduct.prodLeft_toLinearEquiv, AlgEquiv.toLinearEquiv_apply]
  refine Prod.ext ?_ ?_
  · have h : (RingHom.fst E₁ E₂).toRatAlgHom = AlgHom.fst ℚ E₁ E₂ := AlgHom.ext fun _ ↦ by simp
    rw [Algebra.TensorProduct.prodLeft_apply_fst, ← h]
    simpa using (prod Φ₁ Φ₂).map_reflexNormBaseChange hk (f := .fst E₁ E₂) Prod.fst_surjective R a
  · have h : (RingHom.snd E₁ E₂).toRatAlgHom = AlgHom.snd ℚ E₁ E₂ := AlgHom.ext fun _ ↦ by simp
    rw [Algebra.TensorProduct.prodLeft_apply_snd, ← h]
    simpa using (prod Φ₁ Φ₂).map_reflexNormBaseChange hk (f := .snd E₁ E₂) Prod.snd_surjective R a

end TauCeti.CMType
