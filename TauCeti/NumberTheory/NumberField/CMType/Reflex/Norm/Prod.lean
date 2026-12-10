/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.ProdRing
public import TauCeti.LinearAlgebra.Determinant.SMul.ProdRing
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Etale.Idempotent

/-!
# The reflex norm of a product of CM types

Let `Φ₁` and `Φ₂` be CM types on number fields `E₁` and `E₂`, and `k ⊆ ℂ` a subfield of finite
degree containing both reflex fields, so that it contains the reflex field `E₁* ⊔ E₂*` of the
product type `Φ = Φ₁ × Φ₂` on the CM algebra `E₁ × E₂` (`TauCeti.CMType.reflexField_prod`). The
reflex norm of `Φ` is the pair of the reflex norms of its components
(`TauCeti.CMType.reflexNorm_prod`):

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`, for `a ∈ k`,

as Milne states for `E = ∏ E_j` (*Complex Multiplication*, p.16).

If `V_j` is the representation of `E_j` over `k` with the type trace of `Φ_j`, then `V₁ × V₂`, with
`E₁ × E₂` acting componentwise, has the type trace of `Φ`. Both `V_j` have dimension `[k : ℚ] / 2`
over `E_j`: `V_j` has dimension `|Φ_j|` over `k` and `2 |Φ_j| = [E_j : ℚ]`
(`TauCeti.CMType.finrank_mul_two_eq_finrank`). So `V₁ × V₂` is free over `E₁ × E₂` and its
determinant is computed componentwise (`TauCeti.smulDet_prodModule`).

The same holds on `R`-points for every commutative `ℚ`-algebra `R`
(`TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`): under
`(E₁ × E₂) ⊗_ℚ R ≃ (E₁ ⊗_ℚ R) × (E₂ ⊗_ℚ R)`, for `a ∈ k ⊗_ℚ R`,

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`,

since the determinant after base change on `V₁ × V₂` is computed componentwise
(`TauCeti.prodLeft_smulDetBaseChange_prodModule`).

## Main results

* `TauCeti.CMType.trace_prodModule_eq_typeTrace_prod`: `V₁ × V₂` has the type trace of the product
  type.
* `TauCeti.CMType.finrank_eq_finrank_of_trace_eq_typeTrace`: `V₁` and `V₂` have the same rank.
* `TauCeti.CMType.reflexNorm_prod`: the reflex norm of a product type is the pair of the reflex
  norms of its components.
* `TauCeti.CMType.prodLeft_reflexNormBaseChange_prod`: the same on `R`-points.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

-- Number fields are étale over `ℚ`, hence so is `E₁ × E₂` (`TauCeti.Algebra.Etale.prod`), and the
-- reflex norms below are defined.
attribute [local instance] Algebra.Etale.of_isSeparable Algebra.FormallyUnramified.of_isSeparable

attribute [local instance] prodModule smulCommClass_prodModule isScalarTower_prodModule

section Representation

variable {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
  {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} {k : IntermediateField ℚ ℂ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E₁ V₁] [Module k V₁] [SMulCommClass E₁ k V₁]
  [AddCommGroup V₂] [Module E₂ V₂] [Module k V₂] [SMulCommClass E₂ k V₂]

/-- If `V₁` and `V₂` are representations of `E₁` and `E₂` over `k` with the type traces of `Φ₁`
and `Φ₂`, then `V₁ × V₂`, with `E₁ × E₂` acting componentwise, has the type trace of
`Φ₁ × Φ₂`. -/
theorem trace_prodModule_eq_typeTrace_prod [Module.Finite k V₁] [Module.Free k V₁]
    [Module.Finite k V₂] [Module.Free k V₂]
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
theorem finrank_eq_finrank_of_trace_eq_typeTrace [FiniteDimensional ℚ k] [FiniteDimensional k V₁]
    [Module ℚ V₁] [IsScalarTower ℚ E₁ V₁] [IsScalarTower ℚ k V₁] [FiniteDimensional k V₂]
    [Module ℚ V₂] [IsScalarTower ℚ E₂ V₂] [IsScalarTower ℚ k V₂]
    (hV₁ : ∀ c : E₁, (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c)
    (hV₂ : ∀ c : E₂, (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c) :
    Module.finrank E₁ V₁ = Module.finrank E₂ V₂ := by
  have := Φ₁.finrank_mul_two_eq_finrank hV₁
  have := Φ₂.finrank_mul_two_eq_finrank hV₂
  omega

end Representation

/-- **The reflex norm of a product of CM types** is the pair of the reflex norms of the
components: for CM types `Φ₁`, `Φ₂` on number fields and a subfield `k ⊆ ℂ` of finite degree
containing the reflex field of `Φ₁ × Φ₂`, `N_{k,Φ₁×Φ₂}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`. -/
theorem reflexNorm_prod {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (a : k) :
    (prod Φ₁ Φ₂).reflexNorm hk a =
      (Φ₁.reflexNorm ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) a,
        Φ₂.reflexNorm ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) a) := by
  -- Representations `V₁`, `V₂` of `E₁`, `E₂` over `k` with the type traces of `Φ₁`, `Φ₂`, on which
  -- the reflex norms are the determinants.
  obtain ⟨V₁, _, _, _, _, _, _, _, hV₁, hfin₁, hN₁⟩ := Φ₁.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk)
  obtain ⟨V₂, _, _, _, _, _, _, _, hV₂, hfin₂, hN₂⟩ := Φ₂.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk)
  have := hfin₁.2 ‹_›
  have := hfin₂.2 ‹_›
  rw [reflexNorm_eq_smulDet _ hk (V₁ × V₂) (trace_prodModule_eq_typeTrace_prod hV₁ hV₂),
    smulDet_prodModule (finrank_eq_finrank_of_trace_eq_typeTrace hV₁ hV₂), hN₁, hN₂]

/-- **The reflex norm of a product of CM types on `R`-points** is the pair of the reflex norms of
the components: for CM types `Φ₁`, `Φ₂` on number fields, a subfield `k ⊆ ℂ` of finite degree
containing the reflex field of `Φ₁ × Φ₂`, a commutative `ℚ`-algebra `R` and `a ∈ k ⊗_ℚ R`,
`N_{k,Φ₁×Φ₂}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))` under
`(E₁ × E₂) ⊗_ℚ R ≃ (E₁ ⊗_ℚ R) × (E₂ ⊗_ℚ R)`. On `R = ℚ` this is
`TauCeti.CMType.reflexNorm_prod`. -/
theorem prodLeft_reflexNormBaseChange_prod {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    TensorProduct.prodLeft ℚ ℚ E₁ E₂ R ((prod Φ₁ Φ₂).reflexNormBaseChange hk R a) =
      (Φ₁.reflexNormBaseChange ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk) R a,
        Φ₂.reflexNormBaseChange ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk) R a) := by
  obtain ⟨V₁, _, _, _, _, _, _, _, hV₁, hfin₁, -⟩ := Φ₁.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_left Φ₁ Φ₂).trans hk)
  obtain ⟨V₂, _, _, _, _, _, _, _, hV₂, hfin₂, -⟩ := Φ₂.exists_reflexNorm_eq_smulDet
    ((reflexField_le_reflexField_prod_right Φ₁ Φ₂).trans hk)
  have := hfin₁.2 ‹_›
  have := hfin₂.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange _ hk R (V₁ × V₂)
      (trace_prodModule_eq_typeTrace_prod hV₁ hV₂),
    reflexNormBaseChange_eq_smulDetBaseChange _ _ R V₁ hV₁,
    reflexNormBaseChange_eq_smulDetBaseChange _ _ R V₂ hV₂,
    prodLeft_smulDetBaseChange_prodModule (finrank_eq_finrank_of_trace_eq_typeTrace hV₁ hV₂)]

end TauCeti.CMType
