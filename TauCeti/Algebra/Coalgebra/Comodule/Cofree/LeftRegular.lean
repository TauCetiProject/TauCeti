/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular

/-!
# Functions under left translation

Let `H` be a Hopf algebra over a commutative semiring `R` and `M` an `R`-module. The cofree
comodule `TauCeti.Comodule.cofree R H M` on `M ⊗[R] H` reads a tensor as an `M`-valued function
on the group of points of `H`, acted on by right translation, `(a • F)(g) = F(g a)`. This file
puts on the same module the coaction for left translation by the inverse,
`(a • f)(g) = f(a⁻¹ g)`:

```text
m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎),
```

the left regular coaction `TauCeti.Comodule.leftRegularCoact` on the second factor
(`TauCeti.Comodule.leftTranslationCofree`). Its comodule laws are those of the general
construction `TauCeti.Comodule.leftTensor`, a comodule on the second factor tensored with a
module, which also gives the comodule laws of `TauCeti.Comodule.cofree`.

The antipode on the second factor, `F ↦ (id ⊗ S) F`, is inversion of the argument,
`F'(g) = F(g⁻¹)`. It intertwines the left translation coaction with the cofree coaction
(`TauCeti.Comodule.cofreeCoact_lTensor_antipode`), and for a commutative Hopf algebra, where the
antipode is an involution, also the cofree coaction with the left translation coaction
(`TauCeti.Comodule.leftTranslationCofreeCoact_lTensor_antipode`). Both are instances of
`TauCeti.Comodule.assoc_symm_comp_lTensor_comp_map`, applied to the corresponding intertwining
identities of the antipode on `H`. These are comodule morphisms,
`TauCeti.Comodule.leftTranslationCofreeAntipode` and
`TauCeti.Comodule.cofreeLeftTranslationAntipode`. It preserves evaluation at the identity,
the counit projection `TauCeti.Comodule.cofreeCounit`
(`TauCeti.Comodule.cofreeCounit_lTensor_antipode`).

Like `TauCeti.Comodule.cofree`, the structure is a named definition and not an instance: the
module `M ⊗[R] H` carries both coactions.

## Main declarations

* `TauCeti.Comodule.leftTranslationCofreeCoact`: the coaction
  `m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎)`.
* `TauCeti.Comodule.leftTranslationCofree`: the comodule structure on `M ⊗[R] H` that it defines.
* `LinearMap.leftTranslationCofreeMap`: functoriality in the coefficient module, `u ⊗ id`.
* `TauCeti.Comodule.cofreeCoact_lTensor_antipode` and
  `TauCeti.Comodule.leftTranslationCofreeCoact_lTensor_antipode`: the antipode exchanges the two
  coactions.
* `TauCeti.Comodule.leftTranslationCofreeAntipode` and
  `TauCeti.Comodule.cofreeLeftTranslationAntipode`: the antipode on the second factor as comodule
  morphisms between the two structures.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.3.
-/

public section

open scoped TensorProduct
open TensorProduct LinearMap

namespace TauCeti.Comodule

universe u v w

noncomputable section

variable {R : Type u} {H : Type v} [CommSemiring R]
variable (M : Type w) [AddCommMonoid M] [Module R M]

section Coaction

variable [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The coaction of left translation by the inverse on `M`-valued functions,
`m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎)`: the left regular coaction on the second factor, followed by
reassociation. -/
def leftTranslationCofreeCoact : M ⊗[R] H →ₗ[R] (M ⊗[R] H) ⊗[R] H :=
  (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M

/-- The left translation coaction is the left regular coaction on the second factor, followed by
reassociation. -/
theorem leftTranslationCofreeCoact_def :
    leftTranslationCofreeCoact R H M =
      (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M :=
  (rfl)

/-- The left translation coaction on a simple tensor. -/
@[simp]
theorem leftTranslationCofreeCoact_tmul (m : M) (h : H) :
    leftTranslationCofreeCoact R H M (m ⊗ₜ h) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H h) := by
  simp [leftTranslationCofreeCoact_def]

variable (R H) in
/-- The comodule structure on `M ⊗[R] H` for left translation by the inverse,
`(a • f)(g) = f(a⁻¹ g)`, with coaction `TauCeti.Comodule.leftTranslationCofreeCoact`. It is
`TauCeti.Comodule.leftTensor` for the left regular comodule `TauCeti.Comodule.leftRegular`.

It is not an instance: `M ⊗[R] H` also carries the cofree comodule structure
`TauCeti.Comodule.cofree`, for right translation. -/
@[instance_reducible]
def leftTranslationCofree : Comodule R H (M ⊗[R] H) :=
  letI := leftRegular R H
  leftTensor R H M H

/-- The coaction of `TauCeti.Comodule.leftTranslationCofree` is
`TauCeti.Comodule.leftTranslationCofreeCoact`. -/
@[simp]
theorem leftTranslationCofree_coact :
    letI := leftTranslationCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) = leftTranslationCofreeCoact R H M := by
  let := leftRegular R H
  rw [leftTranslationCofreeCoact_def, ← leftRegular_coact, ← leftTensorCoact_def]
  exact leftTensor_coact

/-- **Inversion turns left into right translation.** The antipode on the second factor carries
the left translation coaction to the cofree coaction:
`Δ_cofree ((id ⊗ S) t) = ((id ⊗ S) ⊗ id) (ρ_left t)`. -/
theorem cofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    cofreeCoact R H M ((HopfAlgebra.antipode R).lTensor M t) =
      ((HopfAlgebra.antipode R).lTensor M).rTensor H (leftTranslationCofreeCoact R H M t) := by
  have h : Coalgebra.comul ∘ₗ HopfAlgebra.antipode R =
      (HopfAlgebra.antipode R).rTensor H ∘ₗ leftRegularCoact R H :=
    LinearMap.ext comul_antipode_eq_rTensor_leftRegularCoact
  exact LinearMap.congr_fun (assoc_symm_comp_lTensor_comp_map h (LinearMap.id : M →ₗ[R] M)) t

variable (R H) in
/-- The antipode on the second factor, `F ↦ (id ⊗ S) F`, as a comodule morphism from the left
translation comodule to the cofree comodule on `M ⊗[R] H`. The two comodule structures live on
one type, so they are given explicitly. -/
def leftTranslationCofreeAntipode :
    @Hom R H (M ⊗[R] H) (M ⊗[R] H) _ _ _ _ _ _ (leftTranslationCofree R H M) _ _
      (cofree R H M) :=
  @Hom.mk R H (M ⊗[R] H) (M ⊗[R] H) _ _ _ _ _ _ (leftTranslationCofree R H M) _ _
    (cofree R H M) ((HopfAlgebra.antipode R).lTensor M) <| LinearMap.ext fun t ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_def,
        leftTranslationCofree_coact]
      exact (cofreeCoact_lTensor_antipode M t).symm

/-- The morphism `leftTranslationCofreeAntipode` applies the antipode to the second factor. -/
@[simp]
theorem leftTranslationCofreeAntipode_apply (t : M ⊗[R] H) :
    leftTranslationCofreeAntipode R H M t = (HopfAlgebra.antipode R).lTensor M t :=
  (rfl)

end Coaction

/-- The antipode on the second factor preserves the counit projection: inversion fixes the
identity point. -/
@[simp]
theorem cofreeCounit_lTensor_antipode [Semiring H] [HopfAlgebra R H] (t : M ⊗[R] H) :
    cofreeCounit R H M ((HopfAlgebra.antipode R).lTensor M t) = cofreeCounit R H M t := by
  rw [cofreeCounit_def, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.lTensor_comp_apply, HopfAlgebra.counit_comp_antipode]

section Commutative

variable [CommSemiring H] [HopfAlgebra R H]

/-- **Inversion turns right into left translation.** For a commutative Hopf algebra, the
antipode on the second factor carries the cofree coaction to the left translation coaction:
`ρ_left ((id ⊗ S) t) = ((id ⊗ S) ⊗ id) (Δ_cofree t)`. -/
theorem leftTranslationCofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    leftTranslationCofreeCoact R H M ((HopfAlgebra.antipode R).lTensor M t) =
      ((HopfAlgebra.antipode R).lTensor M).rTensor H (cofreeCoact R H M t) := by
  have h : leftRegularCoact R H ∘ₗ HopfAlgebra.antipode R =
      (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul :=
    LinearMap.ext leftRegularCoact_antipode
  exact LinearMap.congr_fun (assoc_symm_comp_lTensor_comp_map h (LinearMap.id : M →ₗ[R] M)) t

variable (R H) in
/-- For a commutative Hopf algebra, the antipode on the second factor, `F ↦ (id ⊗ S) F`, as a
comodule morphism from the cofree comodule to the left translation comodule on `M ⊗[R] H`. -/
def cofreeLeftTranslationAntipode :
    @Hom R H (M ⊗[R] H) (M ⊗[R] H) _ _ _ _ _ _ (cofree R H M) _ _
      (leftTranslationCofree R H M) :=
  @Hom.mk R H (M ⊗[R] H) (M ⊗[R] H) _ _ _ _ _ _ (cofree R H M) _ _
    (leftTranslationCofree R H M) ((HopfAlgebra.antipode R).lTensor M) <| LinearMap.ext fun t ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_def,
        leftTranslationCofree_coact]
      exact (leftTranslationCofreeCoact_lTensor_antipode M t).symm

/-- The morphism `cofreeLeftTranslationAntipode` applies the antipode to the second factor. -/
@[simp]
theorem cofreeLeftTranslationAntipode_apply (t : M ⊗[R] H) :
    cofreeLeftTranslationAntipode R H M t = (HopfAlgebra.antipode R).lTensor M t :=
  (rfl)

/-- For a commutative Hopf algebra, the antipode on the second factor is an involution: inverting
the argument of a function twice gives it back. -/
@[simp]
theorem lTensor_antipode_lTensor_antipode (t : M ⊗[R] H) :
    (HopfAlgebra.antipode R).lTensor M ((HopfAlgebra.antipode R).lTensor M t) = t := by
  rw [← LinearMap.lTensor_comp_apply]
  have h : HopfAlgebra.antipode R ∘ₗ HopfAlgebra.antipode R = (LinearMap.id : H →ₗ[R] H) :=
    LinearMap.ext fun x ↦ TauCeti.HopfAlgebra.antipode_antipode x
  rw [h, LinearMap.lTensor_id, LinearMap.id_apply]

end Commutative

end

end TauCeti.Comodule

namespace LinearMap

open TauCeti TauCeti.Comodule

variable {R : Type*} {H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {M : Type*} [AddCommMonoid M] [Module R M] {M' : Type*} [AddCommMonoid M'] [Module R M']

/-- **Functoriality in the coefficient module.** A linear map `u : M → M'` acts on functions
under left translation as `u ⊗ id`, a comodule morphism between the left translation comodules:
`TauCeti.Comodule.Hom.leftTensorMap` for the left regular comodule. -/
noncomputable def leftTranslationCofreeMap (u : M →ₗ[R] M') :
    @Hom R H (M ⊗[R] H) (M' ⊗[R] H) _ _ _ _ _ _ (leftTranslationCofree R H M) _ _
      (leftTranslationCofree R H M') :=
  letI := leftRegular R H
  (Hom.id R H H).leftTensorMap u

/-- The morphism `u.leftTranslationCofreeMap` is `u ⊗ id`. -/
@[simp]
theorem leftTranslationCofreeMap_apply (u : M →ₗ[R] M') (t : M ⊗[R] H) :
    u.leftTranslationCofreeMap (H := H) t = u.rTensor H t := by
  let _ := leftRegular R H
  rw [leftTranslationCofreeMap, Hom.leftTensorMap_apply, Hom.id_toLinearMap,
    ← LinearMap.rTensor_def]

end LinearMap
