/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.Periodicity
public import TauCeti.Analysis.CStarAlgebra.Cone.KOneSuspension
public import TauCeti.Analysis.CStarAlgebra.Cone.MinTensor
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unital

/-!
# External products with `K₁`

Let `A` and `B` be C⋆-algebras, `A ⊗min B` their minimal (spatial) tensor product, and write `SA`
for the suspension. `TauCeti.UnitizationKZero.externalProduct` is the external product
`K₀(A) × K₀(B) → K₀(A ⊗min B)`. This file constructs the external products in which one or both
factors have degree one,

* `K₁(A) × K₀(B) → K₁(A ⊗min B)` (`TauCeti.UnitizationKOne.externalProductKZero`),
* `K₀(A) × K₁(B) → K₁(A ⊗min B)` (`TauCeti.UnitizationKZero.externalProductKOne`),
* `K₁(A) × K₁(B) → K₀(A ⊗min B)` (`TauCeti.UnitizationKOne.externalProduct`),

from the even one by suspension. `K₁` is a multiplicative group in this library, so the products are
biadditive maps on `Additive (UnitizationKOne ℂ A)`, and a star homomorphism `φ` acts on it by
`(UnitizationKOne.map φ).toAdditive`.

## Conventions

Let `θ : K₁(D) ≃ K₀(SD)` be the index map of the cone extension
(`TauCeti.UnitizationKOne.suspensionEquiv`) and `b : K₀(D) ≃ K₁(SD)` the positive Bott isomorphism
(`TauCeti.UnitizationKZero.bottEquiv`). Up to the identifications `SA ⊗min B ≃ S(A ⊗min B)` and
`A ⊗min SB ≃ S(A ⊗min B)` of `TauCeti.CStarSuspension.minTensorLeftEquiv` and
`TauCeti.CStarSuspension.minTensorRightEquiv`, the products are characterized by

* `θ(x × y) = θ(x) × y` for `x ∈ K₁(A)`, `y ∈ K₀(B)`,
* `θ(x × y) = x × θ(y)` for `x ∈ K₀(A)`, `y ∈ K₁(B)`,
* `b(x × y) = θ(x) × y` for `x ∈ K₁(A)`, `y ∈ K₁(B)`.

The last line fixes the sign of the product `K₁ × K₁`: the suspension coordinate is taken from the
*left* factor. `TauCeti.UnitizationKOne.map_externalProduct_bott_bott` in
`TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.Bott` records the resulting normalization.

## Main statements

* `TauCeti.UnitizationKOne.map_externalProductKZero`,
  `TauCeti.UnitizationKZero.map_externalProductKOne`,
  `TauCeti.UnitizationKOne.map_externalProduct`: naturality in both variables.
* `TauCeti.UnitizationKOne.externalProductKZero_projectionClass`,
  `TauCeti.UnitizationKZero.projectionClass_externalProductKOne`: the product with the class of a
  projection `p` is induced by `a ↦ a ⊗ p`, respectively `b ↦ p ⊗ b`.
* `TauCeti.UnitizationKZero.projectionClass_externalProductKOne_ofUnits`,
  `TauCeti.UnitizationKOne.externalProductKZero_ofUnits_projectionClass`: over unital algebras,
  `[p] × [w] = [p ⊗ w + (1 - p) ⊗ 1]` for a projection `p` and a unit `w`, and its mirror image.
* `TauCeti.UnitizationKZero.map_lid_externalProductKOne`,
  `TauCeti.UnitizationKOne.map_rid_externalProductKZero`: the class of `1 : ℂ` is a unit.
* `TauCeti.UnitizationKZero.map_comm_externalProductKOne`: the flip exchanges the products
  `K₀ × K₁` and `K₁ × K₀`.
* `TauCeti.UnitizationKOne.map_assoc_externalProductKZero`,
  `TauCeti.UnitizationKZero.map_assoc_externalProductKZero_externalProductKOne`,
  `TauCeti.UnitizationKZero.map_assoc_externalProductKOne`: associativity with one odd factor.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Section 23.1.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open CStarTensorProduct CStarSuspension

variable {A A' B B' C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra C]

namespace UnitizationKOne

section KZero

variable (A B) in
/-- **The external product `K₁(A) × K₀(B) → K₁(A ⊗min B)`.** Under the isomorphisms
`θ : K₁(D) ≃ K₀(SD)` it is the external product `K₀(SA) × K₀(B) → K₀(SA ⊗min B)` of
`TauCeti.UnitizationKZero.externalProduct`, with `SA ⊗min B` identified with `S(A ⊗min B)`
(`TauCeti.UnitizationKOne.suspensionEquiv_externalProductKZero`). -/
def externalProductKZero :
    Additive (UnitizationKOne ℂ A) →+ UnitizationKZero ℂ B →+
      Additive (UnitizationKOne ℂ (MinTensorProduct A B)) :=
  ((UnitizationKZero.externalProduct (CStarSuspension A) B).comp
    (suspensionEquiv A).toAddMonoidHom).compr₂
      ((suspensionEquiv _).symm.toAddMonoidHom.comp
        (UnitizationKZero.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom))

/-- The characterization of the product `K₁(A) × K₀(B) → K₁(A ⊗min B)`: `θ(x × y) = θ(x) × y`. -/
theorem suspensionEquiv_externalProductKZero (x : Additive (UnitizationKOne ℂ A))
    (y : UnitizationKZero ℂ B) :
    suspensionEquiv _ (externalProductKZero A B x y) =
      UnitizationKZero.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom
        (UnitizationKZero.externalProduct _ B (suspensionEquiv A x) y) :=
  (suspensionEquiv _).apply_symm_apply _

/-- **Naturality** of the product `K₁(A) × K₀(B) → K₁(A ⊗min B)`. -/
theorem map_externalProductKZero (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B')
    (x : Additive (UnitizationKOne ℂ A)) (y : UnitizationKZero ℂ B) :
    (map (MinTensorProduct.map φ ψ)).toAdditive (externalProductKZero A B x y) =
      externalProductKZero A' B' ((map φ).toAdditive x) (UnitizationKZero.map ψ y) := by
  apply (suspensionEquiv _).injective
  rw [suspensionEquiv_map, suspensionEquiv_externalProductKZero,
    suspensionEquiv_externalProductKZero, suspensionEquiv_map,
    ← UnitizationKZero.map_externalProduct, UnitizationKZero.map_map, UnitizationKZero.map_map,
    minTensorLeftEquiv_comp_map]

/-- The product `K₁(A) × K₀(B) → K₁(A ⊗min B)` with the class of a projection `q : B` is induced by
the star homomorphism `a ↦ a ⊗ q`. -/
theorem externalProductKZero_projectionClass (x : Additive (UnitizationKOne ℂ A)) {q : B}
    (hq : IsStarProjection q) :
    externalProductKZero A B x (UnitizationKZero.projectionClass ℂ hq) =
      (map (MinTensorProduct.tmulProjection hq)).toAdditive x := by
  apply (suspensionEquiv _).injective
  rw [suspensionEquiv_externalProductKZero, suspensionEquiv_map,
    UnitizationKZero.externalProduct_projectionClass, UnitizationKZero.map_map]
  congr 2
  ext f t
  simp

/-- **Right unit.** The class of `1 : ℂ` is a right unit for the external product, under
`A ⊗min ℂ ≃ A`. -/
theorem map_rid_externalProductKZero (x : Additive (UnitizationKOne ℂ A)) :
    (map (MinTensorProduct.ridStarAlgEquiv A).toNonUnitalStarAlgHom).toAdditive
      (externalProductKZero A ℂ x (UnitizationKZero.projectionClass ℂ (.one ℂ))) = x := by
  rw [externalProductKZero_projectionClass, toAdditive_map_map,
    MinTensorProduct.ridStarAlgEquiv_comp_tmulProjection_one, toAdditive_map_id]

/-- **The product `K₁(A) × K₀(B) → K₁(A ⊗min B)` on representatives**: over unital `A` and `B`, the
class of a unit `w` times the class of a projection `q` is the class of the unit
`w ⊗ q + 1 ⊗ (1 - q) = 1 + (w - 1) ⊗ q`. -/
theorem externalProductKZero_ofUnits_projectionClass {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {w : Aˣ} {q : B} (hq : IsStarProjection q) {v : (MinTensorProduct A B)ˣ}
    (hv : (v : MinTensorProduct A B) = 1 + of (minCStarTensorNorm A B) (((w : A) - 1) ⊗ₜ q)) :
    externalProductKZero A B (.ofMul (ofUnits ℂ A w)) (UnitizationKZero.projectionClass ℂ hq) =
      .ofMul (ofUnits ℂ _ v) := by
  rw [externalProductKZero_projectionClass, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    map_ofUnits_of_coe_eq (v := v) _ (by simpa using hv)]

/-- **Associativity** of the external products `K₁ × K₀ × K₀ → K₁`. -/
theorem map_assoc_externalProductKZero (x : Additive (UnitizationKOne ℂ A))
    (y : UnitizationKZero ℂ B) (z : UnitizationKZero ℂ C) :
    (map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).toAdditive
        (externalProductKZero _ C (externalProductKZero A B x y) z) =
      externalProductKZero A _ x (UnitizationKZero.externalProduct B C y z) := by
  apply (suspensionEquiv _).injective
  rw [suspensionEquiv_map, suspensionEquiv_externalProductKZero,
    suspensionEquiv_externalProductKZero, suspensionEquiv_externalProductKZero,
    ← UnitizationKZero.map_assoc_externalProduct,
    UnitizationKZero.map_map (minTensorLeftEquiv A _).toNonUnitalStarAlgHom,
    ← minTensorLeftEquiv_assoc,
    ← UnitizationKZero.map_map, ← UnitizationKZero.map_map,
    UnitizationKZero.map_externalProduct, UnitizationKZero.map_id, AddMonoidHom.id_apply]

end KZero

end UnitizationKOne

namespace UnitizationKZero

section KOne

variable (A B) in
/-- **The external product `K₀(A) × K₁(B) → K₁(A ⊗min B)`.** Under the isomorphisms
`θ : K₁(D) ≃ K₀(SD)` it is the external product `K₀(A) × K₀(SB) → K₀(A ⊗min SB)` of
`TauCeti.UnitizationKZero.externalProduct`, with `A ⊗min SB` identified with `S(A ⊗min B)`
(`TauCeti.UnitizationKZero.suspensionEquiv_externalProductKOne`). -/
def externalProductKOne :
    UnitizationKZero ℂ A →+ Additive (UnitizationKOne ℂ B) →+
      Additive (UnitizationKOne ℂ (MinTensorProduct A B)) :=
  ((externalProduct A (CStarSuspension B)).compl₂
    (UnitizationKOne.suspensionEquiv B).toAddMonoidHom).compr₂
      ((UnitizationKOne.suspensionEquiv _).symm.toAddMonoidHom.comp
        (map (minTensorRightEquiv A B).toNonUnitalStarAlgHom))

/-- The characterization of the product `K₀(A) × K₁(B) → K₁(A ⊗min B)`: `θ(x × y) = x × θ(y)`. -/
theorem suspensionEquiv_externalProductKOne (x : UnitizationKZero ℂ A)
    (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKOne.suspensionEquiv _ (externalProductKOne A B x y) =
      map (minTensorRightEquiv A B).toNonUnitalStarAlgHom
        (externalProduct A _ x (UnitizationKOne.suspensionEquiv B y)) :=
  (UnitizationKOne.suspensionEquiv _).apply_symm_apply _

/-- **Naturality** of the product `K₀(A) × K₁(B) → K₁(A ⊗min B)`. -/
theorem map_externalProductKOne (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : UnitizationKZero ℂ A)
    (y : Additive (UnitizationKOne ℂ B)) :
    (UnitizationKOne.map (MinTensorProduct.map φ ψ)).toAdditive (externalProductKOne A B x y) =
      externalProductKOne A' B' (map φ x) ((UnitizationKOne.map ψ).toAdditive y) := by
  apply (UnitizationKOne.suspensionEquiv _).injective
  rw [UnitizationKOne.suspensionEquiv_map, suspensionEquiv_externalProductKOne,
    suspensionEquiv_externalProductKOne, UnitizationKOne.suspensionEquiv_map, ← map_externalProduct,
    map_map, map_map, minTensorRightEquiv_comp_map]

/-- The product `K₀(A) × K₁(B) → K₁(A ⊗min B)` with the class of a projection `p : A` is induced by
the star homomorphism `b ↦ p ⊗ b`. -/
theorem projectionClass_externalProductKOne {p : A} (hp : IsStarProjection p)
    (y : Additive (UnitizationKOne ℂ B)) :
    externalProductKOne A B (projectionClass ℂ hp) y =
      (UnitizationKOne.map (MinTensorProduct.projectionTmul hp)).toAdditive y := by
  apply (UnitizationKOne.suspensionEquiv _).injective
  rw [suspensionEquiv_externalProductKOne, UnitizationKOne.suspensionEquiv_map,
    projectionClass_externalProduct, map_map]
  congr 2
  ext f t
  simp

/-- **Left unit.** The class of `1 : ℂ` is a left unit for the external product, under
`ℂ ⊗min B ≃ B`. -/
theorem map_lid_externalProductKOne (y : Additive (UnitizationKOne ℂ B)) :
    (UnitizationKOne.map (MinTensorProduct.lidStarAlgEquiv B).toNonUnitalStarAlgHom).toAdditive
      (externalProductKOne ℂ B (projectionClass ℂ (.one ℂ)) y) = y := by
  rw [projectionClass_externalProductKOne, UnitizationKOne.toAdditive_map_map,
    MinTensorProduct.lidStarAlgEquiv_comp_projectionTmul_one,
    UnitizationKOne.toAdditive_map_id]

/-- **The product `K₀(A) × K₁(B) → K₁(A ⊗min B)` on representatives**: over unital `A` and `B`, the
class of a projection `p` times the class of a unit `w` is the class of the unit
`p ⊗ w + (1 - p) ⊗ 1 = 1 + p ⊗ (w - 1)`. -/
theorem projectionClass_externalProductKOne_ofUnits {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {p : A} (hp : IsStarProjection p) {w : Bˣ} {v : (MinTensorProduct A B)ˣ}
    (hv : (v : MinTensorProduct A B) = 1 + of (minCStarTensorNorm A B) (p ⊗ₜ ((w : B) - 1))) :
    externalProductKOne A B (projectionClass ℂ hp) (.ofMul (UnitizationKOne.ofUnits ℂ B w)) =
      .ofMul (UnitizationKOne.ofUnits ℂ _ v) := by
  rw [projectionClass_externalProductKOne, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    UnitizationKOne.map_ofUnits_of_coe_eq (v := v) _ (by simpa using hv)]

/-- **Commutativity.** The flip `A ⊗min B → B ⊗min A` exchanges the external products
`K₀(A) × K₁(B) → K₁(A ⊗min B)` and `K₁(B) × K₀(A) → K₁(B ⊗min A)`. -/
theorem map_comm_externalProductKOne (x : UnitizationKZero ℂ A)
    (y : Additive (UnitizationKOne ℂ B)) :
    (UnitizationKOne.map (commHom (minCStarTensorNorm_comm (A := A) (B := B)))).toAdditive
        (externalProductKOne A B x y) =
      UnitizationKOne.externalProductKZero B A y x := by
  apply (UnitizationKOne.suspensionEquiv _).injective
  rw [UnitizationKOne.suspensionEquiv_map, suspensionEquiv_externalProductKOne,
    UnitizationKOne.suspensionEquiv_externalProductKZero, ← map_comm_externalProduct, map_map,
    map_map]
  congr 2
  exact starAlgHom_ext fun a f ↦ by ext t; simp

/-- **Associativity** of the external products `K₀ × K₁ × K₀ → K₁`. -/
theorem map_assoc_externalProductKZero_externalProductKOne (x : UnitizationKZero ℂ A)
    (y : Additive (UnitizationKOne ℂ B)) (z : UnitizationKZero ℂ C) :
    (UnitizationKOne.map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).toAdditive
        (UnitizationKOne.externalProductKZero _ C (externalProductKOne A B x y) z) =
      externalProductKOne A _ x (UnitizationKOne.externalProductKZero B C y z) := by
  have h' := congr(map $(minTensorLeftEquiv_minTensorRightEquiv_assoc A B C) (externalProduct _ C
    (externalProduct A _ x (UnitizationKOne.suspensionEquiv B y)) z))
  simp only [map_comp, AddMonoidHom.comp_apply, map_externalProduct, map_id,
    AddMonoidHom.id_apply, map_assoc_externalProduct] at h'
  apply (UnitizationKOne.suspensionEquiv _).injective
  rw [UnitizationKOne.suspensionEquiv_map, UnitizationKOne.suspensionEquiv_externalProductKZero,
    suspensionEquiv_externalProductKOne, suspensionEquiv_externalProductKOne,
    UnitizationKOne.suspensionEquiv_externalProductKZero, h']

/-- **Associativity** of the external products `K₀ × K₀ × K₁ → K₁`. -/
theorem map_assoc_externalProductKOne (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B)
    (z : Additive (UnitizationKOne ℂ C)) :
    (UnitizationKOne.map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).toAdditive
        (externalProductKOne _ C (externalProduct A B x y) z) =
      externalProductKOne A _ x (externalProductKOne B C y z) := by
  have h' := congr(map $(minTensorRightEquiv_assoc A B C)
    (externalProduct _ _ (externalProduct A B x y) (UnitizationKOne.suspensionEquiv C z)))
  simp only [map_comp, AddMonoidHom.comp_apply, map_externalProduct, map_id,
    AddMonoidHom.id_apply, map_assoc_externalProduct] at h'
  apply (UnitizationKOne.suspensionEquiv _).injective
  rw [UnitizationKOne.suspensionEquiv_map, suspensionEquiv_externalProductKOne,
    suspensionEquiv_externalProductKOne, suspensionEquiv_externalProductKOne, h']

end KOne

end UnitizationKZero

namespace UnitizationKOne

variable (A B) in
/-- **The external product `K₁(A) × K₁(B) → K₀(A ⊗min B)`.** Under `θ : K₁(A) ≃ K₀(SA)` and the
positive Bott isomorphism `b : K₀(D) ≃ K₁(SD)` it is the external product
`K₀(SA) × K₁(B) → K₁(SA ⊗min B)`, with `SA ⊗min B` identified with `S(A ⊗min B)`
(`TauCeti.UnitizationKOne.bott_externalProduct`). -/
def externalProduct :
    Additive (UnitizationKOne ℂ A) →+ Additive (UnitizationKOne ℂ B) →+
      UnitizationKZero ℂ (MinTensorProduct A B) :=
  ((UnitizationKZero.externalProductKOne (CStarSuspension A) B).comp
    (suspensionEquiv A).toAddMonoidHom).compr₂
      ((UnitizationKZero.bottEquiv _).symm.toAddMonoidHom.comp
        (map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).toAdditive)

/-- The characterization of the product `K₁(A) × K₁(B) → K₀(A ⊗min B)`: `b(x × y) = θ(x) × y`. -/
theorem bott_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKZero.bott (externalProduct A B x y) =
      (map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).toAdditive
        (UnitizationKZero.externalProductKOne _ B (suspensionEquiv A x) y) :=
  UnitizationKZero.bott_bottEquiv_symm_apply _

/-- **Naturality** of the product `K₁(A) × K₁(B) → K₀(A ⊗min B)`. -/
theorem map_externalProduct (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B')
    (x : Additive (UnitizationKOne ℂ A)) (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKZero.map (MinTensorProduct.map φ ψ) (externalProduct A B x y) =
      externalProduct A' B' ((map φ).toAdditive x) ((map ψ).toAdditive y) := by
  apply (UnitizationKZero.bott_bijective _).1
  rw [UnitizationKZero.bott_map, bott_externalProduct, bott_externalProduct, suspensionEquiv_map,
    ← UnitizationKZero.map_externalProductKOne, toAdditive_map_map, toAdditive_map_map,
    minTensorLeftEquiv_comp_map]

end UnitizationKOne

end TauCeti
