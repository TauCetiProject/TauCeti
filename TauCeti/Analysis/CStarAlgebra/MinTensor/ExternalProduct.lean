/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.KTheory
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.ProjectionClass
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.TensorProduct
import TauCeti.Algebra.Star.StarAlgHom

/-!
# The external product in operator `K₀`

For C⋆-algebras `A` and `B`, unital or not, this file constructs the external product

`K₀(A) × K₀(B) → K₀(A ⊗min B)`,

the biadditive map with `[p] × [q] = [p ⊗ q]` on classes of projections. It is natural for star
homomorphisms, associative and commutative up to the associator and the flip of the minimal tensor
product, and the class of `1 : ℂ` is a unit for it.

## Construction

On Grothendieck groups of projection monoids the product is the Kronecker product of matrix
projections (`TauCeti.ProjectionKZero.tensor`) followed by the map induced by `A ⊗[ℂ] B → A ⊗min B`.
This settles the unital case. In general `K₀(A)` is the kernel of `K₀(A⁺) → K₀(ℂ)`, where `A⁺` is
the unitization. The unitization extensions are split, so `K₀(A ⊗min B) → K₀(A⁺ ⊗min B⁺)` is
injective, and its image consists of the elements that vanish in `K₀(ℂ ⊗min B⁺)` and in
`K₀(A⁺ ⊗min ℂ)` (`TauCeti.UnitizationKZero.range_map_minTensorProductMap`). By naturality the
product over the unitizations of `x ∈ K₀(A)` and `y ∈ K₀(B)` vanishes in both, and `x × y` is its
preimage in `K₀(A ⊗min B)`.

## Main definitions

* `TauCeti.ProjectionKZero.externalProduct A B`: the product on classes of projections.
* `TauCeti.UnitizationKZero.externalProduct A B`: the product on operator `K₀`-groups.

## Main statements

* `TauCeti.UnitizationKZero.externalProduct_ofProjectionKZero`,
  `TauCeti.UnitizationKZero.unitalEquiv_externalProduct`: the two products agree on classes of
  projections, and for unital algebras.
* `TauCeti.UnitizationKZero.map_externalProduct`: naturality.
* `TauCeti.UnitizationKZero.map_comm_externalProduct`,
  `TauCeti.UnitizationKZero.map_assoc_externalProduct`: commutativity and associativity.
* `TauCeti.UnitizationKZero.externalProduct_projectionClass`: the product with the class of a
  projection `q` is induced by `a ↦ a ⊗ q`.
* `TauCeti.UnitizationKZero.map_lid_externalProduct`,
  `TauCeti.UnitizationKZero.map_rid_externalProduct`: the class of `1 : ℂ` is a unit.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Section 23.1.
-/

public section

noncomputable section

open Matrix Algebra TensorProduct
open scoped Kronecker StarRing

namespace TauCeti

open CStarTensorProduct

variable {A A' B B' C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra C]

namespace ProjectionKZero

variable {m n : Type*} [Fintype m] [Fintype n]

variable (A B) in
/-- **The external product of `K₀`-classes of projections.** The biadditive map
`K₀(A) × K₀(B) → K₀(A ⊗min B)`, `([p], [q]) ↦ [p ⊗ q]`, on Grothendieck groups of projection
monoids. For unital `A` and `B` these groups are the operator `K₀`-groups. For arbitrary C⋆-algebras
see `TauCeti.UnitizationKZero.externalProduct`. -/
def externalProduct :
    ProjectionKZero A →+ ProjectionKZero B →+ ProjectionKZero (MinTensorProduct A B) :=
  (tensor ℂ A B).compr₂ (map (.ofClass (of (minCStarTensorNorm A B))))

/-- The external product of `K₀`-classes of projections is their tensor product
`TauCeti.ProjectionKZero.tensor` followed by the map induced by `A ⊗[ℂ] B → A ⊗min B`. -/
theorem externalProduct_apply (x : ProjectionKZero A) (y : ProjectionKZero B) :
    externalProduct A B x y =
      map (.ofClass (of (minCStarTensorNorm A B))) (tensor ℂ A B x y) := by
  rw [externalProduct, AddMonoidHom.compr₂_apply]

/-- The external product of `[p]` and `[q]` is the class of the Kronecker product `p ⊗ q`. -/
theorem externalProduct_of_mk {p : Matrix m m A} {q : Matrix n n B} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    externalProduct A B (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp))
        (GrothendieckAddGroup.of (ProjectionMonoid.mk q hq)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk
        ((p ⊗ₖₜ[ℂ] q).map (of (minCStarTensorNorm A B)))
        ((hp.kroneckerTMul ℂ hq).matrix_map _)) := by
  rw [externalProduct_apply, tensor_of_mk, map_of_mk]
  simp only [NonUnitalStarRingHom.coe_ofClass]

/-- **Naturality** of the external product of `K₀`-classes of projections. -/
theorem map_externalProduct (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : ProjectionKZero A)
    (y : ProjectionKZero B) :
    map (.ofClass (MinTensorProduct.map φ ψ)) (externalProduct A B x y) =
      externalProduct A' B' (map (.ofClass φ) x) (map (.ofClass ψ) y) := by
  rw [externalProduct_apply, externalProduct_apply, ← map_tensor, map_map, map_map]
  congr 2
  ext t
  simp

/-- **Commutativity.** The flip `A ⊗min B → B ⊗min A` exchanges the two external products of
`K₀`-classes of projections. -/
theorem map_comm_externalProduct (x : ProjectionKZero A) (y : ProjectionKZero B) :
    map (.ofClass (commHom (minCStarTensorNorm_comm (A := A) (B := B)))) (externalProduct A B x y) =
      externalProduct B A y x := by
  rw [externalProduct_apply, externalProduct_apply, ← map_comm_tensor x y, map_map, map_map]
  congr 2
  ext t
  simp [TensorProduct.coe_commNonUnitalStarAlgHom]

/-- **Associativity** of the external product of `K₀`-classes of projections, under the associator
`(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)`. -/
theorem map_assoc_externalProduct (x : ProjectionKZero A) (y : ProjectionKZero B)
    (z : ProjectionKZero C) :
    map (.ofClass (MinTensorProduct.assoc A B C))
        (externalProduct _ C (externalProduct A B x y) z) =
      externalProduct A _ x (externalProduct B C y z) := by
  obtain ⟨k, k', p, hp, p', hp', rfl⟩ := exists_eq_sub x
  obtain ⟨l, l', q, hq, q', hq', rfl⟩ := exists_eq_sub y
  obtain ⟨m, m', r, hr, r', hr', rfl⟩ := exists_eq_sub z
  have h {k l m : ℕ} {p : Matrix (Fin k) (Fin k) A} {q : Matrix (Fin l) (Fin l) B}
      {r : Matrix (Fin m) (Fin m) C} (hp : IsStarProjection p) (hq : IsStarProjection q)
      (hr : IsStarProjection r) :
      map (.ofClass (MinTensorProduct.assoc A B C)) (externalProduct _ C (externalProduct A B
          (GrothendieckAddGroup.of (.mk p hp)) (GrothendieckAddGroup.of (.mk q hq)))
          (GrothendieckAddGroup.of (.mk r hr))) =
        externalProduct A _ (GrothendieckAddGroup.of (.mk p hp)) (externalProduct B C
          (GrothendieckAddGroup.of (.mk q hq)) (GrothendieckAddGroup.of (.mk r hr))) := by
    simp only [externalProduct_of_mk, map_of_mk]
    rw [← ProjectionMonoid.mk_reindex _ (Equiv.prodAssoc _ _ _)]
    congr 2
    ext
    simp
  simp only [map_sub, sub_apply, h]

/-- The external product with the class of a projection `q : B`, seen as a `1 × 1` matrix, is
induced by the star homomorphism `a ↦ a ⊗ q`. -/
theorem externalProduct_of_mk_diagonal (x : ProjectionKZero A) {q : B} (hq : IsStarProjection q) :
    externalProduct A B x (GrothendieckAddGroup.of (ProjectionMonoid.mk (diagonal fun _ : Fin 1 ↦ q)
      (isStarProjection_diagonal_iff.2 fun _ ↦ hq))) =
      map (.ofClass (MinTensorProduct.tmulProjection (A := A) hq)) x := by
  obtain ⟨k, k', p, hp, p', hp', rfl⟩ := exists_eq_sub x
  have h {k : ℕ} {p : Matrix (Fin k) (Fin k) A} (hp : IsStarProjection p) :
      externalProduct A B (GrothendieckAddGroup.of (.mk p hp))
        (GrothendieckAddGroup.of (ProjectionMonoid.mk (diagonal fun _ : Fin 1 ↦ q)
          (isStarProjection_diagonal_iff.2 fun _ ↦ hq))) =
        map (.ofClass (MinTensorProduct.tmulProjection (A := A) hq))
          (GrothendieckAddGroup.of (.mk p hp)) := by
    rw [externalProduct_of_mk, map_of_mk, ← ProjectionMonoid.mk_reindex _ (Equiv.prodUnique _ _)]
    congr 2
    ext
    simp
  simp only [map_sub, sub_apply, h]

end ProjectionKZero

namespace UnitizationKZero

open Unitization (exact_inrNonUnitalStarAlgHom_fstStarAlgHom fstStarAlgHom_comp_ofId inr_injective
  inrNonUnitalStarAlgHom inrNonUnitalStarAlgHom_comp)

variable (A B) in
/-- The homomorphism `K₀(A ⊗min B) → K₀(A⁺ ⊗min B⁺)` induced by the inclusions of `A` and `B` in
their unitizations is injective. -/
theorem map_minTensorProductMap_inr_injective :
    Function.Injective (map (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
      (inrNonUnitalStarAlgHom ℂ B))) :=
  map_minTensorProductMap_injective
    inr_injective (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ A) (fstStarAlgHom_comp_ofId ℂ A)
    inr_injective (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ B) (fstStarAlgHom_comp_ofId ℂ B)

private theorem mem_range (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    ofProjectionKZero ℂ _
        (ProjectionKZero.externalProduct (Unitization ℂ A) (Unitization ℂ B) x y) ∈
      (map (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
        (inrNonUnitalStarAlgHom ℂ B))).range := by
  rw [range_map_minTensorProductMap
    inr_injective (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ A) (fstStarAlgHom_comp_ofId ℂ A)
    inr_injective (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ B) (fstStarAlgHom_comp_ofId ℂ B)]
  -- by naturality the two maps send the product to the products with the augmentations of `x` and
  -- of `y`, which vanish
  refine AddSubgroup.mem_inf.2 ⟨AddMonoidHom.mem_ker.2 ?_, AddMonoidHom.mem_ker.2 ?_⟩
  · rw [map_ofProjectionKZero, ProjectionKZero.map_externalProduct,
      StarAlgHom.ofClass_toNonUnitalStarAlgHom, ← augmentation_def, augmentation_coe]
    simp
  · rw [map_ofProjectionKZero, ProjectionKZero.map_externalProduct,
      StarAlgHom.ofClass_toNonUnitalStarAlgHom, ← augmentation_def, augmentation_coe]
    simp

/-- The external product with a fixed first argument `x`: the preimage in `K₀(A ⊗min B)` of the
product over the unitizations. -/
private def externalProductRight (x : UnitizationKZero ℂ A) :
    UnitizationKZero ℂ B →+ UnitizationKZero ℂ (MinTensorProduct A B) :=
  (AddMonoidHom.ofInjective (map_minTensorProductMap_inr_injective A B)).symm.toAddMonoidHom.comp <|
    ((ofProjectionKZero ℂ _).comp ((ProjectionKZero.externalProduct (Unitization ℂ A)
      (Unitization ℂ B) x).comp (UnitizationKZero ℂ B).subtype)).codRestrict _ (mem_range x)

private theorem map_inr_externalProductRight (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    map (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
        (inrNonUnitalStarAlgHom ℂ B)) (externalProductRight x y) =
      ofProjectionKZero ℂ _
        (ProjectionKZero.externalProduct (Unitization ℂ A) (Unitization ℂ B) x y) :=
  AddMonoidHom.apply_ofInjective_symm (map_minTensorProductMap_inr_injective A B) ⟨_, mem_range x y⟩

variable (A B) in
/-- **The external product in operator `K₀`.** The biadditive map
`K₀(A) × K₀(B) → K₀(A ⊗min B)` for arbitrary C⋆-algebras `A` and `B`. It is determined by its image
in `K₀(A⁺ ⊗min B⁺)`, which is the external product over the unitizations
(`TauCeti.UnitizationKZero.map_minTensorProductMap_inr_externalProduct`). -/
def externalProduct :
    UnitizationKZero ℂ A →+ UnitizationKZero ℂ B →+ UnitizationKZero ℂ (MinTensorProduct A B) :=
  AddMonoidHom.mk' externalProductRight fun x x' ↦ AddMonoidHom.ext fun y ↦
    map_minTensorProductMap_inr_injective A B <| by
      simp only [add_apply, map_add, map_inr_externalProductRight, AddSubgroup.coe_add]

/-- The image of the external product of `x` and `y` in `K₀(A⁺ ⊗min B⁺)` is the external product of
the elements `x` and `y` of `K₀(A⁺)` and `K₀(B⁺)`. -/
theorem map_minTensorProductMap_inr_externalProduct (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    map (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
        (inrNonUnitalStarAlgHom ℂ B)) (externalProduct A B x y) =
      ofProjectionKZero ℂ _
        (ProjectionKZero.externalProduct (Unitization ℂ A) (Unitization ℂ B) x y) :=
  map_inr_externalProductRight x y

/-- **Naturality** of the external product under star homomorphisms, unital or not. -/
theorem map_externalProduct (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    map (MinTensorProduct.map φ ψ) (externalProduct A B x y) =
      externalProduct A' B' (map φ x) (map ψ y) := by
  refine map_minTensorProductMap_inr_injective A' B' ?_
  -- move `φ ⊗ ψ` past the inclusions, where it becomes `φ⁺ ⊗ ψ⁺`
  rw [map_map, ← MinTensorProduct.map_comp, inrNonUnitalStarAlgHom_comp,
    inrNonUnitalStarAlgHom_comp, MinTensorProduct.map_comp, ← map_map]
  simp [map_minTensorProductMap_inr_externalProduct, ProjectionKZero.map_externalProduct]

/-- On classes of matrix projections over `A` and `B` themselves, the external product is the
product `[p] × [q] = [p ⊗ q]` of `TauCeti.ProjectionKZero.externalProduct`. -/
@[simp]
theorem externalProduct_ofProjectionKZero (x : ProjectionKZero A) (y : ProjectionKZero B) :
    externalProduct A B (ofProjectionKZero ℂ A x) (ofProjectionKZero ℂ B y) =
      ofProjectionKZero ℂ _ (ProjectionKZero.externalProduct A B x y) := by
  refine map_minTensorProductMap_inr_injective A B ?_
  rw [map_minTensorProductMap_inr_externalProduct, map_ofProjectionKZero, coe_ofProjectionKZero,
    coe_ofProjectionKZero, ProjectionKZero.map_externalProduct]

/-- For unital C⋆-algebras the external product corresponds to
`TauCeti.ProjectionKZero.externalProduct` under the identification of the two models of `K₀`. -/
theorem unitalEquiv_externalProduct {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    unitalEquiv ℂ (MinTensorProduct A B) (externalProduct A B x y) =
      ProjectionKZero.externalProduct A B (unitalEquiv ℂ A x) (unitalEquiv ℂ B y) := by
  conv_lhs => rw [← ofProjectionKZero_unitalEquiv x, ← ofProjectionKZero_unitalEquiv y]
  rw [externalProduct_ofProjectionKZero, unitalEquiv_ofProjectionKZero]

/-- **Commutativity.** The flip `A ⊗min B → B ⊗min A` exchanges the two external products. -/
theorem map_comm_externalProduct (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    map (commHom (minCStarTensorNorm_comm (A := A) (B := B))) (externalProduct A B x y) =
      externalProduct B A y x := by
  refine map_minTensorProductMap_inr_injective B A ?_
  rw [map_map, ← MinTensorProduct.commHom_comp_map, ← map_map,
    map_minTensorProductMap_inr_externalProduct, map_minTensorProductMap_inr_externalProduct,
    map_ofProjectionKZero, ProjectionKZero.map_comm_externalProduct]

variable (A B C) in
/-- `K₀(A ⊗min (B ⊗min C)) → K₀(A⁺ ⊗min (B⁺ ⊗min C⁺))` is injective. -/
private theorem map_minTensorProductMap_inr_map_inr_inr_injective :
    Function.Injective (map (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
      (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ B)
        (inrNonUnitalStarAlgHom ℂ C)))) := by
  let ιA := inrNonUnitalStarAlgHom ℂ A
  let ιB := inrNonUnitalStarAlgHom ℂ B
  let ιC := inrNonUnitalStarAlgHom ℂ C
  have h : MinTensorProduct.map ιA (MinTensorProduct.map ιB ιC) =
      (MinTensorProduct.map ιA (.id ℂ _)).comp
        ((MinTensorProduct.map (.id ℂ A) (MinTensorProduct.map ιB (.id ℂ (Unitization ℂ C)))).comp
          (MinTensorProduct.map (.id ℂ A) (MinTensorProduct.map (.id ℂ B) ιC))) := by
    simp only [← MinTensorProduct.map_comp, NonUnitalStarAlgHom.id_comp,
      NonUnitalStarAlgHom.comp_id]
  -- tensoring the unitization extension of `B` or `C` with an algebra gives a split extension
  have hB := map_minTensorProductMap_id_left_injective A
    (MinTensorProduct.map_injective_left (B := Unitization ℂ C) inr_injective)
    (MinTensorProduct.exact_map_id_right _
      (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ B) (fstStarAlgHom_comp_ofId ℂ B))
    (s₁ := MinTensorProduct.map (StarAlgHom.ofId ℂ _).toNonUnitalStarAlgHom (.id ℂ _))
    (by rw [← MinTensorProduct.map_comp, fstStarAlgHom_comp_ofId, NonUnitalStarAlgHom.id_comp,
      MinTensorProduct.map_id])
  have hC := map_minTensorProductMap_id_left_injective A
    (MinTensorProduct.map_injective_right (A := B) inr_injective)
    (MinTensorProduct.exact_map_id_left _
      (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ C) (fstStarAlgHom_comp_ofId ℂ C))
    (s₁ := MinTensorProduct.map (.id ℂ _) (StarAlgHom.ofId ℂ _).toNonUnitalStarAlgHom)
    (by rw [← MinTensorProduct.map_comp, fstStarAlgHom_comp_ofId, NonUnitalStarAlgHom.id_comp,
      MinTensorProduct.map_id])
  rw [h, map_comp, map_comp]
  exact (map_minTensorProductMap_id_right_injective _ inr_injective
    (exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ A) (fstStarAlgHom_comp_ofId ℂ A)).comp
    (hB.comp hC)

/-- **Associativity.** The associator `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` sends
`(x × y) × z` to `x × (y × z)`. -/
theorem map_assoc_externalProduct (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B)
    (z : UnitizationKZero ℂ C) :
    map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom
        (externalProduct _ C (externalProduct A B x y) z) =
      externalProduct A _ x (externalProduct B C y z) := by
  let ιA := inrNonUnitalStarAlgHom ℂ A
  let ιB := inrNonUnitalStarAlgHom ℂ B
  let ιC := inrNonUnitalStarAlgHom ℂ C
  -- compare both sides over `A⁺ ⊗min (B⁺ ⊗min C⁺)`
  have h : (MinTensorProduct.map ιA (MinTensorProduct.map ιB ιC)).comp
      (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom =
        (MinTensorProduct.assoc _ _ _).toNonUnitalStarAlgHom.comp
          (MinTensorProduct.map (MinTensorProduct.map ιA ιB) ιC) :=
    NonUnitalStarAlgHom.ext fun u ↦ (MinTensorProduct.assoc_map ιA ιB ιC u).symm
  refine map_minTensorProductMap_inr_map_inr_inr_injective A B C ?_
  rw [map_map, h, ← map_map]
  simp only [map_externalProduct, ιA, ιB, ιC, map_inr, externalProduct_ofProjectionKZero,
    map_ofProjectionKZero, StarAlgEquiv.ofClass_toNonUnitalStarAlgHom,
    ProjectionKZero.map_assoc_externalProduct]

/-- The external product with the class of a projection `q : B` is induced by the star homomorphism
`a ↦ a ⊗ q`. For a rank-one projection `q` of `K(H)` the induced homomorphism
`K₀(A) → K₀(A ⊗min K(H))` is the stability isomorphism
(`TauCeti.UnitizationKZero.map_tmulProjection_compact_bijective`). -/
theorem externalProduct_projectionClass (x : UnitizationKZero ℂ A) {q : B}
    (hq : IsStarProjection q) :
    externalProduct A B x (projectionClass ℂ hq) = map (MinTensorProduct.tmulProjection hq) x := by
  have h : (MinTensorProduct.map (inrNonUnitalStarAlgHom ℂ A)
      (inrNonUnitalStarAlgHom ℂ B)).comp (MinTensorProduct.tmulProjection hq) =
      (MinTensorProduct.tmulProjection (hq.inr (R := ℂ))).comp
        (inrNonUnitalStarAlgHom ℂ A) :=
    NonUnitalStarAlgHom.ext fun a ↦ by simp
  refine map_minTensorProductMap_inr_injective A B ?_
  rw [map_map, h, ← map_map, map_inr, map_ofProjectionKZero,
    map_minTensorProductMap_inr_externalProduct, coe_projectionClass,
    ProjectionKZero.externalProduct_of_mk_diagonal]

/-- The external product with the class of a projection `p : A` is induced by the star homomorphism
`b ↦ p ⊗ b`. -/
theorem projectionClass_externalProduct {p : A} (hp : IsStarProjection p)
    (y : UnitizationKZero ℂ B) :
    externalProduct A B (projectionClass ℂ hp) y = map (MinTensorProduct.projectionTmul hp) y := by
  rw [← map_comm_externalProduct, externalProduct_projectionClass, map_map]
  congr 2
  ext b
  simp

/-- **Left unit.** The class of `1 : ℂ` is a left unit for the external product, under
`ℂ ⊗min B ≃ B`. -/
@[simp]
theorem map_lid_externalProduct (y : UnitizationKZero ℂ B) :
    map (MinTensorProduct.lidStarAlgEquiv B).toNonUnitalStarAlgHom
      (externalProduct ℂ B (projectionClass ℂ (.one ℂ)) y) = y := by
  have h : (MinTensorProduct.lidStarAlgEquiv B).toNonUnitalStarAlgHom.comp
      (MinTensorProduct.projectionTmul (.one ℂ)) = .id ℂ B :=
    NonUnitalStarAlgHom.ext fun b ↦ by simp
  rw [projectionClass_externalProduct, map_map, h, map_id, AddMonoidHom.id_apply]

/-- **Right unit.** The class of `1 : ℂ` is a right unit for the external product, under
`A ⊗min ℂ ≃ A`. -/
@[simp]
theorem map_rid_externalProduct (x : UnitizationKZero ℂ A) :
    map (MinTensorProduct.ridStarAlgEquiv A).toNonUnitalStarAlgHom
      (externalProduct A ℂ x (projectionClass ℂ (.one ℂ))) = x := by
  have h : (MinTensorProduct.ridStarAlgEquiv A).toNonUnitalStarAlgHom.comp
      (MinTensorProduct.tmulProjection (.one ℂ)) = .id ℂ A :=
    NonUnitalStarAlgHom.ext fun a ↦ by simp
  rw [externalProduct_projectionClass, map_map, h, map_id, AddMonoidHom.id_apply]

end UnitizationKZero

end TauCeti
