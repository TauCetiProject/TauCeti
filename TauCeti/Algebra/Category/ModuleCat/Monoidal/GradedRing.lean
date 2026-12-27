/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Ring

/-!
# Graded rings from homogeneous multiplications of modules

Let `M : ι → ModuleCat R` be a family of `R`-modules indexed by an additive monoid, equipped
with a unit `one : R ⟶ M 0` and homogeneous multiplications `mul i j : M i ⊗ M j ⟶ M (i + j)`
satisfying the graded unit and associativity laws, stated up to the identifications of degrees
`0 + n = n`, `n + 0 = n` and `i + j + k = i + (j + k)`. These are the laws of a monoid object in
graded `R`-modules, written degree by degree. This file turns such data into Mathlib's graded
ring structure on the family of carriers:

* `TauCeti.ModuleCat.gRingOfHomogeneous`: the `DirectSum.GRing` structure whose homogeneous
  product of `a : M i` and `b : M j` is `mul i j (a ⊗ₜ b)` and whose unit is `one 1`;
* `TauCeti.ModuleCat.gCommRingOfHomogeneous`: the `DirectSum.GCommRing` structure, when the
  homogeneous multiplications are moreover graded commutative;
* `TauCeti.ModuleCat.gAlgebraOfHomogeneous`: the `DirectSum.GAlgebra R` structure whose
  structure map is `one`.

The homogeneous multiplications often come as bilinear maps `m p q n h : M p → M q → M n`, one for
each proof `h` of `p + q = n`, whose laws are equations between elements. The graded laws of the
morphisms they induce out of the tensor products follow:

* `TauCeti.ModuleCat.one_mul_of_bilinear`, `TauCeti.ModuleCat.mul_one_of_bilinear`,
  `TauCeti.ModuleCat.mul_assoc_of_bilinear`, `TauCeti.ModuleCat.mul_comm_of_bilinear`: the unit
  laws, associativity and graded commutativity, in the form used here and by
  `CategoryTheory.GradedObject.monObjOfHomogeneous`.

Through Mathlib's instances on direct sums these make `⨁ i, M i` a (commutative) `R`-algebra in
which `DirectSum.of _ i a * DirectSum.of _ j b = DirectSum.of _ (i + j) (mul i j (a ⊗ₜ b))`.
This is the graded analogue of `ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing`, which
makes a monoid object of `ModuleCat R` a ring. Its main use is to give rings of sections of a
graded algebra of sheaves of modules their graded multiplication.

None of these structures is an instance, since the homogeneous multiplication is data that is
not determined by the family `M`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.ModuleCat

universe u v

variable {R : Type u} {ι : Type*}

/-- Transporting an element along an identification of degrees does not change the element of
the graded monoid. -/
lemma gradedMonoid_mk_eqToHom_hom [Ring R] (M : ι → ModuleCat.{v} R) {n m : ι}
    (h : n = m) (x : M n) :
    GradedMonoid.mk (A := fun i ↦ M i) m ((eqToHom (congrArg M h)).hom x) =
      GradedMonoid.mk n x := by
  subst h
  rfl

variable [CommRing R]

section Bilinear

variable {M : ι → ModuleCat.{u} R}

/-- The morphism out of the tensor product induced by a bilinear map `f` sends `a ⊗ₜ b` to
`f a b`. -/
lemma ofHom_lift_hom_tmul {A B C : ModuleCat.{u} R} (f : A →ₗ[R] B →ₗ[R] C) (a : A) (b : B) :
    ModuleCat.Hom.hom (A := A ⊗ B) (B := C) (ModuleCat.ofHom (TensorProduct.lift f)) (a ⊗ₜ b) =
      f a b :=
  TensorProduct.lift.tmul (R := R) (R₂ := R) (f' := f) a b

/-- Transporting the morphism induced by a bilinear map along an identification of degrees
`n = n'` gives the morphism induced by the bilinear map with values in degree `n'`. -/
lemma ofHom_lift_comp_eqToHom [Add ι] (m : ∀ p q n, p + q = n → (M p →ₗ[R] M q →ₗ[R] M n))
    {p q n n' : ι} (h : p + q = n) (h' : p + q = n') (e : M n = M n') :
    ModuleCat.ofHom (TensorProduct.lift (m p q n h)) ≫ eqToHom e =
      ModuleCat.ofHom (TensorProduct.lift (m p q n' h')) := by
  obtain rfl : n = n' := h.symm.trans h'
  rw [eqToHom_refl, Category.comp_id]

/-- The graded left unit law of the morphisms induced by bilinear maps `m p q n : M p → M q → M n`,
when `one 1` is a left unit. -/
lemma one_mul_of_bilinear [AddZeroClass ι] (one : 𝟙_ (ModuleCat.{u} R) ⟶ M 0)
    (m : ∀ p q n, p + q = n → (M p →ₗ[R] M q →ₗ[R] M n)) {n : ι}
    (one_mul : ∀ b : M n, m 0 n n (zero_add n) (one.hom (1 : R)) b = b) :
    (one ▷ M n) ≫ ModuleCat.ofHom (TensorProduct.lift (m 0 n (0 + n) rfl)) =
      (λ_ (M n)).hom ≫ eqToHom (congrArg M (zero_add n).symm) := by
  rw [← ofHom_lift_comp_eqToHom m (zero_add n) rfl (congrArg M (zero_add n).symm),
    ← Category.assoc]
  congr 1
  refine ModuleCat.MonoidalCategory.tensor_ext fun r b ↦ ?_
  have hr : one.hom r = r • one.hom (1 : R) := by rw [← map_smul, smul_eq_mul, _root_.mul_one]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  rw [ofHom_lift_hom_tmul, hr, map_smul, LinearMap.smul_apply, one_mul]

/-- The graded right unit law of the morphisms induced by bilinear maps
`m p q n : M p → M q → M n`, when `one 1` is a right unit. -/
lemma mul_one_of_bilinear [AddZeroClass ι] (one : 𝟙_ (ModuleCat.{u} R) ⟶ M 0)
    (m : ∀ p q n, p + q = n → (M p →ₗ[R] M q →ₗ[R] M n)) {n : ι}
    (mul_one : ∀ a : M n, m n 0 n (add_zero n) a (one.hom (1 : R)) = a) :
    (M n ◁ one) ≫ ModuleCat.ofHom (TensorProduct.lift (m n 0 (n + 0) rfl)) =
      (ρ_ (M n)).hom ≫ eqToHom (congrArg M (add_zero n).symm) := by
  rw [← ofHom_lift_comp_eqToHom m (add_zero n) rfl (congrArg M (add_zero n).symm),
    ← Category.assoc]
  congr 1
  refine ModuleCat.MonoidalCategory.tensor_ext fun a r ↦ ?_
  have hr : one.hom r = r • one.hom (1 : R) := by rw [← map_smul, smul_eq_mul, _root_.mul_one]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  rw [ofHom_lift_hom_tmul, hr, map_smul, mul_one]

/-- The graded associativity law of the morphisms induced by bilinear maps
`m p q n : M p → M q → M n`, when these are associative. -/
lemma mul_assoc_of_bilinear [AddSemigroup ι]
    (m : ∀ p q n, p + q = n → (M p →ₗ[R] M q →ₗ[R] M n)) {i j k : ι}
    (mul_assoc : ∀ (a : M i) (b : M j) (c : M k),
      m (i + j) k (i + j + k) rfl (m i j (i + j) rfl a b) c =
        m i (j + k) (i + j + k) (add_assoc i j k).symm a (m j k (j + k) rfl b c)) :
    (ModuleCat.ofHom (TensorProduct.lift (m i j (i + j) rfl)) ▷ M k) ≫
        ModuleCat.ofHom (TensorProduct.lift (m (i + j) k (i + j + k) rfl)) =
      (α_ _ _ _).hom ≫ (M i ◁ ModuleCat.ofHom (TensorProduct.lift (m j k (j + k) rfl))) ≫
        ModuleCat.ofHom (TensorProduct.lift (m i (j + k) (i + (j + k)) rfl)) ≫
          eqToHom (congrArg M (add_assoc i j k).symm) := by
  rw [ofHom_lift_comp_eqToHom m rfl (add_assoc i j k).symm]
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  -- `simp` does not apply `whiskerLeft_apply` to the nested tensor `a ⊗ₜ (b ⊗ₜ c)`; `rw` does.
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ofHom_lift_hom_tmul, ofHom_lift_hom_tmul,
    ofHom_lift_hom_tmul, ofHom_lift_hom_tmul, mul_assoc]

/-- The graded commutativity law of the morphisms induced by bilinear maps
`m p q n : M p → M q → M n`, when these are commutative. -/
lemma mul_comm_of_bilinear [AddCommMagma ι]
    (m : ∀ p q n, p + q = n → (M p →ₗ[R] M q →ₗ[R] M n)) {i j : ι}
    (mul_comm : ∀ (a : M i) (b : M j),
      m j i (j + i) rfl b a = m i j (j + i) (add_comm i j) a b) :
    (β_ (M i) (M j)).hom ≫ ModuleCat.ofHom (TensorProduct.lift (m j i (j + i) rfl)) =
      ModuleCat.ofHom (TensorProduct.lift (m i j (i + j) rfl)) ≫
        eqToHom (congrArg M (add_comm i j)) := by
  rw [ofHom_lift_comp_eqToHom m rfl (add_comm i j)]
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply]
  rw [ofHom_lift_hom_tmul, ofHom_lift_hom_tmul, mul_comm]

end Bilinear

section AddZeroClass

variable [AddZeroClass ι] {M : ι → ModuleCat.{u} R} {one : 𝟙_ (ModuleCat.{u} R) ⟶ M 0}
  {mul : ∀ i j, M i ⊗ M j ⟶ M (i + j)}

/-- The left unit law, applied to `r ⊗ₜ a`: multiplying by the image of `r` in degree zero is
scalar multiplication by `r`, as elements of the graded monoid. -/
lemma gradedMonoid_mk_mul_one_hom_tmul
    (one_mul : ∀ n, (one ▷ M n) ≫ mul 0 n =
      (λ_ (M n)).hom ≫ eqToHom (congrArg M (zero_add n).symm))
    (r : R) {n : ι} (a : M n) :
    GradedMonoid.mk (A := fun i ↦ M i) (0 + n) ((mul 0 n).hom (one.hom r ⊗ₜ a)) =
      GradedMonoid.mk n (r • a) :=
  (congrArg (GradedMonoid.mk (A := fun i ↦ M i) _)
    congr($(ModuleCat.hom_ext_iff.mp (one_mul n)) (r ⊗ₜ a))).trans
    (gradedMonoid_mk_eqToHom_hom M (zero_add n).symm _)

/-- The right unit law, applied to `a ⊗ₜ r`: multiplying by the image of `r` in degree zero is
scalar multiplication by `r`, as elements of the graded monoid. -/
lemma gradedMonoid_mk_mul_tmul_one_hom
    (mul_one : ∀ n, (M n ◁ one) ≫ mul n 0 =
      (ρ_ (M n)).hom ≫ eqToHom (congrArg M (add_zero n).symm))
    (r : R) {n : ι} (a : M n) :
    GradedMonoid.mk (A := fun i ↦ M i) (n + 0) ((mul n 0).hom (a ⊗ₜ one.hom r)) =
      GradedMonoid.mk n (r • a) :=
  (congrArg (GradedMonoid.mk (A := fun i ↦ M i) _)
    congr($(ModuleCat.hom_ext_iff.mp (mul_one n)) (a ⊗ₜ r))).trans
    (gradedMonoid_mk_eqToHom_hom M (add_zero n).symm _)

end AddZeroClass

section AddMonoid

variable [AddMonoid ι] (M : ι → ModuleCat.{u} R) (one : 𝟙_ (ModuleCat.{u} R) ⟶ M 0)
  (mul : ∀ i j, M i ⊗ M j ⟶ M (i + j))
  (one_mul : ∀ n, (one ▷ M n) ≫ mul 0 n =
    (λ_ (M n)).hom ≫ eqToHom (congrArg M (zero_add n).symm))
  (mul_one : ∀ n, (M n ◁ one) ≫ mul n 0 =
    (ρ_ (M n)).hom ≫ eqToHom (congrArg M (add_zero n).symm))
  (mul_assoc : ∀ i j k, (mul i j ▷ M k) ≫ mul (i + j) k =
    (α_ _ _ _).hom ≫ (M i ◁ mul j k) ≫ mul i (j + k) ≫
      eqToHom (congrArg M (add_assoc i j k).symm))
include one_mul mul_one mul_assoc

/-- The graded ring structure on the carriers of a family of modules `M` with a unit
`one : R ⟶ M 0` and homogeneous multiplications `mul i j : M i ⊗ M j ⟶ M (i + j)` satisfying the
graded unit and associativity laws. The product of `a : M i` and `b : M j` is
`mul i j (a ⊗ₜ b)` and the unit is `one 1`. -/
@[expose, instance_reducible]
def gRingOfHomogeneous : DirectSum.GRing (fun i ↦ M i) :=
  TauCeti.DirectSum.gRingOfMul
    (fun i j ↦ LinearMap.toAddMonoidHom'.comp
      ((TensorProduct.mk R (M i) (M j)).compr₂ (mul i j).hom).toAddMonoidHom)
    (one.hom 1)
    (fun a ↦ (gradedMonoid_mk_mul_one_hom_tmul one_mul 1 a).trans
      (congrArg (GradedMonoid.mk _) (one_smul R a)))
    (fun a ↦ (gradedMonoid_mk_mul_tmul_one_hom mul_one 1 a).trans
      (congrArg (GradedMonoid.mk _) (one_smul R a)))
    (fun {i j k} a b c ↦
      (congrArg (GradedMonoid.mk (A := fun i ↦ M i) _)
        congr($(ModuleCat.hom_ext_iff.mp (mul_assoc i j k)) (a ⊗ₜ b ⊗ₜ c))).trans
        (gradedMonoid_mk_eqToHom_hom M (add_assoc i j k).symm _))

/-- In `gRingOfHomogeneous`, the product of homogeneous elements is the given homogeneous
multiplication applied to their tensor product. -/
@[simp]
lemma gRingOfHomogeneous_gMul {i j : ι} (a : M i) (b : M j) :
    letI := gRingOfHomogeneous M one mul one_mul mul_one mul_assoc
    GradedMonoid.GMul.mul (A := fun i ↦ M i) a b = (mul i j).hom (a ⊗ₜ b) :=
  rfl

/-- In `gRingOfHomogeneous`, the unit is the image of `1` under the given unit. -/
@[simp]
lemma gRingOfHomogeneous_gOne :
    letI := gRingOfHomogeneous M one mul one_mul mul_one mul_assoc
    GradedMonoid.GOne.one (A := fun i ↦ M i) = one.hom 1 :=
  rfl

/-- The graded `R`-algebra structure of `gRingOfHomogeneous`: its structure map
`R → M 0` is the given unit `one`. -/
@[expose, instance_reducible]
def gAlgebraOfHomogeneous :
    @DirectSum.GAlgebra ι R (fun i ↦ M i) _ _ _ _
      (gRingOfHomogeneous M one mul one_mul mul_one mul_assoc).toGSemiring :=
  letI := gRingOfHomogeneous M one mul one_mul mul_one mul_assoc
  { toFun := one.hom.toAddMonoidHom
    map_one := rfl
    map_mul r s := by
      refine Eq.trans ?_ (gradedMonoid_mk_mul_one_hom_tmul one_mul r (one.hom s)).symm
      rw [LinearMap.toAddMonoidHom_coe, ← smul_eq_mul, map_smul]
    commutes r x := (gradedMonoid_mk_mul_one_hom_tmul one_mul r x.2).trans
      (gradedMonoid_mk_mul_tmul_one_hom mul_one r x.2).symm
    smul_def r x := (gradedMonoid_mk_mul_one_hom_tmul one_mul r x.2).symm }

/-- The structure map of `gAlgebraOfHomogeneous` is the given unit. -/
@[simp]
lemma gAlgebraOfHomogeneous_toFun (r : R) :
    letI := gRingOfHomogeneous M one mul one_mul mul_one mul_assoc
    (gAlgebraOfHomogeneous M one mul one_mul mul_one mul_assoc).toFun r = one.hom r :=
  rfl

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid ι] (M : ι → ModuleCat.{u} R) (one : 𝟙_ (ModuleCat.{u} R) ⟶ M 0)
  (mul : ∀ i j, M i ⊗ M j ⟶ M (i + j))
  (one_mul : ∀ n, (one ▷ M n) ≫ mul 0 n =
    (λ_ (M n)).hom ≫ eqToHom (congrArg M (zero_add n).symm))
  (mul_one : ∀ n, (M n ◁ one) ≫ mul n 0 =
    (ρ_ (M n)).hom ≫ eqToHom (congrArg M (add_zero n).symm))
  (mul_assoc : ∀ i j k, (mul i j ▷ M k) ≫ mul (i + j) k =
    (α_ _ _ _).hom ≫ (M i ◁ mul j k) ≫ mul i (j + k) ≫
      eqToHom (congrArg M (add_assoc i j k).symm))
  (mul_comm : ∀ i j, (β_ (M i) (M j)).hom ≫ mul j i =
    mul i j ≫ eqToHom (congrArg M (add_comm i j)))

/-- The graded commutative ring structure of `gRingOfHomogeneous`, when the homogeneous
multiplications are moreover graded commutative. -/
@[expose, instance_reducible]
def gCommRingOfHomogeneous : DirectSum.GCommRing (fun i ↦ M i) where
  __ := gRingOfHomogeneous M one mul one_mul mul_one mul_assoc
  mul_comm a b :=
    ((congrArg (GradedMonoid.mk (A := fun i ↦ M i) _)
      congr($(ModuleCat.hom_ext_iff.mp (mul_comm a.1 b.1)) (a.2 ⊗ₜ b.2))).trans
      (gradedMonoid_mk_eqToHom_hom M (add_comm a.1 b.1) _)).symm

end AddCommMonoid

end TauCeti.ModuleCat
