/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Colimit

/-!
# The graded algebra of Čech cohomology of an algebra presheaf

For a nonempty directed system of families, the cup product and unit class give the direct
sum of the Čech groups of a presheaf of algebras its graded algebra structure. On a thin
category, commutativity of sections gives the Koszul sign rule on homogeneous classes.

As in `TauCeti.TateCohomology.trivialGAlgebra`, we express the cup laws as identities of
module morphisms to use `TauCeti.ModuleCat.gAlgebraOfHomogeneous`. Its monoidal unit and
the coefficient ring live in the same universe.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w t v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {R : Type w} [CommRing R]
  {J : Type t} [Preorder J] [IsDirectedOrder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J (ModuleCat.{w} R)]
  (F : Cᵒᵖ ⥤ AlgCat.{w} R)

/-- The degree `n` component of the Čech algebra of an algebra presheaf. -/
abbrev cechAlgebraComponent (n : ℕ) : ModuleCat.{w} R :=
  (cechCohomology (ModuleCat.{w} R) E hE n).obj (F ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R))

namespace cechAlgebraComponent

private abbrev cupHom (p q : ℕ) :
    cechAlgebraComponent E hE F p ⊗ cechAlgebraComponent E hE F q ⟶
      cechAlgebraComponent E hE F (p + q) :=
  ModuleCat.ofHom (TensorProduct.lift (cechCohomologyCup E hE F p q (p + q) rfl))

private theorem cupHom_tmul {p q : ℕ} (x : cechAlgebraComponent E hE F p)
    (y : cechAlgebraComponent E hE F q) :
    (cupHom E hE F p q).hom (x ⊗ₜ y) = cechCohomologyCup E hE F p q (p + q) rfl x y := rfl

private theorem eqToHom_cup {p q m n : ℕ} (h : p + q = m) (h' : p + q = n)
    (e : cechAlgebraComponent E hE F m = cechAlgebraComponent E hE F n)
    (x : cechAlgebraComponent E hE F p) (y : cechAlgebraComponent E hE F q) :
    (eqToHom e).hom (cechCohomologyCup E hE F p q m h x y) =
      cechCohomologyCup E hE F p q n h' x y := by
  subst m n
  rfl

variable [Nonempty J]

private abbrev oneHom : 𝟙_ (ModuleCat.{w} R) ⟶ cechAlgebraComponent E hE F 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (cechCohomologyOne E hE F))

omit [IsDirectedOrder J] in
private theorem oneHom_apply (r : R) :
    (oneHom E hE F).hom r = r • cechCohomologyOne E hE F := rfl

private theorem one_mul (n : ℕ) :
    (oneHom E hE F ▷ _) ≫ cupHom E hE F 0 n =
      (λ_ _).hom ≫ eqToHom (congrArg (cechAlgebraComponent E hE F) (zero_add n).symm) :=
  ModuleCat.MonoidalCategory.tensor_ext fun r x ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, oneHom_apply, cupHom_tmul]
    rw [← eqToHom_cup E hE F (zero_add n) rfl
      (congrArg (cechAlgebraComponent E hE F) (zero_add n).symm)]
    simp

private theorem mul_one (n : ℕ) :
    (_ ◁ oneHom E hE F) ≫ cupHom E hE F n 0 =
      (ρ_ _).hom ≫ eqToHom (congrArg (cechAlgebraComponent E hE F) (add_zero n).symm) :=
  ModuleCat.MonoidalCategory.tensor_ext fun x r ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, oneHom_apply]
    rw [cupHom_tmul]
    simp

private theorem mul_assoc (p q r : ℕ) :
    (cupHom E hE F p q ▷ _) ≫ cupHom E hE F (p + q) r =
      (α_ _ _ _).hom ≫ (_ ◁ cupHom E hE F q r) ≫ cupHom E hE F p (q + r) ≫
        eqToHom (congrArg (cechAlgebraComponent E hE F) (add_assoc p q r).symm) :=
  ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply]
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    simp only [ModuleCat.MonoidalCategory.whiskerRight_apply, cupHom_tmul,
      eqToHom_cup E hE F rfl (add_assoc p q r).symm]
    exact cechCohomologyCup_assoc E hE F rfl rfl rfl (add_assoc p q r).symm x y z

/-- The cup product and degree-zero unit make Čech cohomology a graded ring. -/
instance gRing : DirectSum.GRing (fun i ↦ ↥(cechAlgebraComponent E hE F i)) :=
  TauCeti.ModuleCat.gRingOfHomogeneous (cechAlgebraComponent E hE F)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (cechCohomologyOne E hE F)))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (cechCohomologyCup E hE F p q (p + q) rfl)))
    (by exact one_mul E hE F) (by exact mul_one E hE F) (by exact mul_assoc E hE F)

/-- Scalars act by cup product with multiples of the unit. -/
instance gAlgebra : DirectSum.GAlgebra R (fun i ↦ ↥(cechAlgebraComponent E hE F i)) :=
  TauCeti.ModuleCat.gAlgebraOfHomogeneous (cechAlgebraComponent E hE F)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (cechCohomologyOne E hE F)))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (cechCohomologyCup E hE F p q (p + q) rfl)))
    (by exact one_mul E hE F) (by exact mul_one E hE F) (by exact mul_assoc E hE F)

/-- The homogeneous multiplication is the cup product. -/
@[simp]
theorem gMul_mul {p q : ℕ} (a : cechAlgebraComponent E hE F p) (b : cechAlgebraComponent E hE F q) :
    GradedMonoid.GMul.mul (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) a b =
      cechCohomologyCup E hE F p q (p + q) rfl a b := (rfl)

/-- The graded unit is the Čech unit class. -/
@[simp]
theorem gOne_one :
    GradedMonoid.GOne.one (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) =
      cechCohomologyOne E hE F :=
  (oneHom_apply E hE F 1).trans (one_smul R _)

/-- The scalar class in degree zero is the corresponding multiple of the unit. -/
@[simp]
theorem gAlgebra_toFun (r : R) :
    DirectSum.GAlgebra.toFun (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) r =
      r • cechCohomologyOne E hE F := (rfl)

/-- Homogeneous classes commute with the Koszul sign when sections commute on a thin category. -/
theorem of_mul_of_comm [Quiver.IsThin C] (hF : ∀ U (a b : F.obj U), a * b = b * a)
    {p q : ℕ} (a : cechAlgebraComponent E hE F p) (b : cechAlgebraComponent E hE F q) :
    DirectSum.of (fun i ↦ ↥(cechAlgebraComponent E hE F i)) q b * DirectSum.of _ p a =
      (-1 : ℤ) ^ (p * q) •
        (DirectSum.of (fun i ↦ ↥(cechAlgebraComponent E hE F i)) p a * DirectSum.of _ q b) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← map_zsmul]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  rw [gMul_mul, gMul_mul, ← TauCeti.ModuleCat.gradedMonoid_mk_eqToHom_hom
    (cechAlgebraComponent E hE F) (add_comm q p), eqToHom_cup E hE F rfl (add_comm q p),
    cechCohomologyCup_comm E hE F hF rfl (add_comm q p)]

end cechAlgebraComponent

end TauCeti.CategoryTheory
