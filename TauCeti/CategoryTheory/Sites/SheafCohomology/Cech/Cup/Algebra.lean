/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Colimit

/-!
# The graded algebra of Čech cohomology of an algebra presheaf

For a nonempty directed system of families, the cup product and unit class give the direct
sum of the Čech groups of a presheaf of algebras its graded algebra structure. On a thin
category, commutativity of sections gives the Koszul sign rule on homogeneous classes.

As in `TauCeti.TopPairing.cohomologyGRing`, we use `TauCeti.DirectSum.gRingOfMul`
on the underlying bi-additive product. This keeps the universe of the coefficient ring
independent of the universe of the sections.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w t v u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {R : Type u'} [CommRing R]
  {J : Type t} [Preorder J] [IsDirectedOrder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J (ModuleCat.{w} R)]
  (F : Cᵒᵖ ⥤ AlgCat.{w} R)

/-- The degree `n` component of the Čech algebra of an algebra presheaf. -/
abbrev cechAlgebraComponent (n : ℕ) : ModuleCat.{w} R :=
  (cechCohomology (ModuleCat.{w} R) E hE n).obj (F ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R))

namespace cechAlgebraComponent

private theorem mk_cup {p q n : ℕ} (h : p + q = n)
    (x : cechAlgebraComponent E hE F p) (y : cechAlgebraComponent E hE F q) :
    GradedMonoid.mk (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) (p + q)
        (cechCohomologyCup E hE F p q (p + q) rfl x y) =
      GradedMonoid.mk n (cechCohomologyCup E hE F p q n h x y) := by
  subst n
  rfl

variable [Nonempty J]

/-- The cup product and degree-zero unit make Čech cohomology a graded ring. -/
instance gRing : DirectSum.GRing (fun i ↦ ↥(cechAlgebraComponent E hE F i)) :=
  TauCeti.DirectSum.gRingOfMul
    (fun p q ↦ LinearMap.toAddMonoidHom'.comp
      (cechCohomologyCup E hE F p q (p + q) rfl).toAddMonoidHom)
    (cechCohomologyOne E hE F)
    (by
      intro p x
      exact (mk_cup E hE F (zero_add p) _ x).trans
        (congrArg (GradedMonoid.mk p) (cechCohomologyOne_cechCohomologyCup E hE F x)))
    (fun {p} x ↦ congrArg (GradedMonoid.mk p) (cechCohomologyCup_cechCohomologyOne E hE F x))
    (by
      intro p q r x y z
      exact (mk_cup E hE F (add_assoc p q r) _ z).trans
        (congrArg (GradedMonoid.mk _) (cechCohomologyCup_assoc E hE F rfl (add_assoc p q r)
          rfl rfl x y z)))

/-- The homogeneous multiplication is the cup product. -/
@[simp]
theorem gMul_mul {p q : ℕ} (a : cechAlgebraComponent E hE F p) (b : cechAlgebraComponent E hE F q) :
    GradedMonoid.GMul.mul (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) a b =
      cechCohomologyCup E hE F p q (p + q) rfl a b := (rfl)

/-- The graded unit is the Čech unit class. -/
@[simp]
theorem gOne_one :
    GradedMonoid.GOne.one (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) =
      cechCohomologyOne E hE F := (rfl)

private theorem smul_one_cup (r : R) {n : ℕ} (x : cechAlgebraComponent E hE F n) :
    GradedMonoid.mk (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) 0
        (r • cechCohomologyOne E hE F) * GradedMonoid.mk n x =
      GradedMonoid.mk n (r • x) := by
  rw [GradedMonoid.mk_mul_mk, gMul_mul, mk_cup E hE F (zero_add n)]
  simp

/-- Scalars act by cup product with multiples of the unit. -/
instance gAlgebra : DirectSum.GAlgebra R (fun i ↦ ↥(cechAlgebraComponent E hE F i)) where
  toFun := (LinearMap.toSpanSingleton R _ (cechCohomologyOne E hE F)).toAddMonoidHom
  map_one := one_smul R _
  map_mul r s := by
    refine Eq.trans ?_ (smul_one_cup E hE F r (s • cechCohomologyOne E hE F)).symm
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, mul_smul]
  commutes r x := by
    refine (smul_one_cup E hE F r x.2).trans ?_
    refine Eq.trans ?_ (GradedMonoid.mk_mul_mk
      (A := fun i ↦ ↥(cechAlgebraComponent E hE F i)) x.2 (r • cechCohomologyOne E hE F)).symm
    simp
  smul_def r x := by exact (smul_one_cup E hE F r x.2).symm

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
  rw [gMul_mul, gMul_mul, mk_cup E hE F (add_comm q p),
    cechCohomologyCup_comm E hE F hF rfl (add_comm q p)]

end cechAlgebraComponent

end TauCeti.CategoryTheory
