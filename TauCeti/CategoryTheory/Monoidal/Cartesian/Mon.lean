/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Yoneda

/-!
# Monoid homomorphisms detected on points

In a cartesian monoidal category every hom-set `X ⟶ M` into a monoid object `M` is a monoid
(`CategoryTheory.MonObj.Hom.monoid`). A morphism `f : M ⟶ N` of monoid objects is a monoid
homomorphism (`IsMonHom f`) exactly when postcomposition with `f` preserves the unit and the
multiplication of these point monoids for every test object `X`. Mathlib proves the forward
direction as `MonObj.one_comp` and `MonObj.mul_comp`; this file adds the converse, which tests the
unit on the tensor unit and the multiplication on the universal pair of points
`fst M M, snd M M : M ⊗ M ⟶ M`.

For group schemes over a base `S` this is the statement that a morphism in `Over S` is a
homomorphism exactly when it is one on `T`-valued points for every `S`-scheme `T`.

A natural transformation of represented monoid presheaves induces a homomorphism of the
representing objects with their monoid structures transported by `MonObj.ofRepresentableBy`.

## Main declarations

* `CategoryTheory.isMonHom_iff_forall_one_comp_mul_comp`: `IsMonHom f` holds exactly when
  postcomposition with `f` preserves the unit and multiplication of all point monoids. Its
  additive form is `CategoryTheory.isAddMonHom_iff_forall_zero_comp_add_comp`.
* `CategoryTheory.homMulEquivToProd`: the points of a product `M ⊗ N` of monoid objects are the
  pairs of points of `M` and `N`, as monoids.
* `CategoryTheory.Functor.RepresentableBy.isMonHom_homOfNatTrans`: the morphism of representing
  objects induced by a natural transformation preserves the transported monoid structures.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj CategoryTheory.AddMonObj

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A morphism of monoid objects in a cartesian monoidal category is a monoid homomorphism exactly
when, for every test object `X`, postcomposition with it preserves the unit and the multiplication
of the monoid `X ⟶ M` of `X`-valued points. -/
@[to_additive /-- A morphism of additive monoid objects in a cartesian monoidal category is an
additive monoid homomorphism exactly when, for every test object `X`, postcomposition with it
preserves the zero and the addition of the additive monoid `X ⟶ M` of `X`-valued points. -/]
theorem isMonHom_iff_forall_one_comp_mul_comp {M N : C} [MonObj M] [MonObj N] (f : M ⟶ N) :
    IsMonHom f ↔ ∀ X : C, (1 : X ⟶ M) ≫ f = 1 ∧
      ∀ x y : X ⟶ M, (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
  refine ⟨fun _ X ↦ ⟨MonObj.one_comp f, fun x y ↦ MonObj.mul_comp x y f⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · -- The unit is the unit point over the tensor unit.
    simpa [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _)] using (h (𝟙_ C)).1
  · -- The multiplication is the product of the two universal points `fst` and `snd`.
    simpa [Hom.mul_def, lift_fst_snd, lift_fst_comp_snd_comp] using
      (h (M ⊗ M)).2 (fst M M) (snd M M)

/-- **The points of a product of monoid objects are the pairs of points**, as monoids: the
bijection `homEquivToProd` between `X ⟶ M ⊗ N` and `(X ⟶ M) × (X ⟶ N)` given by the two
projections preserves the pointwise multiplication. -/
def homMulEquivToProd [BraidedCategory C] (X M N : C) [MonObj M] [MonObj N] :
    (X ⟶ M ⊗ N) ≃* (X ⟶ M) × (X ⟶ N) where
  toEquiv := homEquivToProd
  map_mul' f g := Prod.ext (MonObj.mul_comp f g (fst M N)) (MonObj.mul_comp f g (snd M N))

section

variable [BraidedCategory C] {X M N : C} [MonObj M] [MonObj N]

/-- A point of `M ⊗ N` corresponds to its two projections. -/
@[simp]
theorem homMulEquivToProd_apply (f : X ⟶ M ⊗ N) :
    homMulEquivToProd X M N f = (f ≫ fst M N, f ≫ snd M N) :=
  (rfl)

/-- A pair of points corresponds to the point `lift` of `M ⊗ N`. -/
@[simp]
theorem homMulEquivToProd_symm_apply (p : (X ⟶ M) × (X ⟶ N)) :
    (homMulEquivToProd X M N).symm p = lift p.1 p.2 :=
  (rfl)

end

/-- A natural transformation of represented monoid presheaves induces a monoid
homomorphism of the representing objects with their transported monoid structures. -/
theorem Functor.RepresentableBy.isMonHom_homOfNatTrans {P Q : C}
    {F G : Cᵒᵖ ⥤ MonCat.{w}} (eF : (F ⋙ forget MonCat).RepresentableBy P)
    (eG : (G ⋙ forget MonCat).RepresentableBy Q) (α : F ⟶ G) :
    letI := MonObj.ofRepresentableBy P F eF
    letI := MonObj.ofRepresentableBy Q G eG
    IsMonHom (eF.homOfNatTrans eG (whiskerRight α (forget MonCat))) := by
  let _ := MonObj.ofRepresentableBy P F eF
  let _ := MonObj.ofRepresentableBy Q G eG
  let g := eF.homOfNatTrans eG (whiskerRight α (forget MonCat))
  have hcomp {T : C} (a : T ⟶ P) :
      eG.homEquiv' (a ≫ g) = α.app (Opposite.op T) (eF.homEquiv' a) :=
    eF.homEquiv_comp_homOfNatTrans eG (whiskerRight α (forget MonCat)) a
  -- The presheaf value universe can differ from the hom universe, so use the
  -- defining formulas of the transported structure on the unit and universal pair.
  suffices IsMonHom g by exact this
  constructor
  · apply eG.homEquiv'.injective
    rw [hcomp]
    simp only [MonObj.ofRepresentableBy_one, Equiv.apply_symm_apply, map_one]
  · apply eG.homEquiv'.injective
    calc
      eG.homEquiv' (μ[P] ≫ g) =
          α.app _ (eF.homEquiv' (fst P P)) * α.app _ (eF.homEquiv' (snd P P)) := by
        rw [hcomp, MonObj.ofRepresentableBy_mul, Equiv.apply_symm_apply, map_mul]
      _ = _ := by
        rw [eG.homEquiv'_comp, MonObj.ofRepresentableBy_mul, Equiv.apply_symm_apply, map_mul]
        simp only [← eG.homEquiv'_comp, tensorHom_fst, tensorHom_snd]
        rw [hcomp (fst P P), hcomp (snd P P)]

end CategoryTheory
