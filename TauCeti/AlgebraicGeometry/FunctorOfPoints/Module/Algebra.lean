/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Algebras over a functor, pointwise

Evaluation `Module.eval x : Module F ⥤ ModuleCat A` at a point `x ∈ F(A)` is a monoidal functor
with identity structure maps, since the tensor product and unit of `Module F` are pointwise. So a
monoid object `𝒜` of `Module F` (a quasi-coherent algebra over `F`) has a monoid object of
`A`-modules `monAt 𝒜 x`, an `A`-algebra, at every point, and its base change isomorphisms are
isomorphisms of monoid objects.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.eval x`: evaluation at a point, with its `Monoidal` instance.
* `TauCeti.FunctorOfPoints.Module.monAt 𝒜 x`: the value of a monoid object at a point.
* `TauCeti.FunctorOfPoints.Module.baseChangeMonIso 𝒜 φ x`: the base change isomorphism
  `B ⊗_A 𝒜_x ≅ 𝒜_{F(φ) x}` of monoid objects.
-/

@[expose] public section

universe u

open CategoryTheory Opposite MonoidalCategory MonObj

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- Evaluation of modules over `F` at a point `x ∈ F(A)`. -/
@[simps]
noncomputable def eval {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    Module F ⥤ ModuleCat.{u} A where
  obj M := M.obj x
  map f := f.app x

/-- Evaluation at a point is monoidal, with identity structure maps: the tensor product and unit
of `Module F` are computed pointwise. -/
noncomputable instance {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : (eval x).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by dsimp; erw [Category.id_comp, Category.comp_id]; rfl
      μIso_hom_natural_right _ _ := by dsimp; erw [Category.id_comp, Category.comp_id]; rfl
      associativity _ _ _ := by
        dsimp; erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
      left_unitality _ := by
        dsimp; erw [id_whiskerRight, Category.id_comp, Category.id_comp]; rfl
      right_unitality _ := by
        dsimp; erw [whiskerLeft_id, Category.id_comp, Category.id_comp]; rfl }

@[simp]
lemma eval_ε {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    Functor.LaxMonoidal.ε (eval x) = 𝟙 (𝟙_ (ModuleCat.{u} A)) := (rfl)

@[simp]
lemma eval_μ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) (M N : Module F) :
    Functor.LaxMonoidal.μ (eval x) M N = 𝟙 (M.obj x ⊗ N.obj x) := (rfl)

variable (𝒜 : Mon (Module F))

/-- The monoid object of `A`-modules, that is the `A`-algebra, of a monoid `𝒜` in `Module F` at a
point `x ∈ F(A)`. -/
noncomputable abbrev monAt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : Mon (ModuleCat.{u} A) :=
  (eval x).mapMon.obj 𝒜

/-- The base change isomorphism of `𝒜` along `φ : A ⟶ B` at `x ∈ F(A)` is an isomorphism of
monoid objects `B ⊗_A 𝒜_x ≅ 𝒜_{F(φ) x}`. -/
noncomputable def baseChangeMonIso {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))) :
    (ModuleCat.extendScalars.{u, u, u} (φ.hom : A →+* B)).mapMon.obj (monAt 𝒜 x) ≅
      monAt 𝒜 (F.map φ.op.op x) :=
  Mon.mkIso (𝒜.X.baseChange φ x) (by
      have h := (MonObj.one : 𝟙_ (Module F) ⟶ 𝒜.X).naturality φ x
      erw [Functor.obj.η_def, Functor.obj.η_def, Functor.obj.η_def, eval_ε, eval_ε,
        Category.id_comp, Category.id_comp, eval_map, eval_map]
      exact (Category.assoc _ _ _).trans
        ((congrArg _ h).trans (Functor.Monoidal.ε_η_assoc _ _))) (by
      have h := (MonObj.mul : 𝒜.X ⊗ 𝒜.X ⟶ 𝒜.X).naturality φ x
      erw [tensorObj_baseChange_hom] at h
      erw [Functor.obj.μ_def, Functor.obj.μ_def, Functor.obj.μ_def, eval_μ, eval_μ,
        Category.id_comp, Category.id_comp, eval_map, eval_map]
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (h.trans (Category.assoc _ _ _))).trans
          (Functor.Monoidal.μ_δ_assoc _ _ _ _)))

end Module

end TauCeti.FunctorOfPoints
