/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.SimpleRepresentatives
public import TauCeti.CategoryTheory.Simple.Classes
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Comparisons on scalar-ended representatives

For a Hom-orthogonal family whose endomorphisms are scalars, any family of comparisons between
linear functors is compatible with all morphisms between representatives. This removes a separate
naturality obligation in the simple-representative extension, without adding a field hypothesis.
-/

public section

open CategoryTheory

namespace TauCeti.SimpleRepresentativeData

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {ι : Type w} (R : ι → C)

/-- On a Hom-orthogonal family it suffices to check compatibility with each endomorphism ring. -/
def ofEndomorphisms (orthogonal : HomOrthogonal R)
    (app : ∀ i, F.obj (R i) ⟶ G.obj (R i))
    (h : ∀ i (f : (R i ⟶ R i)), F.map f ≫ app i = app i ≫ G.map f) :
    SimpleRepresentativeData (F := F) (G := G) R where
  app := app
  naturality i j f := by
    by_cases hij : i = j
    · subst j
      exact h i f
    · rw [orthogonal.eq_zero hij f]
      simp

/-- The endomorphism construction keeps its prescribed component. -/
@[simp] theorem ofEndomorphisms_app (orthogonal : HomOrthogonal R)
    (app : ∀ i, F.obj (R i) ⟶ G.obj (R i))
    (h : ∀ i (f : R i ⟶ R i), F.map f ≫ app i = app i ≫ G.map f) (i : ι) :
    (ofEndomorphisms R orthogonal app h).app i = app i := by
  rfl

variable {k : Type w'} [Semiring k] [Linear k C] [Linear k D]
  [F.Linear k] [G.Linear k]

omit [F.Additive] [G.Additive] in
/-- A scalar endomorphism is compatible with any comparison between linear functors. -/
theorem naturality_of_scalar (app : ∀ i, F.obj (R i) ⟶ G.obj (R i))
    (scalar : ∀ i (f : (R i ⟶ R i)), ∃ r : k, f = r • 𝟙 (R i))
    (i : ι) (f : (R i ⟶ R i)) : F.map f ≫ app i = app i ≫ G.map f := by
  obtain ⟨r, rfl⟩ := scalar i f
  simp

/-- Arbitrary components between linear functors give compatible representative data when
the representative family is Hom-orthogonal and all its endomorphisms are scalar. -/
def ofScalars (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : (R i ⟶ R i)), ∃ r : k, f = r • 𝟙 (R i))
    (app : ∀ i, F.obj (R i) ⟶ G.obj (R i)) :
    SimpleRepresentativeData (F := F) (G := G) R where
  app := app
  naturality := (ofEndomorphisms R orthogonal app (naturality_of_scalar R app scalar)).naturality

/-- The scalar construction keeps its prescribed component. -/
@[simp] theorem ofScalars_app (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : R i ⟶ R i), ∃ r : k, f = r • 𝟙 (R i))
    (app : ∀ i, F.obj (R i) ⟶ G.obj (R i)) (i : ι) :
    (ofScalars R orthogonal scalar app).app i = app i := by
  rfl

end TauCeti.SimpleRepresentativeData

namespace TauCeti

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {k : Type w'} [Semiring k] [Linear k C] [Linear k D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  {ι : Type w} (R : ι → C) [∀ i, Simple (R i)]

noncomputable section

/-- Isomorphisms on a covering Hom-orthogonal scalar-ended family extend naturally.
Linearity proves all representative naturality equations; no monoidality is asserted. -/
def extendScalarRepresentativeIso (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : R i ⟶ R i), ∃ r : k, f = r • 𝟙 (R i))
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i)) : F ≅ G :=
  extendRepresentativeIso R index cover a
    (SimpleRepresentativeData.ofScalars R orthogonal scalar (fun i ↦ (a i).hom)).naturality

/-- The scalar-ended extension agrees with its prescribed isomorphisms on representatives. -/
@[simp] theorem extendScalarRepresentativeIso_hom_app (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : R i ⟶ R i), ∃ r : k, f = r • 𝟙 (R i))
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i)) (i : ι) :
    (extendScalarRepresentativeIso R orthogonal scalar index cover a).hom.app (R i) =
      (a i).hom := by
  apply extendRepresentativeIso_hom_app

/-- The inverse scalar-ended extension agrees on each chosen representative. -/
@[simp] theorem extendScalarRepresentativeIso_inv_app (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : R i ⟶ R i), ∃ r : k, f = r • 𝟙 (R i))
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i)) (i : ι) :
    (extendScalarRepresentativeIso R orthogonal scalar index cover a).inv.app (R i) =
      (a i).inv := by
  apply extendRepresentativeIso_inv_app

/-- The extended isomorphism is independent of the covering isomorphisms and indices. -/
theorem extendScalarRepresentativeIso_eq (orthogonal : HomOrthogonal R)
    (scalar : ∀ i (f : R i ⟶ R i), ∃ r : k, f = r • 𝟙 (R i))
    (index index' : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (cover' : ∀ (S : C) [Simple S], S ≅ R (index' S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i)) :
    extendScalarRepresentativeIso R orthogonal scalar index cover a =
      extendScalarRepresentativeIso R orthogonal scalar index' cover' a := by
  apply Iso.ext
  apply natTrans_ext_of_representatives R index cover
  intro i
  simp

end
end TauCeti

namespace TauCeti

universe v u v' u' w

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [Linear k D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

noncomputable section

/-- Isomorphisms on the chosen simple classes extend naturally over an algebraically closed
field when the simple endomorphism spaces are finite-dimensional. Schur's lemma supplies
compatibility, and the skeleton supplies the covering representatives. -/
def extendSimpleClassesIso (a : ∀ S : SimpleClasses C, F.obj S.repr ≅ G.obj S.repr) : F ≅ G :=
  extendScalarRepresentativeIso (SimpleClasses.repr (C := C))
    SimpleClasses.homOrthogonal_repr
    (fun _ f ↦ by obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k f; exact ⟨r, hr.symm⟩)
    SimpleClasses.classOf (fun S _ ↦ (SimpleClasses.classOfReprIso S).symm) a

/-- The extension on simple classes has the prescribed components. -/
@[simp] theorem extendSimpleClassesIso_hom_app
    (a : ∀ S : SimpleClasses C, F.obj S.repr ≅ G.obj S.repr) (S : SimpleClasses C) :
    (extendSimpleClassesIso k a).hom.app S.repr = (a S).hom := by
  apply extendScalarRepresentativeIso_hom_app

/-- The inverse extension on simple classes has the prescribed inverse components. -/
@[simp] theorem extendSimpleClassesIso_inv_app
    (a : ∀ S : SimpleClasses C, F.obj S.repr ≅ G.obj S.repr) (S : SimpleClasses C) :
    (extendSimpleClassesIso k a).inv.app S.repr = (a S).inv := by
  apply extendScalarRepresentativeIso_inv_app

end
end TauCeti
