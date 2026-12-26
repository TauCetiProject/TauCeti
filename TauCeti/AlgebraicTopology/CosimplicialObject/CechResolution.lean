/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.AlgebraicTopology.CosimplicialObject.CechExtraDegeneracy
public import TauCeti.CategoryTheory.Linear.FreeCoyoneda

/-!
# The projective Čech resolution of constant coefficients

A weakly initial object with chosen nonempty finite coproducts resolves the constant
rank-one module. The terms are free modules on covariant representables. Exactness is
tested objectwise, where the augmented nerve has an extra degeneracy. Neither smallness
of the category of objects nor enough injectives in the diagram category is needed.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe u v

namespace CategoryTheory

namespace SimplicialObject.Augmented.ExtraDegeneracy

/-- An additive functor taking an augmented simplicial object to a split one takes
its alternating-face augmentation to a quasi-isomorphism. -/
theorem quasiIso_map_ε {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (X : SimplicialObject.Augmented C) (F : C ⥤ D) [F.Additive]
    (ed : ExtraDegeneracy (((Augmented.whiskering _ _).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) := by
  let Y := ((Augmented.whiskering _ _).obj F).obj X
  let e := alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let e' := singleMapHomologicalComplex F (ComplexShape.down ℕ) 0
  have h : (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫
      e'.hom.app X.right = e.hom.app X.left ≫ AlternatingFaceMapComplex.ε.app Y := by
    apply (ChainComplex.toSingle₀Equiv _ _).injective
    apply Subtype.ext
    change (((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫
      e'.hom.app X.right).f 0) = (e.hom.app X.left ≫ AlternatingFaceMapComplex.ε.app Y).f 0
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f, Category.id_comp,
      AlternatingFaceMapComplex.ε_app_f_zero]
    simp only [Functor.comp_obj, drop_obj, Functor.mapHomologicalComplex_obj_X,
      alternatingFaceMapComplex_obj_X, ChainComplex.single₀_obj_zero, point_obj,
      Functor.mapHomologicalComplex_map_f, AlternatingFaceMapComplex.ε_app_f_zero, Functor.id_obj]
    erw [singleMapHomologicalComplex_hom_app_self]
    change F.map (X.hom.app (op ⦋0⦌)) ≫ (F.map (𝟙 _) ≫ 𝟙 _) = _
    rw [Functor.map_id, Category.id_comp]
    rfl
  erw [← quasiIso_iff_comp_right _ (e'.hom.app X.right), h, quasiIso_iff_comp_left]
  exact ed.homotopyEquiv.quasiIso_hom

end SimplicialObject.Augmented.ExtraDegeneracy

namespace CechCoproduct

variable {C : Type u} [Category.{v} C] {U : C} (X : CechCoproduct U)
  (R : Type v) [CommRing R]

/-- The augmented simplicial object of free modules on the Čech nerve. -/
abbrev freeNerve : SimplicialObject.Augmented (C ⥤ ModuleCat.{v} R) :=
  ((Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.free R))).obj X.representableNerve

/-- The augmentation point is the constant rank-one module. -/
@[expose] def pointIso : (X.freeNerve R).right ≅ (Functor.const C).obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun _ ↦ (Functor.Monoidal.εIso (ModuleCat.free R)).symm)
    (fun {Y Z} g ↦ by
      change (ModuleCat.free R).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      erw [Functor.map_id, Category.id_comp])

/-- The linearized Čech nerve resolves the constant rank-one module. -/
@[expose] def resolution (h : ∀ T : C, Nonempty (U ⟶ T)) :
    ProjectiveResolution ((Functor.const C).obj (ModuleCat.of R R)) where
  complex := (alternatingFaceMapComplex _).obj (X.freeNerve R).left
  projective n := freeCoyoneda.projective (R := R) (X.obj n)
  π := AlternatingFaceMapComplex.ε.app (X.freeNerve R) ≫
    (ChainComplex.single₀ _).map (X.pointIso R).hom
  quasiIso := by
    apply (quasiIso_iff_comp_right _ ((ChainComplex.single₀ _).map (X.pointIso R).hom)).mpr
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro T
    obtain ⟨f⟩ := h T
    exact (X.extraDegeneracy f).map (ModuleCat.free R) |>.quasiIso_map_ε
      (X.freeNerve R) ((evaluation C (ModuleCat R)).obj T)

end CechCoproduct

end CategoryTheory
