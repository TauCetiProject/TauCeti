/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.StraighteningSimplex.Homotopy

/-!
# The singular functor of the straightening simplices

The cosimplicial quotient gives a realization–singular adjunction. The comparison
to the standard simplex acts by precomposition and is compatible with cartesian
products, as needed for the tensor strength of unstraightening.
-/

@[expose] public section

open CategoryTheory Simplicial PartialOrder Opposite SimplexCategory SSet MonoidalCategory
  CartesianMonoidalCategory

universe u

namespace SimplexCategory.straighteningSimplex

noncomputable section

/-- The singular functor whose simplices in degree `n` are maps out of `Qⁿ`. -/
def singular : SSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} straighteningSimplex

/-- Realization using the straightening simplices, extended by colimits. -/
def realization : SSet.{u} ⥤ SSet.{u} :=
  SSet.stdSimplex.leftKanExtension straighteningSimplex

/-- Realization in the straightening simplices is left adjoint to their singular functor. -/
def adjunction : realization.{u} ⊣ singular :=
  (Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit straighteningSimplex) :)

instance : realization.{u}.IsLeftAdjoint := adjunction.isLeftAdjoint

instance : singular.{u}.IsRightAdjoint := adjunction.isRightAdjoint

instance : singular.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts singular

variable {X Y : SSet.{u}} {m n : ℕ}

/-- The simplices of the singular construction are maps out of the quotients. -/
def simplexEquiv :
    (singular.obj X) _⦋n⦌ ≃ (straighteningSimplex.obj ⦋n⦌ ⟶ X) :=
  Equiv.ulift

/-- Precomposition with the largest-element comparison in each cosimplicial degree. -/
def comparison : 𝟭 SSet.{u} ⟶ singular where
  app X :=
    { app d := TypeCat.ofHom fun x ↦ ULift.up (lastVertex.app d.unop ≫ yonedaEquiv.symm x)
      naturality := by
        intro d e f
        ext x
        apply ULift.ext
        change lastVertex.app e.unop ≫ yonedaEquiv.symm (X.map f x) =
          (straighteningSimplex).map f.unop ≫ lastVertex.app d.unop ≫ yonedaEquiv.symm x
        erw [← Category.assoc, lastVertex.naturality, Category.assoc,
          yonedaEquiv_symm_map f.unop (X := X) x] }
  naturality {X Y} f := by
    ext d x
    apply ULift.ext
    change lastVertex.app d.unop ≫ yonedaEquiv.symm (f.app d x) =
      (lastVertex.app d.unop ≫ yonedaEquiv.symm x) ≫ f
    rw [← yonedaEquiv_symm_comp, Category.assoc]

@[simp]
lemma simplexEquiv_comparison (x : X _⦋n⦌) :
    dsimp% simplexEquiv ((comparison.app X).app _ x) =
      lastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm x :=
  rfl

@[simp]
lemma simplexEquiv_map (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (singular.obj X) _⦋n⦌) :
    simplexEquiv ((singular.obj X).map f.op x) =
      (straighteningSimplex).map f ≫ simplexEquiv x :=
  rfl

@[simp]
lemma simplexEquiv_map_app (f : X ⟶ Y) (x : (singular.obj X) _⦋n⦌) :
    simplexEquiv ((singular.map f).app _ x) = simplexEquiv x ≫ f :=
  rfl

/-- On simplices, the tensor comparison pairs the two maps from the same quotient. -/
@[simp]
lemma simplexEquiv_μ (x : (singular.obj X) _⦋n⦌) (y : (singular.obj Y) _⦋n⦌) :
    dsimp% simplexEquiv ((Functor.LaxMonoidal.μ singular X Y).app (op ⦋n⦌) (x, y)) =
      lift (simplexEquiv x) (simplexEquiv y) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, ← simplexEquiv_map_app]
    have h := congrArg (fun f ↦ f.app (op ⦋n⦌) (x, y)) (Functor.Monoidal.μ_fst singular X Y)
    exact congrArg (simplexEquiv (X := X) (n := n)) h
  · rw [lift_snd, ← simplexEquiv_map_app]
    have h := congrArg (fun f ↦ f.app (op ⦋n⦌) (x, y)) (Functor.Monoidal.μ_snd singular X Y)
    exact congrArg (simplexEquiv (X := Y) (n := n)) h

/-- The comparison embeds every simplicial set into its singular construction. -/
instance mono_comparison (X : SSet.{u}) : Mono (comparison.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  rw [CategoryTheory.mono_iff_injective]
  intro x y he
  have h := congrArg (fun a ↦ sectionMap ⦋d⦌ ≫ simplexEquiv a) he
  dsimp only at h
  erw [simplexEquiv_comparison, simplexEquiv_comparison, ← Category.assoc, ← Category.assoc,
    sectionMap_lastVertex, Category.id_comp, Category.id_comp] at h
  exact yonedaEquiv.symm.injective h

end

end SimplexCategory.straighteningSimplex
