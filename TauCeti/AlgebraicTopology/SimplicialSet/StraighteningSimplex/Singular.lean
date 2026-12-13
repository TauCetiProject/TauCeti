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

The cosimplicial quotient gives a realization–singular adjunction. The singular
functor is monoidal for the cartesian product. Its tensor map pairs maps out of
the same quotient and its unit is the unique map to the terminal simplicial set.
The comparison acts by precomposition. Its monoidality follows from
`NatTrans.IsMonoidal.of_cartesianMonoidalCategory`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2, the realization and singular functors
  of the cosimplicial object `Q` preceding Proposition 2.2.2.7.
-/

public section

open CategoryTheory Simplicial PartialOrder Opposite SimplexCategory SSet MonoidalCategory
  CartesianMonoidalCategory

universe u

namespace TauCeti.SimplexCategory.straighteningSimplex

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

/-- As a right adjoint the singular functor preserves finite products and hence is
monoidal for the cartesian product. -/
instance : singular.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts singular

variable {X Y : SSet.{u}} {m n : ℕ}

/-- The simplices of the singular construction are maps out of the quotients. -/
def simplexEquiv :
    (singular.obj X) _⦋n⦌ ≃ ((straighteningSimplex).obj ⦋n⦌ ⟶ X) :=
  Equiv.ulift

/-- Precomposition with the largest-element comparison in each cosimplicial degree. -/
def comparison : 𝟭 SSet.{u} ⟶ singular where
  app X :=
    { app d := TypeCat.ofHom fun x ↦ ULift.up (lastVertex.app d.unop ≫ yonedaEquiv.symm x)
      naturality := by
        intro d e f
        ext x
        apply ULift.ext
        -- In restricted Yoneda the simplex operator precomposes the representing map.
        -- Remove its universe lift before using naturality of the last-vertex map.
        change lastVertex.app e.unop ≫ yonedaEquiv.symm (X.map f x) =
          (straighteningSimplex).map f.unop ≫ lastVertex.app d.unop ≫ yonedaEquiv.symm x
        erw [← Category.assoc, lastVertex.naturality, Category.assoc,
          yonedaEquiv_symm_map f.unop (X := X) x] }
  naturality {X Y} f := by
    ext d x
    apply ULift.ext
    -- On morphisms of targets restricted Yoneda acts by postcomposition.
    change lastVertex.app d.unop ≫ yonedaEquiv.symm (f.app d x) =
      (lastVertex.app d.unop ≫ yonedaEquiv.symm x) ≫ f
    rw [← yonedaEquiv_symm_comp, Category.assoc]

@[simp]
lemma simplexEquiv_comparison (x : X _⦋n⦌) :
    dsimp% simplexEquiv ((comparison.app X).app _ x) =
      lastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm x :=
  (rfl)

@[simp]
lemma simplexEquiv_map (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (singular.obj X) _⦋n⦌) :
    simplexEquiv ((singular.obj X).map f.op x) =
      (straighteningSimplex).map f ≫ simplexEquiv x :=
  (rfl)

@[simp]
lemma simplexEquiv_map_app (f : X ⟶ Y) (x : (singular.obj X) _⦋n⦌) :
    simplexEquiv ((singular.map f).app _ x) = simplexEquiv x ≫ f :=
  (rfl)

/-- On each simplex the monoidal unit of the singular functor is the unique map
from the quotient to the terminal simplicial set. -/
@[simp]
lemma simplexEquiv_ε (x : (𝟙_ SSet.{u}) _⦋n⦌) :
    dsimp% simplexEquiv ((Functor.LaxMonoidal.ε singular).app (op ⦋n⦌) x) =
      toUnit _ :=
  toUnit_unique _ _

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

/-- The comparison on a pair of simplices is represented by the pairing of the
two maps obtained by precomposition with the largest-element comparison. -/
lemma simplexEquiv_comparison_prod (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    dsimp% simplexEquiv ((comparison.app (X ⊗ Y)).app (op ⦋n⦌) (x, y)) =
      lift (lastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm x) (lastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm y) := by
  have h : comparison.app (X ⊗ Y) =
      (comparison.app X ⊗ₘ comparison.app Y) ≫ Functor.LaxMonoidal.μ singular X Y :=
    (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := comparison) X Y)
  rw [h]
  exact simplexEquiv_μ ((comparison.app X).app _ x) ((comparison.app Y).app _ y)

/-- The comparison on the tensor unit agrees with the unit of the singular functor. -/
lemma comparison_unit :
    comparison.{u}.app (𝟙_ SSet.{u}) = Functor.LaxMonoidal.ε singular :=
  (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.unit (τ := comparison))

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
  simp only [simplexEquiv_comparison, sectionMap_lastVertex_assoc] at h
  exact yonedaEquiv.symm.injective h

end

end TauCeti.SimplexCategory.straighteningSimplex
