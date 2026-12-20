/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Sheafify
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Singular cochain presheaves and their sheafification

The degree-`n` singular cochain presheaf of a space assigns to an open set its degree-`n`
singular cochains. The restrictions are induced by inclusions of open sets, and the ordinary
singular coboundary gives the differential of the cochain complex. Restriction of singular
cochains to a smaller open is surjective, since the inclusion of singular chains in each
degree is a split monomorphism. Thus each term of the presheaf complex is flasque.

We construct the complex of presheaves from the singular chain functor and the existing
linear Yoneda cochain functor, and its degreewise sheafification with the canonical cochain
map from the presheaf complex. For ordinary abelian group coefficients, take the chain
coefficient object `ℤ` and the cochain value object the specified abelian group in the
category of `ℤ`-modules. These complexes supply the presheaf and sheafification used in
the singular-cochain resolution of the constant sheaf on Hausdorff CW complexes.

## References

The presheaf complex, sheafification and surjectivity of restrictions are adapted from
Paul-Lez/HodgeConjecture:

* [Cochain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Sheaf/Cochain.lean)
* [CochainFlasque.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/CochainFlasque.lean)
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat

variable {C : Type v} [Category.{u} C] [Limits.HasCoproducts.{u} C]
  (X : TopCat.{u}) (R : C) (k : Type u) [Ring k]

section Preadditive

variable [Preadditive C] [Linear k C] (M : C)

/-- The complex of presheaves on `X` whose sections are singular cochains on each open. -/
@[expose] def singularCochainPresheafComplex : CochainComplex (X.Presheaf (ModuleCat.{u} k)) ℕ :=
  ((Opens.toTopCat X).op ⋙ ((AlgebraicTopology.singularChainComplexFunctor C).obj R).op ⋙
    TauCeti.ChainComplex.linearYonedaFunctor k M).asHomologicalComplex

/-- The degreewise sheafification of the singular cochain presheaf complex. -/
@[expose] def singularCochainSheafComplex : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (X.singularCochainPresheafComplex R k M)

/-- The term of the sheaf complex in degree `n` is the sheafification of the corresponding
presheaf. -/
@[simp]
theorem singularCochainSheafComplex_X (n : ℕ) :
    (X.singularCochainSheafComplex R k M).X n =
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
        ((X.singularCochainPresheafComplex R k M).X n) := rfl

/-- The differential of the sheaf complex is the sheafification of the presheaf differential. -/
@[simp]
theorem singularCochainSheafComplex_d (i j : ℕ) :
    (X.singularCochainSheafComplex R k M).d i j =
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map
        ((X.singularCochainPresheafComplex R k M).d i j) := rfl

/-- The canonical map sending a cochain to the section of the sheaf represented by its germs. -/
def singularCochainSheafificationUnit :
    X.singularCochainPresheafComplex R k M ⟶
      ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainSheafComplex R k M) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).unit.app _

/-- In each degree the canonical map is the usual sheafification unit. -/
@[simp]
theorem singularCochainSheafificationUnit_f (n : ℕ) :
    (X.singularCochainSheafificationUnit R k M).f n =
      toSheafify (Opens.grothendieckTopology X) ((X.singularCochainPresheafComplex R k M).X n) := by
  rw [singularCochainSheafificationUnit, Adjunction.mapHomologicalComplex_unit_app_f]
  rfl

/-- A raw singular cochain on a smaller open extends to the larger open in each degree. -/
theorem singularCochainPresheafComplex_X_map_surjective {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    Function.Surjective (((X.singularCochainPresheafComplex R k M).X n).map i.op) := by
  let f := (Opens.toTopCat X).map i
  have : Mono f := (TopCat.mono_iff_injective f).2 (Set.inclusion_injective i.le)
  have : Mono (TopCat.toSSet.map f) := Functor.map_mono _ _
  have hs : IsSplitMono ((SSet.chainComplexMap (TopCat.toSSet.map f) R).f n) :=
    TauCeti.isSplitMono_sigmaMap' (fun _ ↦ R) ((TopCat.toSSet.map f).app (op (.mk n)))
      ((CategoryTheory.mono_iff_injective _).1 inferInstance)
  obtain ⟨⟨r, hr⟩⟩ := hs.exists_splitMono
  intro g
  change ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex R).X n ⟶ M at g
  refine ⟨r ≫ g, ?_⟩
  change (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ r ≫ g = g
  rw [← Category.assoc, hr, Category.id_comp]

/-- Each presheaf of singular cochains is flasque. -/
instance singularCochainPresheafComplex_X_isFlasque (n : ℕ) :
    Presheaf.IsFlasque ((X.singularCochainPresheafComplex R k M).X n) where
  epi i := (ModuleCat.epi_iff_surjective _).2
    (X.singularCochainPresheafComplex_X_map_surjective R k M i.unop n)

end Preadditive

section Abelian

variable [Abelian C] [Linear k C] (M : C)

/-- Sections of the degree-`n` presheaf over `U` are singular cochains of `U`. -/
@[simp]
theorem singularCochainPresheafComplex_X_obj (U : Opens X) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).obj (op U) =
      (((Opens.toTopCat X).obj U).singularCochainComplex R k M).X n := rfl

/-- The differential is the ordinary singular coboundary on each open. -/
@[simp]
theorem singularCochainPresheafComplex_d_app (U : Opens X) (i j : ℕ) :
    ((X.singularCochainPresheafComplex R k M).d i j).app (op U) =
      (((Opens.toTopCat X).obj U).singularCochainComplex R k M).d i j := rfl

/-- Restriction along an inclusion of opens is the induced singular cochain map. -/
@[simp]
theorem singularCochainPresheafComplex_X_map {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    ((X.singularCochainPresheafComplex R k M).X n).map i.op =
      (singularCochainComplexMap (R := R) (k := k) (M := M) ((Opens.toTopCat X).map i)).f n :=
  rfl

end Abelian

end TopCat
