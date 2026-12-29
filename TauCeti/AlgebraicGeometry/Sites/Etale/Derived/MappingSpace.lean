/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.LinearHomComplex.Adjunction.Replacement
public import TauCeti.Algebra.Homology.LinearHomComplex.DerivedCategory
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.KInjective
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.AlgebraicTopology.DoldKan.WeakEquivalence

/-!
# Mapping space models for the derived étale adjunction

For a complex `K` on the target and a K-injective complex `I` on the source, the termwise
direct image of `I` is K-injective by exactness of inverse image. A K-injective resolution
of the termwise inverse image of `K` represents derived inverse image by
`CategoryTheory.Functor.mapDerivedCategoryIsoResolution`.

Precomposition with the resolution map followed by termwise transposition compares the two Hom
complexes. Apply `HomologicalComplex.Hom.isWeakHomotopyEquivalence_cochainToSSet_map` to
`Adjunction.linearHomComplexReplacementMap` over `ℤ`, using
`Adjunction.quasiIso_linearHomComplexReplacementMap` in each degree. The functor
`TauCeti.cochainToSSet` takes good truncation to nonpositive cochain degrees, followed by
Dold–Kan and forgetting to simplicial sets.

The resolution argument uses the construction of derived inverse and direct images in the
Stacks Project, Cohomology on Sites, Sections 21.18 and 21.19.
-/

public noncomputable section

open CategoryTheory DerivedCategory CochainComplex CochainComplex.HomComplex
open TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u w₁ w₂

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [Ring Λ]

local notation "A" => Sheaf Y.smallEtaleTopology (ModuleCat Λ)
local notation "B" => Sheaf X.smallEtaleTopology (ModuleCat Λ)
local notation "F" => f.smallEtalePullback (ModuleCat Λ)
local notation "G" => f.smallEtalePushforward (ModuleCat Λ)
local notation "a" => f.smallEtaleAdjunction (ModuleCat Λ)
local notation "Fℤ" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Gℤ" => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation "qA" => HomotopyCategory.quotient A (ComplexShape.up ℤ)
local notation "qB" => HomotopyCategory.quotient B (ComplexShape.up ℤ)

variable [HasDerivedCategory.{w₁} (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasKInjectiveResolutions (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- On connected components, the map of connective Dold–Kan models of the two Hom
complexes agrees with transposition along the derived étale adjunction. The comparison
uses the exact left derived image and the total right derived image of a K-injective complex.
For a quasi-isomorphism `s`, the left comparison identifies the derived inverse image with
the chosen resolution. -/
theorem smallEtaleAdjunction_mapπ₀_eq_derivedHomEquiv
    (K : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    {J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    (s : (Fℤ).obj K ⟶ J) (I : CochainComplex B ℤ) [I.IsKInjective]
    (x : SSet.π₀ ((cochainToSSet ℤ).obj (linearHomComplex ℤ J I))) :
    linearHomComplexHomologyZeroEquivDerivedHom K ((Gℤ).obj I)
        ((linearHomComplex ℤ K ((Gℤ).obj I)).cochainToSSetPiZeroEquivHomology
          (SSet.mapπ₀ ((cochainToSSet ℤ).map
            ((a).linearHomComplexReplacementMap ℤ (K := K) s I)) x)) ≫
        (G).rightDerivedFunctorUnith.app ((qB).obj I) =
      ((a).mapDerivedCategoryAdjunction.homEquiv _ _)
        ((F).mapDerivedCategoryFactorsh.hom.app ((qA).obj K) ≫ Qh.map ((qB).map s) ≫
          linearHomComplexHomologyZeroEquivDerivedHom J I
            ((linearHomComplex ℤ J I).cochainToSSetPiZeroEquivHomology x)) := by
  rw [cochainToSSetPiZeroEquivHomology_map]
  generalize (linearHomComplex ℤ J I).cochainToSSetPiZeroEquivHomology x = z
  obtain ⟨c, rfl⟩ := (homologyLinearEquiv ℤ J I 0).symm.surjective z
  induction c using CohomologyClass.rec with | mk c => ?_
  obtain ⟨b, rfl⟩ := (Cocycle.equivHom J I).surjective c
  let b' := ((a).mapHomologicalComplex (.up ℤ)).homEquiv K I (s ≫ b)
  have hb := (a).linearHomComplexReplacementMap_ofHom ℤ (K := K) s b
  have hc := homologyLinearEquiv_homologyMap_symm_mk ℤ
    ((a).linearHomComplexReplacementMap ℤ (K := K) s I)
    (Cocycle.ofHom b) (Cocycle.ofHom b') hb.symm
  have hc' := congrArg (homologyLinearEquiv ℤ K ((Gℤ).obj I) 0).symm hc
  rw [LinearEquiv.symm_apply_apply] at hc'
  have hrep : (Cocycle.equivHom J I) b = Cocycle.ofHom b := rfl
  rw [hrep, hc', linearHomComplexHomologyZeroEquivDerivedHom_mk,
    linearHomComplexHomologyZeroEquivDerivedHom_mk]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp,
    Adjunction.mapDerivedCategoryAdjunction_unit_fac_app_assoc]
  rw [← (G).rightDerivedFunctor.map_comp, ← Qh.map_comp, ← Functor.map_comp]
  have hn := (G).rightDerivedFunctorUnith.naturality ((qB).map (s ≫ b))
  dsimp only [Functor.comp_map] at hn
  -- The termwise image and the homotopy functor have definitionally equal quotient objects.
  erw [← hn]
  rw [Adjunction.mapHomotopyCategory_unit_app, Functor.mapHomotopyCategory_map]
  simp only [b', Adjunction.homEquiv_unit, ← Qh.map_comp_assoc, ← Functor.map_comp]

end AlgebraicGeometry.Scheme.Hom
