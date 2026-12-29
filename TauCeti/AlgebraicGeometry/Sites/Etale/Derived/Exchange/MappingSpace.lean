/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.InjectiveReplacement
public import TauCeti.Algebra.Homology.LinearHomComplex.Adjunction.Replacement
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicTopology.DoldKan.WeakEquivalence
import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Mapping space models for the derived étale adjunction

For any complex `K` on the target and K-injective `I` on the source, the
termwise direct image of `I` is K-injective by exactness of inverse image.
For inverse image, use a K-injective replacement of the termwise inverse
image of `K`, which represents derived inverse image by
`CategoryTheory.Functor.mapDerivedCategoryObjIsoInjectiveReplacement`. Precomposition
with the replacement map followed by termwise transposition compares the
two Hom complexes. This is a quasi-isomorphism and induces a weak homotopy
equivalence on their Dold–Kan mapping space models.

The replacement argument uses the construction of derived inverse and direct
images in the Stacks Project, Cohomology on Sites, Sections 21.18 and 21.19.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ : Type u} [Ring Λ]

/-- Termwise direct image preserves K-injectivity on the small étale site. Its image
under `DerivedCategory.Q` represents total direct image by
`CategoryTheory.Functor.rightDerivedFunctorObjIso`. -/
instance isKInjective_smallEtalePushforward
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((f.smallEtalePushforward (ModuleCat.{u} Λ)).mapHomologicalComplex (.up ℤ)).obj I) :=
  CochainComplex.isKInjective_map_of_adjunction (f.smallEtaleAdjunction (ModuleCat.{u} Λ)) I

/-- The comparison from the Hom complex out of resolved inverse image to the Hom complex
into termwise direct image of a K-injective complex induces a weak homotopy equivalence
of Dold–Kan mapping space models for the derived étale adjunction. -/
theorem isWeakHomotopyEquivalence_doldKan_smallEtaleAdjunction_linearHomComplexReplacementMap
    (K : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) [I.IsKInjective] :
    SSet.IsWeakHomotopyEquivalence (Functor.whiskerRight
      (Idempotents.DoldKan.Γ.map (HomologicalComplex.truncLE'Map
        ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).linearHomComplexReplacementMap ℤ K I)
        ComplexShape.embeddingDownNat))
      (CategoryTheory.forget (ModuleCat ℤ))) :=
  isWeakHomotopyEquivalence_doldKan_truncLE'Map _ (fun _ ↦ inferInstance)

end AlgebraicGeometry.Scheme.Hom
