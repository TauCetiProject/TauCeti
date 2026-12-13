/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.HomotopyOrbits.Lifting
public import TauCeti.AlgebraicTopology.SimplicialSet.HomotopyOrbits.Replacement
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Comparing projective homotopy orbits with the base of a principal action

Apply ordinary orbits to a functorial projective cofibrant replacement.
For an action presenting a simplicial principal bundle, the canonical comparison
from these homotopy orbits to the base is a trivial fibration, and in particular
a Kan–Quillen weak equivalence. The comparison is natural in morphisms of such
bundles for a fixed acting simplicial monoid.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter V, Section 2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open HomotopicalAlgebra MorphismProperty CategoryTheory.Mod
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

variable (G : SSet.{u}) [MonObj G]

/-- The projective model for homotopy orbits, obtained by resolving the action
by free cells and taking ordinary orbits. -/
abbrev homotopyOrbits : Mod SSet G ⥤ SSet :=
  Projective.cofibrantReplacement G ⋙ orbits G

/-- The augmentation induces a natural comparison to ordinary orbits. -/
def homotopyOrbitsToOrbits : homotopyOrbits G ⟶ orbits G :=
  Functor.whiskerRight (Projective.augmentation G) (orbits G)

/-- The comparison to ordinary orbits is induced by the resolution map. -/
@[simp]
lemma homotopyOrbitsToOrbits_app (X : Mod SSet G) :
    (homotopyOrbitsToOrbits G).app X = (orbits G).map ((Projective.augmentation G).app X) :=
  (rfl)

namespace PrincipalBundle

variable {G} {Y : SSet.{u}} (X : Mod SSet G) (p : X.X ⟶ Y)
  (h : IsKernelPair p (snd G X.X) γ[G,X.X])

include h in
/-- The homotopy orbit comparison of a principal action is a trivial fibration. -/
theorem rlp_monomorphisms_homotopyOrbitsToOrbits :
    (monomorphisms SSet).rlp ((homotopyOrbitsToOrbits G).app X) := by
  rw [homotopyOrbitsToOrbits_app, rlp_monomorphisms_orbits_map_iff _ p h]
  exact Projective.rlp_monomorphisms_augmentation G X

variable [Epi p]

/-- The canonical map from the homotopy orbits of the total space to the base. -/
def homotopyOrbitComparison : (homotopyOrbits G).obj X ⟶ Y :=
  (homotopyOrbitsToOrbits G).app X ≫ (orbitsIso X p h).hom

/-- The comparison after the orbit projection recovers the augmented bundle projection. -/
@[reassoc (attr := simp)]
lemma orbitπ_homotopyOrbitComparison :
    orbitπ G ((Projective.cofibrantReplacement G).obj X) ≫ homotopyOrbitComparison X p h =
      ((Projective.augmentation G).app X).hom ≫ p := by
  rw [homotopyOrbitComparison, homotopyOrbitsToOrbits_app, orbitπ_map_assoc]
  exact congrArg (((Projective.augmentation G).app X).hom ≫ ·) (orbitπ_orbitsIso_hom X p h)

/-- The comparison with the base is a trivial fibration. -/
theorem rlp_monomorphisms_homotopyOrbitComparison :
    (monomorphisms SSet).rlp (homotopyOrbitComparison X p h) := by
  rw [homotopyOrbitComparison, homotopyOrbitsToOrbits_app]
  exact rlp_monomorphisms_orbits_map_comp_orbitsIso_hom ((Projective.augmentation G).app X) p h
    (Projective.rlp_monomorphisms_augmentation G X)

/-- The map from the projective homotopy orbits to the base is a weak equivalence. -/
theorem weakEquivalence_homotopyOrbitComparison :
    WeakEquivalence (homotopyOrbitComparison X p h) :=
  modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_homotopyOrbitComparison X p h)

/-- The comparison to the base is natural for equivariant maps of principal bundles. -/
@[reassoc]
theorem homotopyOrbitComparison_naturality {Q : Mod SSet G} {Y' : SSet.{u}}
    (q : Q ⟶ X) (p' : Q.X ⟶ Y') [Epi p'] (h' : IsKernelPair p' (snd G Q.X) γ[G,Q.X])
    (f : Y' ⟶ Y) (w : q.hom ≫ p = p' ≫ f) :
    (homotopyOrbits G).map q ≫ homotopyOrbitComparison X p h =
      homotopyOrbitComparison Q p' h' ≫ f := by
  rw [homotopyOrbitComparison, homotopyOrbitComparison, ← Category.assoc,
    (homotopyOrbitsToOrbits G).naturality, Category.assoc,
    orbitsIso_hom_naturality X q p h p' h' f w, Category.assoc]

include h in
/-- For maps of principal bundles, the map on homotopy orbits is a weak equivalence
exactly when the map on the bases is. -/
theorem weakEquivalence_homotopyOrbits_map_iff {Q : Mod SSet G} {Y' : SSet.{u}}
    (q : Q ⟶ X) (p' : Q.X ⟶ Y') [Epi p'] (h' : IsKernelPair p' (snd G Q.X) γ[G,Q.X])
    (f : Y' ⟶ Y) (w : q.hom ≫ p = p' ≫ f) :
    WeakEquivalence ((homotopyOrbits G).map q) ↔ WeakEquivalence f := by
  have := weakEquivalence_homotopyOrbitComparison X p h
  have := weakEquivalence_homotopyOrbitComparison Q p' h'
  rw [← weakEquivalence_postcomp_iff _ (homotopyOrbitComparison X p h),
    homotopyOrbitComparison_naturality X p h q p' h' f w, weakEquivalence_precomp_iff]

end PrincipalBundle

end SSet
