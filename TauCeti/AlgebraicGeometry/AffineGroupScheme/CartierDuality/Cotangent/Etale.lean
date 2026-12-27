/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Etale
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Unramified
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-!
# The conormal criterion for an étale finite locally free group scheme

The structure morphism of a finite locally free commutative group scheme over an affine base
is étale precisely when its conormal module at the identity is zero. Here the conormal is the
value of the contravariant functor `cotangentSpaceFunctor` on the group scheme.

## Main results

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.etale_iff_algebraEtale_coordinateHopfAlgebra`:
  the group scheme is étale if and only if its coordinate Hopf algebra is étale over the base.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.etale_iff_isZero_cotangentSpaceFunctor_obj`:
  the group scheme is étale if and only if its conormal module is zero.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*, §2.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

/-- A finite locally free commutative affine group scheme is étale over its base if and only
if its coordinate Hopf algebra is étale over the base ring. -/
theorem etale_iff_algebraEtale_coordinateHopfAlgebra {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    Etale G.obj.obj.X.hom ↔ Algebra.Etale R (coordinateHopfAlgebra R G) := by
  let i : ((hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R G).obj)).X ≅
      G.obj.obj.X :=
    (Grp.forget _).mapIso (hopfSpecCoordinateHopfAlgebraGrpIso R G)
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← MorphismProperty.over_iso_iff (@Etale) i, ← algebraEtale_iff_etale_hopfSpec]

/-- A finite locally free commutative affine group scheme is étale over its base if and only
if its conormal module is zero. -/
theorem etale_iff_isZero_cotangentSpaceFunctor_obj {R : Type u} [CommRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    Etale G.obj.obj.X.hom ↔ Limits.IsZero ((cotangentSpaceFunctor R).obj (op G)) := by
  let H := coordinateHopfAlgebra R G
  rw [etale_iff_algebraEtale_coordinateHopfAlgebra, cotangentSpaceFunctor_obj,
    ModuleCat.isZero_iff_subsingleton,
    ← HopfAlgebra.formallyUnramified_iff_subsingleton_cotangentSpace R H]
  have : Module.FinitePresentation R H := Module.finitePresentation_of_projective R H
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ Algebra.Etale.of_formallyUnramified_of_flat⟩

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
