/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic

/-!
# Faithfully flat morphisms on Galois points

A faithfully flat finite-type morphism induces a surjection on points over an algebraically
closed field by lifting points through the points functor.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GaloisPoints

universe u v w

variable {k : Type u} [CommRing k]

variable {A B : _root_.CommHopfAlgCat.{v} k} (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L]

/-- A faithfully flat finite-type morphism of commutative Hopf algebras is surjective on points
valued in an algebraically closed field. -/
theorem map_surjective_of_faithfullyFlat (f : A ⟶ B) (hfinite : f.hom.toAlgHom.FiniteType)
    (hflat : f.hom.toAlgHom.toRingHom.FaithfullyFlat) : Function.Surjective (map L f.hom) := by
  intro y
  obtain ⟨p, rfl⟩ := (equiv k A L).surjective y
  obtain ⟨q, hq⟩ :=
    CommHopfAlgCat.mapPointsFunctor_app_surjective_of_faithfullyFlat L f hfinite hflat p
  -- The points functor bundles the same maps, so no rewrite changes the type of the witness.
  change WithConv (B →ₐ[k] L) at q
  refine ⟨equiv k B L q, ?_⟩
  rw [map_equiv, BialgHom.mapDomain_apply]
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hq
  exact congrArg (equiv k A L) hq

end TauCeti.GaloisPoints
