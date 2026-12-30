/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# Surjectivity on Galois points

A finite-type morphism surjective on prime spectra induces a surjection on points over any
algebraically closed field.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GaloisPoints

universe u v w

variable {k : Type u} [CommRing k]

variable {A B : _root_.CommHopfAlgCat.{v} k} (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L]

/-- A finite-type map of commutative Hopf algebras that is surjective on prime spectra
induces a surjection on points valued in an algebraically closed field. -/
theorem map_surjective_of_comap_surjective (f : A ⟶ B) (hfinite : f.hom.toAlgHom.FiniteType)
    (hs : Function.Surjective (PrimeSpectrum.comap f.hom.toAlgHom.toRingHom)) :
    Function.Surjective (map L f.hom) := by
  intro y
  obtain ⟨p, rfl⟩ := (equiv k A L).surjective y
  obtain ⟨q, hq⟩ := AlgHom.surjective_comp_right_of_comap_surjective
    f.hom.toAlgHom hfinite hs p.ofConv
  refine ⟨equiv k B L (toConv q), ?_⟩
  rw [map_equiv, BialgHom.mapDomain_apply, ofConv_toConv]
  apply congrArg (equiv k A L)
  apply WithConv.ofConv_injective
  exact hq

end TauCeti.GaloisPoints
