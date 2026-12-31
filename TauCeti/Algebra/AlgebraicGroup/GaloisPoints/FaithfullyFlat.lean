/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Smooth.SeparablePoint

/-!
# Surjectivity on Galois points

A finite-type morphism surjective on prime spectra induces a surjection on points over any
algebraically closed field. A smooth faithfully flat morphism induces a surjection on points over
any separably closed field: the fibre over a point is a nonempty smooth scheme.

## Main results

* `TauCeti.GaloisPoints.map_surjective_of_comap_surjective`: algebraically closed fields.
* `TauCeti.GaloisPoints.map_surjective_of_smooth`: separably closed fields.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u v w

variable {k : Type u} [CommRing k]

variable {A B : _root_.CommHopfAlgCat.{v} k} (L : Type w) [Field L] [Algebra k L]

/-- A finite-type map of commutative Hopf algebras that is surjective on prime spectra
induces a surjection on points valued in an algebraically closed field. -/
theorem map_surjective_of_comap_surjective [IsAlgClosed L] (f : A ⟶ B)
    (hfinite : f.hom.toAlgHom.FiniteType)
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

/-- A smooth faithfully flat map of commutative Hopf algebras induces a surjection on points valued
in a separably closed field. -/
theorem map_surjective_of_smooth [IsSepClosed L] (f : A ⟶ B)
    (hflat : f.hom.toAlgHom.toRingHom.FaithfullyFlat) (hf : f.hom.toAlgHom.toRingHom.Smooth) :
    Function.Surjective (map L f.hom) := by
  intro y
  obtain ⟨p, rfl⟩ := (equiv k A L).surjective y
  let := f.hom.toAlgHom.toAlgebra
  let := p.ofConv.toAlgebra
  have : Algebra.Smooth A B := hf
  have : Module.FaithfullyFlat A B := hflat
  have : IsScalarTower k A B := .of_algebraMap_eq fun r ↦ (f.hom.toAlgHom.commutes r).symm
  have : IsScalarTower k A L := .of_algebraMap_eq fun r ↦ (p.ofConv.commutes r).symm
  -- The fibre `L ⊗[A] B` over the point is a nonzero smooth `L`-algebra, so it has an `L`-point.
  have : Nontrivial (L ⊗[A] B) := Module.FaithfullyFlat.rTensor_nontrivial A B L
  obtain ⟨q, -⟩ :=
    Algebra.Smooth.exists_algHom_apply_ne_zero (k := L) (A := L ⊗[A] B) L one_ne_zero
  let q' : B →ₐ[A] L := (q.restrictScalars A).comp Algebra.TensorProduct.includeRight
  refine ⟨equiv k B L (toConv (q'.restrictScalars k)), ?_⟩
  rw [map_equiv, BialgHom.mapDomain_apply, ofConv_toConv]
  exact congrArg (equiv k A L) (WithConv.ofConv_injective (AlgHom.ext q'.commutes))

end TauCeti.GaloisPoints
