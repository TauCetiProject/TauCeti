/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Galois
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Stable.Ideal

/-!
# Invariant rings of reductive closed subgroups

The functions on an affine group invariant under a closed subgroup are the coinvariants of its
regular comodule algebra corestricted to the subgroup, by
`TauCeti.HopfIdeal.coinvariants_corestrict_regular`. This file applies Hilbert--Nagata finite
generation and ideal contraction to linearly reductive closed subgroups. For geometrically reductive
closed subgroups it proves surjectivity on prime spectra, without finite-type or reducedness
assumptions.

The central inputs are `ComoduleAlgebra.finiteType_coinvariants` and
`ComoduleAlgebra.comap_map_coinvariants`, which use exactness of invariants, and
`Bialgebra.IsGeometricallyReductive.comap_surjective_coinvariants`.

## References

* S. Mukai, *An Introduction to Invariants and Moduli* (2003), §4.3.
* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
  (I : HopfIdeal k H)

/-- Invariants of a linearly reductive closed subgroup are finitely generated when the
ambient affine group is of finite type. -/
theorem finiteType_coinvariants_of_isLinearlyReductive [Algebra.FiniteType k H]
    (hI : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    Algebra.FiniteType k I.coinvariants := by
  let := ComoduleAlgebra.Corestrict (R := k) (A := H)
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  have heq := I.coinvariants_corestrict_regular
  rw [← heq]
  exact ComoduleAlgebra.finiteType_coinvariants hI

/-- The coordinate algebra of an affine group of finite type is finitely presented over the
invariants of a linearly reductive closed subgroup, since those invariants are finitely
generated and hence Noetherian. -/
theorem finitePresentation_coinvariants_of_isLinearlyReductive [Algebra.FiniteType k H]
    (hI : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    I.coinvariants.val.toRingHom.FinitePresentation := by
  have : Algebra.FiniteType k I.coinvariants := I.finiteType_coinvariants_of_isLinearlyReductive hI
  have : IsNoetherianRing I.coinvariants := Algebra.FiniteType.isNoetherianRing k I.coinvariants
  have : Algebra.FiniteType I.coinvariants H :=
    Algebra.FiniteType.of_restrictScalars_finiteType k I.coinvariants H
  have : Algebra.FinitePresentation I.coinvariants H :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- Every ideal of the functions invariant under a linearly reductive closed subgroup is
recovered by extending it to the ambient coordinate algebra and contracting it again. -/
theorem comap_map_coinvariants_of_isLinearlyReductive
    (hI : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) (J : Ideal I.coinvariants) :
    (J.map I.coinvariants.val.toRingHom).comap I.coinvariants.val.toRingHom = J := by
  let := ComoduleAlgebra.Corestrict (R := k) (A := H)
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  have heq := I.coinvariants_corestrict_regular
  have h := ComoduleAlgebra.comap_map_coinvariants (A := H) hI
  rw [heq] at h
  exact h J

/-- Every point of the invariant spectrum lifts to the ambient spectrum for a geometrically
reductive subgroup. This does not require reducedness or finite type. -/
theorem surjective_comap_coinvariants_of_isGeometricallyReductive
    (hI : Bialgebra.IsGeometricallyReductive k (H ⧸ I.toIdeal)) :
    Function.Surjective (PrimeSpectrum.comap I.coinvariants.val.toRingHom) := by
  let := ComoduleAlgebra.Corestrict (R := k) (A := H)
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  have h := hI.comap_surjective_coinvariants (A := H)
  rw [I.coinvariants_corestrict_regular] at h
  rwa [AlgHom.toRingHom_eq_coe, ← RingHom.id_comp (I.coinvariants.val : I.coinvariants →+* H),
    ← Algebra.algebraMap_self, ← Subalgebra.algebraMap_eq]

end TauCeti.HopfIdeal
