/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Bialgebra.Hom.Descend
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Descending to a homomorphism of exponents

Let `ι : H → R[Y]` be a surjective bialgebra map over a ring with connected spectrum.
Every bialgebra map `π : H → R[X]` constant on the fibres of `ι` factors through it by
a unique monoid homomorphism `Y → X`. If both maps are surjective with the same fibres,
the homomorphism is an isomorphism. In particular, two presentations of a diagonalizable
subgroup determine a unique change of characters compatible with both embeddings.
-/

public section

open MonoidAlgebra TauCeti.MonoidAlgebra

namespace BialgHom

variable {R H X Y : Type*} [Monoid X] [Monoid Y]

variable [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Semiring H] [Bialgebra R H]

/-- Over a commutative ring with connected spectrum, a bialgebra map into a monoid algebra
that is constant on the fibres of a surjection to another monoid algebra descends by a
unique homomorphism of the exponent monoids. -/
theorem existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective
    (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
    (hι : Function.Surjective ι) (h : ∀ a b, ι a = ι b → π a = π b) :
    ∃! u : Y →* X, (mapDomainBialgHom R u).comp ι = π := by
  obtain ⟨u, hu⟩ := mapDomainBialgHom_surjective R (ι.descend hι π h)
  refine ⟨u, by simp only [hu, descend_comp], fun v hv ↦ ?_⟩
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  exact mapDomainBialgHom_injective R ((ι.descend_unique hι π h _ hv).trans hu.symm)

/-- Over a commutative ring with connected spectrum, two surjections onto monoid
algebras with the same fibres identify their exponents by a unique isomorphism compatible
with the surjections. -/
theorem existsUnique_mulEquiv_mapDomainBialgHom_comp_eq_of_surjective
    (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
    (hπ : Function.Surjective π) (hι : Function.Surjective ι)
    (h : ∀ a b, ι a = ι b ↔ π a = π b) :
    ∃! u : Y ≃* X, (mapDomainBialgHom R u.toMonoidHom).comp ι = π := by
  obtain ⟨u, hu, uniq⟩ :=
    existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective π ι hι fun a b ↦ (h a b).mp
  obtain ⟨v, hv, -⟩ :=
    existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective ι π hπ fun a b ↦ (h a b).mpr
  have hl : v.comp u = MonoidHom.id Y :=
    (existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective ι ι hι
      fun _ _ ↦ _root_.id).unique
      (by rw [mapDomainBialgHom_comp, comp_assoc, hu, hv])
      (by rw [mapDomainBialgHom_id, id_comp])
  have hr : u.comp v = MonoidHom.id X :=
    (existsUnique_monoidHom_mapDomainBialgHom_comp_eq_of_surjective π π hπ
      fun _ _ ↦ _root_.id).unique
      (by rw [mapDomainBialgHom_comp, comp_assoc, hv, hu])
      (by rw [mapDomainBialgHom_id, id_comp])
  refine ⟨u.toMulEquiv v hl hr, hu, fun e he ↦ ?_⟩
  exact MulEquiv.ext fun y ↦ DFunLike.congr_fun (uniq e.toMonoidHom he) y

end BialgHom
