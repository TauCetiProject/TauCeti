/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Algebra.Hom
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

open MonoidAlgebra

namespace TauCeti.MonoidAlgebra

variable {R H X Y : Type*} [Monoid X] [Monoid Y]

private theorem comp_eq_id_of_mapDomainBialgHom_comp_eq
    [CommSemiring R] [Nontrivial R] [Semiring H] [Bialgebra R H]
    {π : H →ₐc[R] MonoidAlgebra R X} {ι : H →ₐc[R] MonoidAlgebra R Y}
    (hι : Function.Surjective ι) {u : Y →* X} {v : X →* Y}
    (hu : (mapDomainBialgHom R u).comp ι = π)
    (hv : (mapDomainBialgHom R v).comp π = ι) : v.comp u = MonoidHom.id Y := by
  apply mapDomainBialgHom_injective R
  rw [mapDomainBialgHom_comp, mapDomainBialgHom_id]
  refine BialgHom.ext (hι.forall.mpr fun x ↦ ?_)
  rw [BialgHom.comp_apply, ← BialgHom.comp_apply _ ι, hu,
    ← BialgHom.comp_apply _ π, hv, BialgHom.id_apply]

variable [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Semiring H] [Bialgebra R H]

/-- A bialgebra map constant on the fibres of a surjection to a monoid algebra
descends by a unique homomorphism of the exponent monoids. -/
theorem existsUnique_monoidHom_of_surjective
    (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
    (hι : Function.Surjective ι) (h : ∀ a b, ι a = ι b → π a = π b) :
    ∃! u : Y →* X, (mapDomainBialgHom R u).comp ι = π := by
  let q := ι.toAlgHom.descend hι π.toAlgHom h
  have hq : q.comp ι.toAlgHom = π.toAlgHom := AlgHom.descend_comp _ _ _ _
  let f := BialgHom.ofAlgHom q
    (by
      apply (AlgHom.cancel_right (f := ι.toAlgHom) hι).mp
      rw [AlgHom.comp_assoc, hq]
      exact π.counitAlgHom_comp.trans ι.counitAlgHom_comp.symm)
    (by
      apply (AlgHom.cancel_right (f := ι.toAlgHom) hι).mp
      rw [AlgHom.comp_assoc, ← ι.map_comp_comulAlgHom, ← AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, hq, π.map_comp_comulAlgHom,
        AlgHom.comp_assoc, hq])
  obtain ⟨u, hu⟩ := mapDomainBialgHom_surjective R f
  have e : (mapDomainBialgHom R u).comp ι = π := by
    rw [hu]
    exact BialgHom.ext fun x ↦ DFunLike.congr_fun hq x
  refine ⟨u, e, fun v hv ↦ ?_⟩
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  apply mapDomainBialgHom_injective R
  exact BialgHom.ext (hι.forall.mpr fun x ↦ BialgHom.congr_fun (hv.trans e.symm) x)

/-- Two surjections onto monoid algebras with the same fibres identify the exponent
monoids by a unique isomorphism compatible with the surjections. -/
theorem existsUnique_mulEquiv_of_surjective
    (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
    (hπ : Function.Surjective π) (hι : Function.Surjective ι)
    (h : ∀ a b, ι a = ι b ↔ π a = π b) :
    ∃! u : Y ≃* X, (mapDomainBialgHom R u.toMonoidHom).comp ι = π := by
  obtain ⟨u, hu, uniq⟩ := existsUnique_monoidHom_of_surjective π ι hι fun a b ↦ (h a b).mp
  obtain ⟨v, hv, -⟩ := existsUnique_monoidHom_of_surjective ι π hπ fun a b ↦ (h a b).mpr
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hl := comp_eq_id_of_mapDomainBialgHom_comp_eq hι hu hv
  have hr := comp_eq_id_of_mapDomainBialgHom_comp_eq hπ hv hu
  refine ⟨u.toMulEquiv v hl hr, hu, fun e he ↦ ?_⟩
  exact MulEquiv.ext fun y ↦ DFunLike.congr_fun (uniq e.toMonoidHom he) y

end TauCeti.MonoidAlgebra
