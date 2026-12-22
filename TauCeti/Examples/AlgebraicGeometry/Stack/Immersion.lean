/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Immersion
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# The generic point of the affine line is a monomorphism and not an immersion

Let `R` be a Noetherian Jacobson domain with fraction field `K`, such as `k[t]` for a field `k`.
The morphism `Spec K ⟶ Spec R` is a monomorphism. If it is an immersion, its range, the generic
point `η`, is locally closed in `Spec R`. As `η` is dense, `{η}` is then open, and so closed since
`R` is Jacobson, and `R` is a field. So for `R = k[t]`, the morphism of stacks induced by the
generic point of the affine line is a monomorphism and not an immersion.
-/

public section

open CategoryTheory
open scoped Polynomial

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- The inclusion `Spec K ⟶ Spec R` of the generic point of a Noetherian Jacobson domain `R` which
is not a field, with fraction field `K`, is not an immersion. -/
theorem not_isImmersion_specMap_algebraMap (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsNoetherianRing R] [IsJacobsonRing R]
    (hR : ¬ IsField R) :
    ¬ IsImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  intro h
  let η : PrimeSpectrum R := ⊥
  -- The range of the morphism is the generic point.
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) = ({η} : Set _) := by
    have hη (p : PrimeSpectrum K) : PrimeSpectrum.comap (algebraMap R K) p = η := by
      refine PrimeSpectrum.ext ?_
      rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal]
      exact (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)
    ext q
    exact ⟨fun ⟨p, hp⟩ ↦ hp.symm.trans (hη p), fun hq ↦
      ⟨(⊥ : PrimeSpectrum K), (hη ⊥).trans hq.symm⟩⟩
  have hloc : IsLocallyClosed ({η} : Set (PrimeSpectrum R)) :=
    hrange ▸ Scheme.Hom.isLocallyClosed_range (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have hdense : closure ({η} : Set (PrimeSpectrum R)) = Set.univ := by
    rw [PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  have hopen : IsOpen ({η} : Set (PrimeSpectrum R)) := by
    have := hloc.isOpen_coborder
    rwa [coborder_eq_union_closure_compl, hdense, Set.compl_univ, Set.union_empty] at this
  have hclopen : IsClopen ({η} : Set (PrimeSpectrum R)) :=
    ((PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing η).out 1 2).1 hopen
  exact Ring.ne_bot_of_isMaximal_of_not_isField
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal η).1 hclopen.isClosed) hR rfl

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, induces a monomorphism of stacks. -/
theorem isMonomorphism_genericPoint_affineLine (k K : Type u) [Field k] [Field K] [Algebra k[X] K]
    [IsFractionRing k[X] K] :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) := by
  have : Epi (CommRingCat.ofHom (algebraMap k[X] K)) := IsLocalization.epi (nonZeroDivisors k[X]) K
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))) :=
    inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap k[X] K)).op))
  exact (isMonomorphism_ofSheafMap_yoneda_map_iff _).2 this

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, does not induce an immersion of stacks. -/
theorem not_isImmersion_genericPoint_affineLine (k K : Type u) [Field k] [Field K]
    [Algebra k[X] K] [IsFractionRing k[X] K] :
    ¬ Hom.IsImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) :=
  fun h ↦ not_isImmersion_specMap_algebraMap k[X] K (Polynomial.not_isField k)
    ((isImmersion_ofSheafMap_yoneda_map_iff _).1 h)

end TauCeti.AlgebraicGeometry.StackInGroupoids
