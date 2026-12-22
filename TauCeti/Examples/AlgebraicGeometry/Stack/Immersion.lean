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

Let `R` be a Jacobson domain which is not a field, such as `k[t]` for a field `k`, and let `K` be
its fraction field. The morphism `Spec K ⟶ Spec R` is a monomorphism, as is `Spec S ⟶ Spec R` for
every localization `S` of a commutative ring `R`. If it is an immersion, its range, the generic
point `η`, is locally closed in `Spec R`. As `R` is Jacobson, `{η}` is then closed, and `R` is a
field. So for `R = k[t]`, the morphism of stacks induced by the generic point of the affine line is
a monomorphism and not an immersion.
-/

public section

open CategoryTheory
open scoped Polynomial

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- The inclusion `Spec K ⟶ Spec R` of the generic point of a Jacobson domain `R` which is not a
field, with fraction field `K`, is not an immersion. -/
theorem not_isImmersion_SpecMap_algebraMap (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsJacobsonRing R] (hR : ¬ IsField R) :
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
  exact Ring.ne_bot_of_isMaximal_of_not_isField
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal η).1
      (isClosed_singleton_of_isLocallyClosed_singleton hloc)) hR rfl

/-- The morphism `Spec S ⟶ Spec R` of a localization `S` of a commutative ring `R` induces a
monomorphism of stacks. -/
theorem isMonomorphism_SpecMap_algebraMap {R : Type u} [CommRing R] (M : Submonoid R) (S : Type u)
    [CommRing S] [Algebra R S] [IsLocalization M S] :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))) := by
  have : Epi (CommRingCat.ofHom (algebraMap R S)) := IsLocalization.epi M S
  rw [isMonomorphism_ofSheafMap_yoneda_map_iff]
  -- By definition `Spec.map f` is the value at `f.op` of the functor `Scheme.Spec`, which preserves
  -- monomorphisms.
  exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R S)).op))

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, induces a monomorphism of stacks. -/
theorem isMonomorphism_genericPoint_affineLine (k K : Type u) [Field k] [Field K] [Algebra k[X] K]
    [IsFractionRing k[X] K] :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) :=
  isMonomorphism_SpecMap_algebraMap (nonZeroDivisors k[X]) K

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, does not induce an immersion of stacks. -/
theorem not_isImmersion_genericPoint_affineLine (k K : Type u) [Field k] [Field K]
    [Algebra k[X] K] [IsFractionRing k[X] K] :
    ¬ Hom.IsImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) :=
  fun h ↦ not_isImmersion_SpecMap_algebraMap k[X] K (Polynomial.not_isField k)
    ((isImmersion_ofSheafMap_yoneda_map_iff _).1 h)

end TauCeti.AlgebraicGeometry.StackInGroupoids
