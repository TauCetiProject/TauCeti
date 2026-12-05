/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Transport between isomorphic number-field extensions

This file records how properties of primes of rings of integers transport along isomorphisms of
field extensions. Over a fixed base, use `AlgEquiv.isUnramifiedIn_iff` applied to
`NumberField.RingOfIntegers.mapAlgEquiv`.

## Main results

* `AlgEquiv.exists_inertiaDeg_eq_congr`: the existence of a prime above a fixed prime with
  prescribed residue degree is invariant under an isomorphism over the base field.

* `RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff`: unramifiedness at every
  height-one prime of the ring of integers is invariant under a commuting square of field
  isomorphisms.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace RingEquiv

variable {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']

/-- **Unramifiedness at every height-one prime of the ring of integers transports across compatible
field isomorphisms.** -/
theorem forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he : (algebraMap K' L').comp (eK : K →+* K') = (eL : L →+* L').comp (algebraMap K L)) :
    (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ↔
      ∀ w : HeightOneSpectrum (𝓞 L'), Algebra.IsUnramifiedAt (𝓞 K') w.asIdeal := by
  refine forall_heightOneSpectrum_isUnramifiedAt_iff
    (NumberField.RingOfIntegers.mapRingEquiv eK)
    (NumberField.RingOfIntegers.mapRingEquiv eL) (RingHom.ext fun x ↦ ?_)
  apply NumberField.RingOfIntegers.coe_injective
  simp only [RingHom.comp_apply, RingHom.coe_coe,
    ← IsScalarTower.algebraMap_apply (𝓞 K') (𝓞 L') L',
    IsScalarTower.algebraMap_apply (𝓞 K') K' L',
    NumberField.RingOfIntegers.mapRingEquiv_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact RingHom.congr_fun he _

end RingEquiv

namespace AlgEquiv

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']

/-- A field isomorphism over `K` preserves the existence of a prime of prescribed residue degree
above a given prime of the ring of integers of `K`. -/
theorem exists_inertiaDeg_eq_congr (e : L ≃ₐ[K] L') (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ) :
    (∃ w : HeightOneSpectrum (𝓞 L'), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = n) ↔
      ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = n := by
  let f := NumberField.RingOfIntegers.mapAlgEquiv e
  refine (HeightOneSpectrum.equivOfRingEquiv f.toRingEquiv).symm.exists_congr_left.trans ?_
  refine exists_congr fun w ↦ ?_
  rw [HeightOneSpectrum.under_eq_iff_liesOver, HeightOneSpectrum.under_eq_iff_liesOver,
    Equiv.symm_symm, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  have hmap : w.asIdeal.map f.toRingEquiv = w.asIdeal.map f := by
    rw [← Ideal.map_coe f.toRingEquiv, f.toRingEquiv_toRingHom, Ideal.map_coe]
  rw [hmap, Ideal.inertiaDeg_map_algEquiv]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Ideal.LiesOver.of_eq_comap v.asIdeal f (Ideal.comap_map_of_bijective _ f.bijective).symm
  · infer_instance

end AlgEquiv
