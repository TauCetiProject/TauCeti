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

* `RingEquiv.algebraMap_comp_mapRingEquiv`: a commuting square of field isomorphisms restricts to
  a commuting square of rings of integers.

* `RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff`: unramifiedness at every
  height-one prime of the ring of integers is invariant under a commuting square of field
  isomorphisms.

* `RingEquiv.under_comap_mapRingEquiv_symm`: for a commuting square of field isomorphisms
  `(eK, eL)`, the image of an ideal of `𝓞 L` lies over the image of its contraction.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace RingEquiv

variable {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']

/-- A commuting square of field isomorphisms `(eK, eL)` from `L/K` to `L'/K'` restricts to a
commuting square of rings of integers. -/
theorem algebraMap_comp_mapRingEquiv (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) :
    (algebraMap (𝓞 K') (𝓞 L')).comp (NumberField.RingOfIntegers.mapRingEquiv eK : 𝓞 K →+* 𝓞 K') =
      (NumberField.RingOfIntegers.mapRingEquiv eL : 𝓞 L →+* 𝓞 L').comp
        (algebraMap (𝓞 K) (𝓞 L)) := by
  refine RingHom.ext fun x ↦ NumberField.RingOfIntegers.coe_injective ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe,
    ← IsScalarTower.algebraMap_apply (𝓞 K') (𝓞 L') L',
    IsScalarTower.algebraMap_apply (𝓞 K') K' L',
    NumberField.RingOfIntegers.mapRingEquiv_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact (he _).symm

/-- **Unramifiedness at every height-one prime of the ring of integers transports across compatible
field isomorphisms.** -/
theorem forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he : (algebraMap K' L').comp (eK : K →+* K') = (eL : L →+* L').comp (algebraMap K L)) :
    (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ↔
      ∀ w : HeightOneSpectrum (𝓞 L'), Algebra.IsUnramifiedAt (𝓞 K') w.asIdeal :=
  forall_heightOneSpectrum_isUnramifiedAt_iff
    (NumberField.RingOfIntegers.mapRingEquiv eK) (NumberField.RingOfIntegers.mapRingEquiv eL)
    (algebraMap_comp_mapRingEquiv eK eL fun c ↦ (RingHom.congr_fun he c).symm)

/-- **The image of a prime lies over the image of the prime below it.** For a commuting square of
field isomorphisms `(eK, eL)` from `L/K` to `L'/K'`, the ideal of `𝓞 L'` corresponding to an ideal
`Q` of `𝓞 L` contracts to the ideal of `𝓞 K'` corresponding to the contraction of `Q`. -/
theorem under_comap_mapRingEquiv_symm (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) (Q : Ideal (𝓞 L)) :
    (Q.comap (NumberField.RingOfIntegers.mapRingEquiv eL).symm).under (𝓞 K') =
      (Q.under (𝓞 K)).map (NumberField.RingOfIntegers.mapRingEquiv eK) := by
  -- Read the commuting square of rings of integers backwards along the two isomorphisms.
  have hcomp : ((NumberField.RingOfIntegers.mapRingEquiv eL).symm : 𝓞 L' →+* 𝓞 L).comp
      (algebraMap (𝓞 K') (𝓞 L')) = (algebraMap (𝓞 K) (𝓞 L)).comp
        ((NumberField.RingOfIntegers.mapRingEquiv eK).symm : 𝓞 K' →+* 𝓞 K) := by
    refine RingHom.ext fun c ↦ ?_
    have h := RingHom.congr_fun (algebraMap_comp_mapRingEquiv eK eL he)
      ((NumberField.RingOfIntegers.mapRingEquiv eK).symm c)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe,
      apply_symm_apply] at h
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, symm_apply_eq, h]
  -- Contract along the square, then turn `comap` along the inverse into `map`.
  simp only [Ideal.under, ← Ideal.comap_coe (NumberField.RingOfIntegers.mapRingEquiv eL).symm,
    Ideal.comap_comap, hcomp]
  rw [← Ideal.comap_comap, Ideal.comap_coe, Ideal.comap_symm]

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
