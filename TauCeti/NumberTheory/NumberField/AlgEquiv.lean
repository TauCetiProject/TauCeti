/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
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

* `RingEquiv.under_comap_mapRingEquiv_symm`: for a commuting square of field isomorphisms
  `(eK, eL)`, the image of an ideal of `𝓞 L` lies over the image of its contraction.

* `RingEquiv.mapRingEquiv_symm_algAutCongr_smul` and `RingEquiv.isArithFrobAt_algAutCongr`: for a
  commuting square of field isomorphisms `(eK, eL)`, restriction to rings of integers intertwines
  the conjugation `RingEquiv.algAutCongr eK eL` of automorphisms, and this conjugation carries an
  arithmetic Frobenius at a prime `Q` to one at the image of `Q`. These are the semilinear forms of
  `AlgEquiv.mapAlgEquiv_symm_autCongr_smul` and `AlgEquiv.isArithFrobAt_autCongr`, which need the
  base isomorphism to be the identity.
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

/-- **Restriction to rings of integers intertwines semilinear conjugation of automorphisms.** For a
commuting square of field isomorphisms `(eK, eL)`, acting on `𝓞 L'` by the conjugate
`RingEquiv.algAutCongr eK eL he σ` and pulling back along `eL` is acting on `𝓞 L` by `σ`. -/
theorem mapRingEquiv_symm_algAutCongr_smul (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) (σ : L ≃ₐ[K] L)
    (x : 𝓞 L') :
    (NumberField.RingOfIntegers.mapRingEquiv eL).symm (algAutCongr eK eL he σ • x) =
      σ • (NumberField.RingOfIntegers.mapRingEquiv eL).symm x := by
  apply NumberField.RingOfIntegers.ext
  simp only [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply,
    algAutCongr_apply, symm_apply_apply]

/-- **The image of a prime lies over the image of the prime below it.** For a commuting square of
field isomorphisms `(eK, eL)` from `L/K` to `L'/K'`, the ideal of `𝓞 L'` corresponding to an ideal
`Q` of `𝓞 L` contracts to the ideal of `𝓞 K'` corresponding to the contraction of `Q`. -/
theorem under_comap_mapRingEquiv_symm (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) (Q : Ideal (𝓞 L)) :
    (Q.comap (NumberField.RingOfIntegers.mapRingEquiv eL).symm).under (𝓞 K') =
      (Q.under (𝓞 K)).map (NumberField.RingOfIntegers.mapRingEquiv eK) := by
  -- The square of rings of integers commutes, read backwards along the two isomorphisms.
  have hcomp : ((NumberField.RingOfIntegers.mapRingEquiv eL).symm : 𝓞 L' →+* 𝓞 L).comp
      (algebraMap (𝓞 K') (𝓞 L')) = (algebraMap (𝓞 K) (𝓞 L)).comp
        ((NumberField.RingOfIntegers.mapRingEquiv eK).symm : 𝓞 K' →+* 𝓞 K) := by
    refine RingHom.ext fun c ↦ NumberField.RingOfIntegers.ext ?_
    -- In the ambient fields both sides are images of `c`, since the structure map of rings of
    -- integers is the restriction of `algebraMap` (`NumberField.inst_ringOfIntegersAlgebra`).
    exact eL.symm_apply_eq.2 ((he _).trans (congrArg _ (eK.apply_symm_apply (c : K')))).symm
  rw [← Ideal.comap_coe, Ideal.under, Ideal.under, Ideal.comap_comap, hcomp, ← Ideal.comap_comap,
    Ideal.comap_coe, Ideal.comap_symm]

/-- **A Frobenius travels along compatible field isomorphisms.** Let `(eK, eL)` be a commuting
square of field isomorphisms from `L/K` to `L'/K'`. If `σ` is an arithmetic Frobenius over `K` at a
prime `Q` of `𝓞 L`, then its conjugate `eL ∘ σ ∘ eL⁻¹` is an arithmetic Frobenius over `K'` at the
image of `Q` in `𝓞 L'`. The residue rings of the two contractions are identified by `eK`, so the
two Frobenius exponents agree. -/
theorem isArithFrobAt_algAutCongr (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) {Q : Ideal (𝓞 L)}
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    IsArithFrobAt (𝓞 K') (algAutCongr eK eL he σ)
      (Q.comap (NumberField.RingOfIntegers.mapRingEquiv eL).symm) := by
  have hcard : Nat.card (𝓞 K' ⧸
      (Q.comap (NumberField.RingOfIntegers.mapRingEquiv eL).symm).under (𝓞 K')) =
        Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    rw [under_comap_mapRingEquiv_symm eK eL he]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ _ rfl).toEquiv.symm
  intro x
  rw [MulSemiringAction.toAlgHom_apply, hcard, Ideal.mem_comap, map_sub, map_pow,
    mapRingEquiv_symm_algAutCongr_smul, ← MulSemiringAction.toAlgHom_apply (𝓞 K)]
  exact hσ _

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
