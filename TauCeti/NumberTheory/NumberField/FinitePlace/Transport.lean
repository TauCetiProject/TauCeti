/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# Transporting finite-place valuations along isomorphisms of number fields

A ring isomorphism `e : K ≃+* L` of number fields restricts to the isomorphism
`NumberField.RingOfIntegers.mapRingEquiv e : 𝓞 K ≃+* 𝓞 L` of rings of integers, which carries a
finite place `v` of `K` to the finite place
`HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v` of `L`. This file records
that `e` itself carries the `v`-adic valuation to the valuation of any finite place `w` of `L`
whose ideal is the image of that of `v`, and in particular to the valuation of the corresponding
place, which is the only finite place of `L` doing so. This is the hypothesis
`adicCompletionCongr` needs to extend `e` to the adic completions, and the finite-place
counterpart of `NumberField.InfinitePlace.eq_equivOfRingEquiv_iff`.

## Main results

* `RingEquiv.valuation_apply_of_asIdeal_eq`: if `w.asIdeal` is the image of `v.asIdeal`, then
  `w.valuation L (e x) = v.valuation K x`.
* `RingEquiv.valuation_equivOfRingEquiv`: the same for the finite place of `L` corresponding to
  `v`.
* `RingEquiv.eq_equivOfRingEquiv_iff`: a finite place `w` of `L` is the place corresponding to `v`
  exactly when `w.valuation L (e x) = v.valuation K x` for every `x ∈ K`.
* `RingEquiv.valuation_equivOfRingEquiv_symm`: the same for a finite place `w` of `L` and the
  corresponding finite place of `K`.
* `IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_mapRingEquiv_toRingEquiv`: transporting
  a finite place of `L` along `RingOfIntegers.mapRingEquiv σ.toRingEquiv` agrees with `σ • w`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_algEquiv_apply`: `|σ x|_w = |x|_{σ⁻¹ • w}` for an
  automorphism `σ` of `L`, and `IsDedekindDomain.HeightOneSpectrum.adicCompletionGaloisEquiv` the
  resulting isomorphism `L_{σ⁻¹ • w} ≃ L_w` of completions.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace RingEquiv

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- A ring isomorphism `e : K ≃+* L` of number fields carries the `v`-adic valuation to the
`w`-adic valuation whenever the ideal of `w` is the image of the ideal of `v`. -/
theorem valuation_apply_of_asIdeal_eq (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (x : K) :
    w.valuation L (e x) = v.valuation K x := by
  simpa using valuation_ringEquivOfRingEquiv (K := K) (K' := L) (RingOfIntegers.mapRingEquiv e)
    hvw x

-- Not `@[simp]`: the simp lemma `HeightOneSpectrum.equivOfRingEquiv_apply` rewrites the place on
-- the left-hand side, so the simpNF linter rejects it.
/-- A ring isomorphism `e : K ≃+* L` of number fields carries the `v`-adic valuation to the
valuation of the corresponding finite place of `L`. -/
theorem valuation_equivOfRingEquiv (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation L (e x) =
      v.valuation K x :=
  e.valuation_apply_of_asIdeal_eq (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) x

/-- **The image of a finite place is characterised by its valuation**: a finite place `w` of `L`
satisfies `w.valuation L (e x) = v.valuation K x` for all `x ∈ K` exactly when it is the image of
`v` under the isomorphism `𝓞 K ≃+* 𝓞 L` induced by `e`. -/
theorem eq_equivOfRingEquiv_iff (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} :
    w = HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v ↔
      ∀ x, w.valuation L (e x) = v.valuation K x := by
  simpa only [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv] using
    HeightOneSpectrum.eq_equivOfRingEquiv_iff (K := K) (K' := L) (RingOfIntegers.mapRingEquiv e)

/-- A ring isomorphism `e : K ≃+* L` of number fields carries the valuation of the finite place of
`K` corresponding to `w` to the `w`-adic valuation. -/
theorem valuation_equivOfRingEquiv_symm (e : K ≃+* L) (w : HeightOneSpectrum (𝓞 L)) (x : K) :
    w.valuation L (e x) =
      ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w).valuation K x :=
  e.eq_equivOfRingEquiv_iff.mp (Equiv.apply_symm_apply _ w).symm x

end RingEquiv

namespace IsDedekindDomain.HeightOneSpectrum

open scoped Pointwise

variable {R L : Type*} [CommSemiring R] [Field L] [Algebra R L]

/-- Transporting a finite place `w` of `L` along `RingOfIntegers.mapRingEquiv σ.toRingEquiv`
agrees with the pointwise automorphism action `σ • w`. -/
theorem equivOfRingEquiv_mapRingEquiv_toRingEquiv (σ : L ≃ₐ[R] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) w = σ • w := by
  have he : RingOfIntegers.mapRingEquiv σ.toRingEquiv =
      MulSemiringAction.toRingEquiv (L ≃ₐ[R] L) (𝓞 L) σ := by
    ext x
    exact (NumberField.algebraMap_smul_eq_apply σ x).symm
  rw [he, equivOfRingEquiv_toRingEquiv]

/-- An automorphism `σ` of a number field `L` carries the `σ⁻¹ • w`-adic valuation to the `w`-adic
valuation: `|σ x|_w = |x|_{σ⁻¹ • w}`. -/
theorem valuation_algEquiv_apply [NumberField L] (σ : L ≃ₐ[R] L) (w : HeightOneSpectrum (𝓞 L))
    (x : L) : w.valuation L (σ x) = (σ⁻¹ • w).valuation L x := by
  have h := σ.toRingEquiv.valuation_equivOfRingEquiv (σ⁻¹ • w) x
  rwa [equivOfRingEquiv_mapRingEquiv_toRingEquiv, smul_inv_smul] at h

variable (R) in
/-- The isomorphism `L_{σ⁻¹ • w} ≃ L_w` of completions extending an automorphism `σ` of a number
field `L`. -/
noncomputable abbrev adicCompletionGaloisEquiv [NumberField L] (σ : L ≃ₐ[R] L)
    (w : HeightOneSpectrum (𝓞 L)) : (σ⁻¹ • w).adicCompletion L ≃+* w.adicCompletion L :=
  adicCompletionCongr (σ⁻¹ • w) w σ.toRingEquiv (valuation_algEquiv_apply σ w)

end IsDedekindDomain.HeightOneSpectrum
