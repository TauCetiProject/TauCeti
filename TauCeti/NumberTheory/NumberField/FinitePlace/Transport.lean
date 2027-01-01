/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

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
* `IsDedekindDomain.HeightOneSpectrum.eq_smul_iff_forall_valuation_eq`: a finite place `w'` of `L`
  is `σ • w` exactly when `w'.valuation L (σ x) = w.valuation L x` for every `x ∈ L`.
* `IsDedekindDomain.HeightOneSpectrum.under_equivOfRingEquiv_mapRingEquiv`: transporting a finite
  place of `L` along an automorphism of `L` over `K` preserves the place of `K` below it.
* `RingEquiv.liesOver_map_integralClosureRingEquiv`: if a ring isomorphism `c : Ω ≃+* Ω'` between
  algebras over fields `E` and `E'` restricts to `τ : E ≃+* E'` and a prime `Q` of
  `integralClosure (𝓞 E) Ω` lies over `v`, then `c(Q)` lies over the place corresponding to `v`
  under `τ`.
* `IsDedekindDomain.HeightOneSpectrum.norm_adicCompletionCongr`: the isomorphism `K_v ≃+* L_w`
  of completions extending `e` preserves the norm.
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

/-- A finite place `w'` of `L` is the image `σ • w` of `w` under an automorphism `σ` exactly when
`σ` carries the `w`-adic valuation to the `w'`-adic valuation. -/
theorem eq_smul_iff_forall_valuation_eq [NumberField L] (σ : L ≃ₐ[R] L)
    {w w' : HeightOneSpectrum (𝓞 L)} :
    w' = σ • w ↔ ∀ x, w'.valuation L (σ x) = w.valuation L x := by
  rw [← equivOfRingEquiv_mapRingEquiv_toRingEquiv]
  exact σ.toRingEquiv.eq_equivOfRingEquiv_iff

/-- An automorphism of `L` over `K` carries a finite place of `L` to a place over the same finite
place of `K`. -/
theorem under_equivOfRingEquiv_mapRingEquiv {K : Type*} [Field K] [Algebra K L] (σ : L ≃ₐ[K] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) w).under (𝓞 K) =
      w.under (𝓞 K) := by
  rw [equivOfRingEquiv_mapRingEquiv_toRingEquiv, under_smul]

end IsDedekindDomain.HeightOneSpectrum

namespace RingEquiv

variable {E E' Ω Ω' : Type*} [Field E] [Field E'] [CommRing Ω] [CommRing Ω']
  [Algebra E Ω] [Algebra E' Ω'] {c : Ω ≃+* Ω'} {τ : E ≃+* E'}

/-- If `c` restricts to `τ` on `E` and `Q` lies over `v`, then `c(Q)` lies over `τ(v)`. -/
theorem liesOver_map_integralClosureRingEquiv
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E' Ω' (τ x))
    (Q : Ideal (integralClosure (𝓞 E) Ω))
    {v : HeightOneSpectrum (𝓞 E)} [Q.LiesOver v.asIdeal] :
    (Q.map (c.integralClosureRingEquiv (𝓞 E) (𝓞 E') :
        integralClosure (𝓞 E) Ω →+* integralClosure (𝓞 E') Ω')).LiesOver
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v).asIdeal := by
  refine (Ideal.liesOver_iff _ _).mpr ?_
  rw [under_map_integralClosureRingEquiv_ringOfIntegers hc Q, ← Ideal.over_def Q v.asIdeal,
    ← HeightOneSpectrum.asIdeal_equivOfRingEquiv]

end RingEquiv

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The isomorphism `K_v ≃+* L_w` of completions of number fields extending `e : K ≃+* L`
preserves the norm. -/
@[simp]
theorem norm_adicCompletionCongr (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} (hw : ∀ x, w.valuation L (e x) = v.valuation K x)
    (x : v.adicCompletion K) : ‖adicCompletionCongr v w e hw x‖ = ‖x‖ := by
  obtain rfl := e.eq_equivOfRingEquiv_iff.mpr hw
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, norm_zero, norm_zero]
  rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow _ hx,
    FinitePlace.norm_adicCompletion_eq_absNorm_zpow _ ((map_ne_zero _).mpr hx),
    valued_adicCompletionCongr, asIdeal_equivOfRingEquiv, Ideal.absNorm_map_of_ringEquiv]

end IsDedekindDomain.HeightOneSpectrum
