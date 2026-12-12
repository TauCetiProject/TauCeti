/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
import TauCeti.RingTheory.Ideal.ConjugateFactor

/-!
# The fractional ideal of the finite Weil idele

The diagonal lattice cut out by a finite idele is its fractional ideal. For the finite Weil
idele, this is the inverse of the factor of `(c)` supported at primes containing the selector `β`.
With a relative-different generator `c` and the theta model's trace-one selector `β`, this
identifies the diagonal lattice of rational vectors, not merely its product with its conjugate.

The selector and the diagonal lattice follow `New.Parameters.α` in
`grh/src/New/Derivatives/Field/WeilData.lean` and `New.idealLattice` in
`grh/src/Lib/Weil/Construction/ThetaDictionary.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

Adapted from Tau Ceti PR #48636 by sqrt-of-2.
-/

public section

open IsDedekindDomain FiniteAdeleRing Ideal
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

/-- If `(c) = I J` and `β` belongs to every prime of `I` and no prime of `J`, the
fractional ideal of the finite Weil idele is `I⁻¹`. -/
theorem toFractionalIdeal_finiteWeilIdele {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {β c : R} (hc : c ≠ 0) {I J : Ideal R}
    (hprod : I * J = span {c})
    (hI : ∀ v : HeightOneSpectrum R, I ≤ v.asIdeal → β ∈ v.asIdeal)
    (hJ : ∀ v : HeightOneSpectrum R, J ≤ v.asIdeal → β ∉ v.asIdeal) :
    (toFractionalIdeal (finiteWeilIdele K β hc) : FractionalIdeal R⁰ K) =
      (I : FractionalIdeal R⁰ K)⁻¹ := by
  classical
  have hspan : span {c} ≠ ⊥ := span_singleton_eq_bot.not.mpr hc
  have hI0 : I ≠ ⊥ := ne_bot_of_le_ne_bot hspan (hprod ▸ Ideal.mul_le_left)
  have hJ0 : J ≠ ⊥ := ne_bot_of_le_ne_bot hspan (hprod ▸ Ideal.mul_le_right)
  let u := FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  suffices heq : toFractionalIdeal ((finiteWeilIdele K β hc)⁻¹) = u by
    rw [map_inv, inv_eq_iff_eq_inv] at heq
    rw [heq, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0]
  apply FractionalIdeal.units_ext_count
  intro v
  simp only [u, FractionalIdeal.coe_mk0]
  by_cases hv : β ∈ v.asIdeal
  · let cK := Units.mk0 (algebraMap R K c) (by
      simpa only [map_zero] using (IsFractionRing.injective R K).ne hc)
    have hcoord : (↑((finiteWeilIdele K β hc)⁻¹) : 𝔸ᶠ[R, K]) v =
        (unitEmbedding R K cK : 𝔸ᶠ[R, K]) v := by
      simp only [inv_finiteWeilIdele_apply, hv, ite_true, unitEmbedding_apply,
        FiniteAdeleRing.algebraMap_apply, cK, Units.val_mk0]
    have hprincipal : (toFractionalIdeal (unitEmbedding R K cK) : FractionalIdeal R⁰ K) =
        (↑(I * J) : FractionalIdeal R⁰ K) := by
      simp only [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, hprod,
        FractionalIdeal.coeIdeal_span_singleton, cK, Units.val_mk0]
    have hzero := (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := K) (v := v) hJ0).mpr
      (fun h ↦ hJ v (Ideal.le_of_dvd h) hv)
    calc
      _ = FractionalIdeal.count K v (↑(toFractionalIdeal (unitEmbedding R K cK))) := by
        simp only [count_coe_toFractionalIdeal, adicOrd_def, hcoord]
      _ = FractionalIdeal.count K v (↑(I * J)) := congrArg (FractionalIdeal.count K v) hprincipal
      _ = _ := by
        simpa only [FractionalIdeal.coeIdeal_mul, hzero, add_zero] using
          FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hI0)
            (FractionalIdeal.coeIdeal_ne_zero.mpr hJ0)
  · have hzero := (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := K) (v := v) hI0).mpr
      (fun h ↦ hv (hI v (Ideal.le_of_dvd h)))
    simp only [count_coe_toFractionalIdeal, adicOrd_def, inv_finiteWeilIdele_apply, hv,
      ite_false, map_one, WithZero.log_one, neg_zero, hzero]

/-- When the selector is the inverted integer itself, the inverse finite Weil idele cuts out
the ideal `(c)`. -/
theorem toFractionalIdeal_inv_finiteWeilIdele_self {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {c : R} (hc : c ≠ 0) :
    (toFractionalIdeal (finiteWeilIdele K c hc)⁻¹ : FractionalIdeal R⁰ K) =
      (span {c} : Ideal R) := by
  have h := toFractionalIdeal_finiteWeilIdele (K := K) (β := c) hc (I := span {c}) (J := ⊤)
    (mul_top _) (fun v hv ↦ hv (mem_span_singleton_self _))
    (fun v hv ↦ (v.isPrime.ne_top (top_le_iff.mp hv)).elim)
  rw [map_inv, Units.val_inv_eq_inv_val, h, inv_inv]

/-- If `(c)` is invariant under `e`, `β` and `e β` are coprime, and their product is in the
radical of `(c)`, then `(c) = I * I.map e`, where `I` is supported at the primes of `(c)`
containing `β`. The finite Weil idele cuts out the inverse of this factor. -/
theorem exists_conjugate_factor_toFractionalIdeal_finiteWeilIdele {R : Type*} [CommRing R]
    [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (e : R →+* R) {β c : R} (hc : c ≠ 0) (hconj : (span {c}).map e = span {c})
    (hβ : IsCoprime β (e β)) (hsupport : β * e β ∈ (span {c}).radical) :
    ∃ I : Ideal R, I * I.map e = span {c} ∧
      (∀ P : Ideal R, P.IsPrime → (I ≤ P ↔ span {c} ≤ P ∧ β ∈ P)) ∧
      (toFractionalIdeal (finiteWeilIdele K β hc) : FractionalIdeal R⁰ K) =
        (I : FractionalIdeal R⁰ K)⁻¹ := by
  obtain ⟨I, ⟨hprod, hI⟩, _⟩ := (span {c}).existsUnique_conjugate_factor e hconj hβ hsupport
  refine ⟨I, hprod, hI, toFractionalIdeal_finiteWeilIdele hc hprod (fun v hv ↦ ?_) ?_⟩
  · exact ((hI v.asIdeal v.isPrime).mp hv).2
  · intro v hv hβv
    have hconjβ : e β ∈ v.asIdeal :=
      ((hI (v.asIdeal.comap e) (v.isPrime.comap e)).mp (map_le_iff_le_comap.mp hv)).2
    exact v.isPrime.notMem_of_isCoprime_of_mem hβ hβv hconjβ

end TauCeti.GlobalNumberFields
