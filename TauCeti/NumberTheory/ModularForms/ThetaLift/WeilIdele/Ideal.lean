/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.Ideal.ConjugateFactor

/-!
# The fractional ideal of the finite Weil idele

The diagonal lattice cut out by a finite idele is its fractional ideal. For the finite Weil
idele, this is the inverse of the factor of `(c)` supported at primes containing the selector `β`.
When `c` generates the relative different, the factorization computes the lattice of rational
vectors used in the theta model, not merely its product with its conjugate.

The choice of selector and the diagonal lattice come from `New.Parameters.α` in
`New/Derivatives/Field/WeilData.lean` and the Weil model in `Lib/Weil/Construction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open IsDedekindDomain HeightOneSpectrum FiniteAdeleRing Ideal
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
  rw [count_coe_toFractionalIdeal, adicOrd_def, inv_finiteWeilIdele_apply,
    FractionalIdeal.coe_mk0]
  by_cases hv : β ∈ v.asIdeal
  · have hzero := (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := K) (v := v) hJ0).mpr
      (fun h ↦ hJ v (Ideal.le_of_dvd h) hv)
    have hcount : FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton R⁰ (algebraMap R K c)) =
        FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← hprod, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hI0)
          (FractionalIdeal.coeIdeal_ne_zero.mpr hJ0), hzero, add_zero]
    rw [ite_eq_left hv, valuedAdicCompletion_eq_valuation', valuation_of_algebraMap,
      ← FractionalIdeal.count_spanSingleton_algebraMap_eq_neg_log_intValuation K, hcount]
  · have hzero := (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := K) (v := v) hI0).mpr
      (fun h ↦ hv (hI v (Ideal.le_of_dvd h)))
    simp [hv, hzero]

open _root_.NumberField _root_.NumberField.IsCMField in
/-- When the invariant principal ideal `(c)` splits into conjugate factors using `β`,
its factor at the primes containing `β` is the inverse of the finite Weil idele's lattice.
The trace-one condition on the selector can be replaced by coprimality with its conjugate. -/
theorem exists_conjugate_factor_toFractionalIdeal_finiteWeilIdele {E : Type*} [Field E]
    [NumberField E] [IsCMField E] {β c : 𝓞 E} (hc : c ≠ 0)
    (hconj : (span {c}).map (ringOfIntegersComplexConj E).toRingHom = span {c})
    (hβ : IsCoprime β (ringOfIntegersComplexConj E β))
    (hsupport : β * ringOfIntegersComplexConj E β ∈ (span {c}).radical) :
    ∃ I : Ideal (𝓞 E), I * I.map (ringOfIntegersComplexConj E).toRingHom = span {c} ∧
      (toFractionalIdeal (finiteWeilIdele E β hc) : FractionalIdeal (𝓞 E)⁰ E) =
        (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹ := by
  let e := (ringOfIntegersComplexConj E).toRingHom
  obtain ⟨I, ⟨hprod, hI⟩, _⟩ := (span {c}).existsUnique_conjugate_factor e hconj hβ hsupport
  refine ⟨I, hprod, toFractionalIdeal_finiteWeilIdele hc hprod (fun v hv ↦ ?_) ?_⟩
  · exact ((hI v.asIdeal v.isPrime).mp hv).2
  · intro v hv hβv
    have hconjβ : e β ∈ v.asIdeal :=
      ((hI (v.asIdeal.comap e) (v.isPrime.comap e)).mp (map_le_iff_le_comap.mp hv)).2
    have htop := (sup_eq_top_iff_isCoprime β (e β)).mpr hβ
    exact v.isPrime.ne_top (top_unique (htop ▸ sup_le
      ((span_singleton_le_iff_mem _).mpr hβv) ((span_singleton_le_iff_mem _).mpr hconjβ)))

end TauCeti.GlobalNumberFields
