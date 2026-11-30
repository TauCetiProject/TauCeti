/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.Group.Hom.TwistedNorm
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.Hilbert90.TameLevel

/-!
# Hilbert's Theorem 90 for finite ideles along a single automorphism

Let `L` be a number field, `σ : L ≃+* L` a ring automorphism of `L` (necessarily of finite order),
and `u` a finite adele of `L` with `∏ i ∈ Finset.range (orderOf σ), σ^i u = 1`. Then `u * σ c = c`
for some invertible finite adele `c`.

## Main results

* `TauCeti.GlobalNumberFields.exists_dvd_dvd_mul_finiteAdeleEquiv_eq`: two solutions of
  `u * σ x = x` in the finite adeles admit a common divisor solving the same equation.
* `TauCeti.GlobalNumberFields.span_mul_finiteAdeleEquiv_fixed_eq_top`: when the twisted norm of
  `u` along `σ` is `1`, the solutions of `u * σ x = x` span the finite adeles over `L`.
* `TauCeti.GlobalNumberFields.exists_isUnit_mul_finiteAdeleEquiv_eq`: Hilbert's Theorem 90 for
  finite ideles of a number field along a single ring automorphism.
* `TauCeti.GlobalNumberFields.exists_isUnit_mul_finiteAdeleGaloisAction_eq`: specialization for
  `σ : L ≃ₐ[K] L` via `finiteAdeleGaloisAction`.

## Provenance

Adapted from `New.exists_dvd_dvd_mul_adeleMap_eq` and `New.hilbert90_finite_idele` in
`src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField IsDedekindDomain Valued

namespace TauCeti.GlobalNumberFields

variable {L : Type*} [Field L] [NumberField L]

/-- Two finite adeles `a` and `b` solving `u * σ x = x` admit a common divisor `c` solving
`u * σ c = c`, obtained placewise by taking the coordinate of larger valuation. -/
theorem exists_dvd_dvd_mul_finiteAdeleEquiv_eq (σ : L ≃+* L)
    {u a b : FiniteAdeleRing (𝓞 L) L}
    (ha : u * finiteAdeleEquiv L L σ a = a) (hb : u * finiteAdeleEquiv L L σ b = b) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, c ∣ a ∧ c ∣ b ∧ u * finiteAdeleEquiv L L σ c = c := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 L)) := {w | v (b w) ≤ v (a w)}
  let c : FiniteAdeleRing (𝓞 L) L := b + FiniteAdeleRing.indicatorOne S * (a - b)
  have hc_apply (w : HeightOneSpectrum (𝓞 L)) :
      c w = if v (b w) ≤ v (a w) then a w else b w := by
    simp only [c, S, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.indicatorOne_apply, Set.mem_ofPred_eq]
    by_cases hle : v (b w) ≤ v (a w) <;> simp [hle]
  have hdvd {x : FiniteAdeleRing (𝓞 L) L} (hx : ∀ w, v (x w) ≤ v (c w)) : c ∣ x := by
    let y : FiniteAdeleRing (𝓞 L) L :=
      ⟨fun w ↦ if c w = 0 then 0 else x w / c w, Filter.Eventually.of_forall fun w ↦ by
        by_cases hw : c w = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte, SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
            map_div₀]
          exact div_le_one_of_le₀ (hx w) zero_le⟩
    have hy_apply (w : HeightOneSpectrum (𝓞 L)) : y w = if c w = 0 then 0 else x w / c w := rfl
    refine ⟨y, FiniteAdeleRing.ext L fun w ↦ ?_⟩
    rw [FiniteAdeleRing.mul_apply, hy_apply]
    by_cases hw : c w = 0
    · have hxw := hx w; rw [hw, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hxw
      simp [hxw, hw]
    · simp [hw, mul_div_cancel₀ _ hw]
  refine ⟨c,
    hdvd fun w ↦ by rw [hc_apply]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h],
    hdvd fun w ↦ by rw [hc_apply]; split_ifs with h <;> [exact h; exact le_rfl],
    FiniteAdeleRing.ext L fun w' ↦ ?_⟩
  obtain ⟨w, rfl⟩ :=
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).surjective w'
  set ew := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) w
  have haw : u ew * finiteAdeleEquiv L L σ a ew = a ew := by
    rw [← FiniteAdeleRing.mul_apply, ha]
  have hbw : u ew * finiteAdeleEquiv L L σ b ew = b ew := by
    rw [← FiniteAdeleRing.mul_apply, hb]
  rw [FiniteAdeleRing.mul_apply]
  by_cases hu : u ew = 0
  · simp [hc_apply, hu, (by rw [← haw, hu, zero_mul] : a ew = 0),
      (by rw [← hbw, hu, zero_mul] : b ew = 0)]
  · rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr σ
      (σ.valuation_equivOfRingEquiv w)] at haw hbw ⊢
    have hle : v (b ew) ≤ v (a ew) ↔ v (b w) ≤ v (a w) := by
      rw [← haw, ← hbw, map_mul, map_mul, HeightOneSpectrum.valued_adicCompletionCongr,
        HeightOneSpectrum.valued_adicCompletionCongr]
      exact mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hu))
    rw [hc_apply ew, hc_apply w, if_congr hle rfl rfl]; split_ifs <;> assumption

/-- When the twisted norm of a finite adele `u` along `σ : L ≃+* L` is `1`, the solutions of
`u * σ x = x` span the finite adele ring over `L`. -/
theorem span_mul_finiteAdeleEquiv_fixed_eq_top (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    Submodule.span L {x : FiniteAdeleRing (𝓞 L) L | u * finiteAdeleEquiv L L σ x = x} = ⊤ := by
  let τ : FiniteAdeleRing (𝓞 L) L →ₛₗ[(σ.toRatAlgEquiv : L →+* L)] FiniteAdeleRing (𝓞 L) L :=
    { toFun x := u * finiteAdeleEquiv L L σ x
      map_add' x y := by rw [map_add, mul_add]
      map_smul' a x := by
        simp only [Algebra.smul_def, map_mul, finiteAdeleEquiv_algebraMap, RingHom.coe_coe,
          RingEquiv.coe_toRatAlgEquiv, mul_left_comm] }
  have hpow (n : ℕ) : (σ.toRatAlgEquiv ^ n).toRingEquiv = σ ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']; ext x; exact congrArg σ (RingEquiv.congr_fun ih x)
  have hord : orderOf σ.toRatAlgEquiv = orderOf σ :=
    orderOf_eq_orderOf_iff.mpr fun n ↦ by
      rw [← AlgEquiv.toRingEquiv_injective.eq_iff, hpow n]; rfl
  have hτ_iter (x : FiniteAdeleRing (𝓞 L) L) : τ^[orderOf σ.toRatAlgEquiv] x = x := by
    have h1 := MonoidHom.iterate_mul_map_eq_twistedNorm_mul
      (finiteAdeleEquiv L L σ : FiniteAdeleRing (𝓞 L) L →* _) u (orderOf σ) x
    rw [MonoidHom.twistedNorm_eq_prod_iterate] at h1
    simp only [MonoidHom.coe_ofClass, finiteAdeleEquiv_iterate_apply, hu, one_mul,
      pow_orderOf_eq_one] at h1
    rw [hord]
    exact h1.trans (RingEquiv.congr_fun (finiteAdeleEquiv_refl L) x)
  -- Descent at the zero prime of the field `L`: some nonzero `r ∈ L` scales every vector into the
  -- `L`-span of the fixed points of `τ`, and dividing by `r` gives the full space.
  have htame := σ.toRatAlgEquiv.isTameAtLevel_orderOf (isOfFinOrder_of_finite _)
  obtain ⟨r, hr, hspan⟩ := htame.exists_smul_mem_span_fixedPoints τ hτ_iter ⊥ (by simp)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hr0 : r ≠ 0 := Ideal.mem_bot.not.mp hr
  simpa [Function.fixedPoints, Function.IsFixedPt, τ, smul_smul, hr0] using
    Submodule.smul_mem _ r⁻¹ (hspan x)

/-- **Hilbert's Theorem 90 for finite ideles along a single automorphism.** If
`∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1`, then `u * σ c = c` for some
invertible finite adele `c`. -/
theorem exists_isUnit_mul_finiteAdeleEquiv_eq (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleEquiv L L σ c = c := by
  have h1 : (1 : FiniteAdeleRing (𝓞 L) L) ∈
      Submodule.span L {x | u * finiteAdeleEquiv L L σ x = x} := by
    rw [span_mul_finiteAdeleEquiv_fixed_eq_top σ hu]; trivial
  have hdiv (x : FiniteAdeleRing (𝓞 L) L)
      (hx : x ∈ Submodule.span L {y | u * finiteAdeleEquiv L L σ y = y}) :
      ∃ c : FiniteAdeleRing (𝓞 L) L, c ∣ x ∧ u * finiteAdeleEquiv L L σ c = c := by
    induction hx using Submodule.span_induction with
    | mem c hc => exact ⟨c, dvd_rfl, hc⟩
    | zero => exact ⟨0, dvd_rfl, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨a, had, ha⟩ := hx; obtain ⟨b, hbd, hb⟩ := hy
      obtain ⟨c, hca, hcb, hc⟩ := exists_dvd_dvd_mul_finiteAdeleEquiv_eq σ ha hb
      exact ⟨c, dvd_add (hca.trans had) (hcb.trans hbd), hc⟩
    | smul r _ _ hx =>
      obtain ⟨c, hcd, hc⟩ := hx
      exact ⟨c, by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right hcd _, hc⟩
  obtain ⟨c, hcd, hc⟩ := hdiv 1 h1; exact ⟨c, isUnit_of_dvd_one hcd, hc⟩

/-- Specialization of `exists_isUnit_mul_finiteAdeleEquiv_eq` to `σ : L ≃ₐ[K] L` acting via
`finiteAdeleGaloisAction`. -/
theorem exists_isUnit_mul_finiteAdeleGaloisAction_eq {K : Type*} [Field K] [Algebra K L]
    (σ : L ≃ₐ[K] L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleGaloisAction K L (σ ^ i) u = 1) :
    ∃ c : FiniteAdeleRing (𝓞 L) L, IsUnit c ∧ u * finiteAdeleGaloisAction K L σ c = c := by
  have hpow (i : ℕ) : (σ ^ i).toRingEquiv = σ.toRingEquiv ^ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ']; ext x; exact congrArg σ (RingEquiv.congr_fun ih x)
  have hord : orderOf σ.toRingEquiv = orderOf σ :=
    orderOf_eq_orderOf_iff.mpr fun n ↦ by
      rw [← hpow n, ← AlgEquiv.toRingEquiv_injective.eq_iff]; rfl
  simpa only [finiteAdeleGaloisAction_apply] using
    exists_isUnit_mul_finiteAdeleEquiv_eq σ.toRingEquiv (u := u) (by
      rw [hord]; refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) hu
      rw [finiteAdeleGaloisAction_apply, hpow i])

end TauCeti.GlobalNumberFields
