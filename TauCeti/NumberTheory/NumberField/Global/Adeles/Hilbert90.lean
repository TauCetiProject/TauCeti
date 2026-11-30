/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.Hom.TwistedNorm
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Hilbert's Theorem 90 for finite ideles along a single automorphism

Let `L` be a number field, `σ : L ≃+* L` a ring automorphism of `L` (necessarily of finite order),
and `u` a finite adele of `L` with `∏ i ∈ Finset.range (orderOf σ), σ^i u = 1`. Then `u * σ c = c`
for some invertible finite adele `c`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleEquiv_iterate`: the `i`-th iterate of
  `finiteAdeleEquiv L L σ` is `finiteAdeleEquiv L L (σ ^ i)`.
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
`Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` of `grh-lean` (Apache 2.0).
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
    have h : c w = b w + FiniteAdeleRing.indicatorOne (K := L) S w * (a w - b w) := rfl
    rw [h, FiniteAdeleRing.indicatorOne_apply]; by_cases hle : v (b w) ≤ v (a w) <;> simp [S, hle]
  have hdvd {x : FiniteAdeleRing (𝓞 L) L} (hx : ∀ w, v (x w) ≤ v (c w)) : c ∣ x := by
    let y : FiniteAdeleRing (𝓞 L) L :=
      ⟨fun w ↦ if c w = 0 then 0 else x w / c w, Filter.Eventually.of_forall fun w ↦ by
        by_cases hw : c w = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte, SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
            map_div₀]
          exact div_le_one_of_le₀ (hx w) zero_le⟩
    refine ⟨y, FiniteAdeleRing.ext L fun w ↦ ?_⟩
    have hm : (c * y) w = c w * y w := rfl; rw [hm]
    by_cases hw : c w = 0
    · have hxw := hx w; rw [hw, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hxw
      rw [hxw, hw, zero_mul]
    · have hy : y w = x w / c w := ite_eq_right hw; rw [hy, mul_div_cancel₀ _ hw]
  refine ⟨c,
    hdvd fun w ↦ by rw [hc_apply]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h],
    hdvd fun w ↦ by rw [hc_apply]; split_ifs with h <;> [exact h; exact le_rfl],
    FiniteAdeleRing.ext L fun w' ↦ ?_⟩
  obtain ⟨w, rfl⟩ :=
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).surjective w'
  set ew := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) w
  have haw : u ew * finiteAdeleEquiv L L σ a ew = a ew := congrArg (fun z ↦ z ew) ha
  have hbw : u ew * finiteAdeleEquiv L L σ b ew = b ew := congrArg (fun z ↦ z ew) hb
  have hm : (u * finiteAdeleEquiv L L σ c) ew = u ew * finiteAdeleEquiv L L σ c ew := rfl; rw [hm]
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

/-- The `i`-th iterate of `finiteAdeleEquiv L L σ` is transport along `σ ^ i`. -/
theorem finiteAdeleEquiv_iterate (σ : L ≃+* L) (i : ℕ) (x : FiniteAdeleRing (𝓞 L) L) :
    (finiteAdeleEquiv L L σ)^[i] x = finiteAdeleEquiv L L (σ ^ i) x := by
  induction i with
  | zero => exact (RingEquiv.congr_fun (finiteAdeleEquiv_refl L) x).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact RingEquiv.congr_fun (finiteAdeleEquiv_trans L L L (σ ^ i) σ) x

/-- When the twisted norm of a finite adele `u` along `σ : L ≃+* L` is `1`, the solutions of
`u * σ x = x` span the finite adele ring over `L`. -/
theorem span_mul_finiteAdeleEquiv_fixed_eq_top (σ : L ≃+* L) {u : FiniteAdeleRing (𝓞 L) L}
    (hu : ∏ i ∈ Finset.range (orderOf σ), finiteAdeleEquiv L L (σ ^ i) u = 1) :
    Submodule.span L {x : FiniteAdeleRing (𝓞 L) L | u * finiteAdeleEquiv L L σ x = x} = ⊤ := by
  have hfin : IsOfFinOrder σ :=
    have : Finite (L ≃+* L) := Finite.of_injective
      (f := fun f : L ≃+* L ↦ (AlgEquiv.ofRingEquiv (f := f) fun r : ℚ ↦ by simp : L ≃ₐ[ℚ] L))
      fun _ _ h ↦ RingEquiv.ext fun x ↦ AlgEquiv.congr_fun h x
    isOfFinOrder_of_finite σ
  let τ : Module.End ℤ (FiniteAdeleRing (𝓞 L) L) := AddMonoidHom.toIntLinearMap
    { toFun x := u * finiteAdeleEquiv L L σ x, map_zero' := by simp
      map_add' x y := by rw [map_add, mul_add] }
  have hτ_iter (x : FiniteAdeleRing (𝓞 L) L) : τ^[orderOf σ] x = x := by
    have h1 := MonoidHom.iterate_mul_map_eq_twistedNorm_mul
      (finiteAdeleEquiv L L σ).toMonoidHom u (orderOf σ) x
    rw [MonoidHom.twistedNorm_eq_prod_iterate] at h1
    have hcoe : ⇑(finiteAdeleEquiv L L σ).toMonoidHom = ⇑(finiteAdeleEquiv L L σ) := rfl
    simp only [hcoe, finiteAdeleEquiv_iterate, hu, one_mul, pow_orderOf_eq_one] at h1
    exact h1.trans (RingEquiv.congr_fun (finiteAdeleEquiv_refl L) x)
  have hn := Nat.pos_of_ne_zero (orderOf_pos_iff.mpr hfin).ne'
  let P := LinearEquiv.ofBijective τ
    ⟨Function.LeftInverse.injective (g := τ^[orderOf σ - 1]) fun x ↦ by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hτ_iter],
     Function.RightInverse.surjective (g := τ^[orderOf σ - 1]) fun x ↦ by
      rw [← Function.iterate_succ_apply' (f := τ), Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      exact hτ_iter x⟩
  let G := Subgroup.zpowers σ; let s : G := ⟨σ, Subgroup.mem_zpowers σ⟩
  have : Finite G := (hfin.powers_eq_zpowers ▸ hfin.finite_powers).to_subtype
  have hpowG (g : G) : ∃ n : ℕ, s ^ n = g :=
    let ⟨n, hn⟩ := hfin.mem_powers_iff_mem_zpowers.mpr g.property; ⟨n, Subtype.ext hn⟩
  let H := monoidHomOfForallMemZpowers (g := s) (g' := P)
    (fun g ↦ let ⟨n, hn⟩ := hpowG g; hn ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers s) n)
    ((Subgroup.orderOf_coe s).symm ▸ orderOf_dvd_iff_pow_eq_one.mpr
      (LinearEquiv.ext fun x ↦ (pow_apply_eq_iterate P (orderOf σ) x).trans (hτ_iter x)))
  let ρ : Representation ℤ G _ := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H
  have hs (x : FiniteAdeleRing (𝓞 L) L) : ρ s x = u * finiteAdeleEquiv L L σ x :=
    congrArg (fun f : _ ≃ₗ[ℤ] _ ↦ f x) (monoidHomOfForallMemZpowers_apply_gen (g := s) (g' := P) ..)
  have hρ (g : G) (a : L) (x : FiniteAdeleRing (𝓞 L) L) : ρ g (a • x) = (g • a) • ρ g x := by
    obtain ⟨n, rfl⟩ := hpowG g
    induction n generalizing a x with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ih, hs, hs,
        Algebra.smul_def, Algebra.smul_def, map_mul, finiteAdeleEquiv_algebraMap, mul_left_comm]
                   rfl
  exact eq_top_iff.mpr (TauCeti.GaloisDescent.span_invariants_eq_top (L := L) hρ ▸
    Submodule.span_mono fun x hx ↦ (hs x).symm.trans ((ρ.mem_invariants x).mp hx s))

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
  let f : (L ≃ₐ[K] L) →* (L ≃+* L) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ ↦ rfl⟩
  have hord : orderOf σ.toRingEquiv = orderOf σ :=
    orderOf_injective f (fun _ _ h ↦ AlgEquiv.ext fun x ↦ RingEquiv.congr_fun h x) σ
  simpa only [finiteAdeleGaloisAction_apply] using
    exists_isUnit_mul_finiteAdeleEquiv_eq σ.toRingEquiv (u := u) (by
      rw [hord]; refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_) hu
      rw [finiteAdeleGaloisAction_apply]
      exact congrArg (fun e ↦ finiteAdeleEquiv L L e u) (map_pow f σ i).symm)

end TauCeti.GlobalNumberFields
