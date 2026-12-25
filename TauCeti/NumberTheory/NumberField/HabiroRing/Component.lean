/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HabiroRing
public import TauCeti.RingTheory.Etale.HabiroRing.Component
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.RingTheory.Localization.Away.Units

/-!
# The components of the Habiro ring of a number field

Let `K` be a number field, `Δ ≠ 0` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. The Habiro ring of `K` with `Δ` inverted is the product of the rings of glued
families on the components of the orders with respect to `Δ`. The components are indexed by the
positive integers `d` all of whose prime factors divide `Δ`, and the component of `d` consists of
the orders `d * k` with `k` coprime to `Δ`.

The factor of `d` is a domain if `K ∩ ℚ(ζ_d) = ℚ`. In particular the factor of `d = 1`, the ring of
glued families on the orders coprime to `Δ`, is always a domain. The condition on `d` cannot be
dropped: for `K = ℚ(i)`, `Δ = 4` and `d = 4` the coefficient ring `R[X]/(Φ_4)` is a product of two
copies of `R`.

## Main definitions

* `NumberField.habiroRing.componentProductEquiv`: the Habiro ring of a number field as a product
  over the components of the orders.

## Main results

* `NumberField.isDomain_arithmeticHabiroRingOn_orderComponent`: the factor of `d` is a domain if
  `K ∩ ℚ(ζ_d) = ℚ`.
* `NumberField.isDomain_arithmeticHabiroRingOn_orderComponent_one`: the factor of the orders coprime
  to `Δ` is a domain.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Remark 1.2, p. 7.
-/

public section

open Ideal IntermediateField Polynomial TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Δ : ℤ} (R : Type*) [CommRing R] [Algebra (𝓞 K) R]

/-- **The component decomposition of the Habiro ring of a number field.** The Habiro ring of `K`
with `Δ` inverted is the product of the rings of glued families on the components of the orders,
indexed by the positive integers `d` all of whose prime factors divide `Δ`. The factor at `d` is
restriction to the orders with the same `Δ`-primary part as `d`. -/
noncomputable def habiroRing.componentProductEquiv (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] :
    haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
    habiroRing R hΔ ≃+*
      ∀ d : primaryOrders Δ.natAbs, arithmeticHabiroRingOn R (orderComponent Δ.natAbs (d : ℕ+)) :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  (RingEquiv.subringCongr (habiroRing_eq_arithmeticHabiroRing R hΔ)).trans <|
    arithmeticHabiroRing.componentProductEquiv R <| by
      have h : IsUnit (algebraMap (𝓞 K) R (algebraMap ℤ (𝓞 K) Δ)) :=
        IsLocalization.Away.algebraMap_isUnit _
      rcases Int.natAbs_eq Δ with h' | h' <;> rw [h'] at h <;> simpa using h

/-- The factor at `d` of an element has the same Taylor expansions as the element, in the orders of
the component of `d`. -/
@[simp]
theorem habiroRing.componentProductEquiv_apply_apply (hΔ : discr K ∣ Δ)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] (f : habiroRing R hΔ)
    (d : primaryOrders Δ.natAbs) (m : orderComponent Δ.natAbs (d : ℕ+)) :
    (habiroRing.componentProductEquiv R hΔ f d).val m = f.val m := by
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  rw [habiroRing.componentProductEquiv, RingEquiv.trans_apply,
    arithmeticHabiroRing.componentProductEquiv_apply, arithmeticHabiroRing.restrictOrders_apply]
  rfl

/-- In a localization of `𝓞 K` away from `Δ`, a prime number that does not divide `Δ` is not
invertible. -/
private theorem not_isUnit_natCast_of_not_dvd [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]
    {p : ℕ} (hp : p.Prime) (hpΔ : ¬p ∣ Δ.natAbs) : ¬IsUnit (p : R) := by
  have h := IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral
    (B := ℤ) (A := 𝓞 K) Δ R (Nat.prime_iff_prime_int.mp hp)
  rw [← Int.natCast_dvd, ← h] at hpΔ
  simpa using hpΔ

/-- **Domain criterion for a component.** Let `Δ ≠ 0` be divisible by the discriminant of `K`, let
`d` be a positive integer, and let `ζ` be a primitive `d`-th root of unity in an extension field
of `K`. If `K ∩ ℚ(ζ) = ℚ`, the ring of glued families on the
component of `d` is a domain. -/
theorem isDomain_arithmeticHabiroRingOn_orderComponent (hΔ : discr K ∣ Δ) (hΔ0 : Δ ≠ 0)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] {d : ℕ+}
    {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ d)
    (h : (IsScalarTower.toAlgHom ℚ K Ω).fieldRange ⊓ ℚ⟮ζ⟯ = ⊥) :
    haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
    IsDomain (arithmeticHabiroRingOn R (orderComponent Δ.natAbs d)) := by
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  -- `R` is a subring of `K`.
  have hu : IsUnit (algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) Δ)) := by simpa using hΔ0
  have hle : Submonoid.powers (algebraMap ℤ (𝓞 K) Δ) ≤ nonZeroDivisors (𝓞 K) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by simpa using hΔ0)
  let g : R →+* K := IsLocalization.Away.lift (algebraMap ℤ (𝓞 K) Δ) hu
  have hg : Function.Injective g := (IsLocalization.lift_injective_iff _).mpr fun x y ↦ by
    rw [(IsLocalization.injective R hle).eq_iff, RingOfIntegers.coe_injective.eq_iff]
  let _ : Algebra R K := g.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hg
  exact arithmeticHabiroRingOn.isDomain_orderComponent (K := K) (Int.natAbs_ne_zero.mpr hΔ0)
    (fun p hp hpΔ ↦ not_isUnit_natCast_of_not_dvd (K := K) R hp hpΔ) <|
      irreducible_cyclotomic_of_fieldRange_inf_adjoin_eq_bot
        (cyclotomic.irreducible_rat d.pos) hζ h

/-- **The component of the orders coprime to `Δ` is a domain.** Let `Δ ≠ 0` be divisible by the
discriminant of `K`. The ring of glued families over `R = (𝓞 K)[1/Δ]` on the orders coprime to `Δ`
is a domain. -/
theorem isDomain_arithmeticHabiroRingOn_orderComponent_one (hΔ : discr K ∣ Δ) (hΔ0 : Δ ≠ 0)
    [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R] :
    haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
    IsDomain (arithmeticHabiroRingOn R (orderComponent Δ.natAbs 1)) :=
  isDomain_arithmeticHabiroRingOn_orderComponent R hΔ hΔ0
    (Ω := K) (ζ := 1) (by simp) (by simp)

end NumberField
