/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient

/-!
# Inertia in prime-to-residue-characteristic abelian quotients

For a continuous finite abelian quotient of the absolute Galois group of a nonarchimedean
local field, if the quotient order is prime to the residue characteristic, the inertia order
divides the base residue-field cardinality minus one. This restricts the possible ramification
in such quotients.
See `inertia_card_dvd_residueField_card_sub_one_of_prime_to_residueChar`.
-/

public section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

/-- Under a continuous homomorphism `f` from `Gal(Kᵃˡᵍ/K)` to a finite abelian group of order
prime to `ringChar 𝓀[K]`, the inertia image has order dividing `Nat.card 𝓀[K] - 1`.
The bound uses the Frobenius conjugation relation on tame inertia (Serre, *Corps Locaux*, IV §2). -/
theorem inertia_card_dvd_residueField_card_sub_one_of_prime_to_residueChar
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    {f : Field.absoluteGaloisGroup K →* A} (hf : Continuous f)
    (hA : (Nat.card A).Coprime (ringChar 𝓀[K])) :
    Nat.card ((inertiaSubgroup K).map f) ∣ Nat.card 𝓀[K] - 1 := by
  have : Finite A := (Nat.card_ne_zero.mp fun h ↦
    CharP.ringChar_ne_one (by simpa only [h, Nat.coprime_zero_left] using hA)).2
  -- The wild image is both a `p`-group and a subgroup of a group of prime-to-`p` order.
  have hP : wildInertiaSubgroup K ≤ f.ker := by
    let g := f.domRestrict (wildInertiaSubgroup K)
    have hg : IsOpen (g.ker : Set (wildInertiaSubgroup K)) :=
      (isOpen_discrete {1}).preimage (hf.comp continuous_subtypeVal)
    obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp
      ((isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).isPGroup_range g hg)
    have hcard : Nat.card g.range = 1 :=
      Nat.eq_one_of_dvd_coprimes (hA.pow_right n) (Subgroup.card_subgroup_dvd_card _) hn
    have hg₁ : g = 1 := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp hcard)
    exact fun x hx ↦ MonoidHom.mem_ker.mpr (DFunLike.congr_fun hg₁ ⟨x, hx⟩)
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  -- In the abelian image, Frobenius fixes the image of the tame generator.
  let F : tameQuotient K →* A := QuotientGroup.lift (wildInertiaSubgroup K) f hP
  have hF (x : Field.absoluteGaloisGroup K) : F (toTameQuotient K x) = f x :=
    toTameQuotient_apply x ▸ QuotientGroup.lift_mk _ hP x
  have hpow : f τ = f τ ^ Nat.card 𝓀[K] := by
    have h := congrArg F (hσ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property)
    simp only [map_mul, map_inv, map_pow, hF] at h
    rwa [mul_comm (f σ) (f τ), mul_assoc, mul_inv_cancel, mul_one] at h
  have hcyc : (inertiaSubgroup K).map f = Subgroup.zpowers (f τ) := by
    rw [map_inertiaSubgroup_eq_topologicalClosure_zpowers f hf hP hτ]
    apply SetLike.coe_injective
    exact (isClosed_discrete _).closure_eq
  rw [hcyc, Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
  apply mul_left_cancel (a := f τ)
  rw [mul_pow_sub_one (Nat.ne_of_gt Nat.card_pos), ← hpow, mul_one]

end TauCeti.LocalFieldsRamification
