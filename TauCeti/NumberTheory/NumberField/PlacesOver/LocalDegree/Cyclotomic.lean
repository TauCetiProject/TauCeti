/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PlacesOver.LocalDegree
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree

/-!
# Infinite exponents in local degrees from roots of unity

* `AbsoluteValue.Place.localDegree_apply_eq_top_of_hasEnoughRootsOfUnity` gives infinite
  exponent at ℓ whenever the field contains roots of unity of every ℓ-power order.
* `AbsoluteValue.Place.localDegree_eq_top_of_hasEnoughRootsOfUnity` gives local degree
  `⊤` at every finite place of a field containing all roots of unity. For an algebraic
  closure of ℚ, import `Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed` and use
  `w.localDegree_eq_top_of_hasEnoughRootsOfUnity (fun _ _ ↦ inferInstance) hw`.
-/

public section

open NumberField
open TauCeti (Supernatural)

namespace AbsoluteValue.Place

universe u

variable {L : Type u} [Field L] [CharZero L] (w : Place L)

/-- If the field contains the roots of unity of all ℓ-power orders, the exponent of ℓ
in every local degree is infinite. -/
theorem localDegree_apply_eq_top_of_hasEnoughRootsOfUnity (ℓ : Nat.Primes)
    (h : ∀ r : ℕ, HasEnoughRootsOfUnity L ((ℓ : ℕ) ^ r)) (hw : IsNonarchimedean w.val) :
    w.localDegree hw ℓ = ⊤ := by
  let v := finitePlaceEquiv ℚ ⟨w.under ℚ, isNonarchimedean_under_of_liesOver _ hw⟩
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun j ↦ ?_
  obtain ⟨r, hr⟩ :=
    (IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg.{u}
      ℓ.property j v.maximalIdeal).exists
  have : NeZero ((ℓ : ℕ) ^ r) := ⟨pow_ne_zero _ ℓ.property.ne_zero⟩
  have := h r
  obtain ⟨E, -, hE, -⟩ :=
    HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ (M := L) ((ℓ : ℕ) ^ r)
  have := IsCyclotomicExtension.numberField {(ℓ : ℕ) ^ r} ℚ E
  let u := finitePlaceEquiv E ⟨w.under E, isNonarchimedean_under_of_liesOver _ hw⟩
  have huv : u.under ℚ = v := by simp [u, v]
  have : u.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
    rw [← huv]
    exact inferInstanceAs (u.LiesOver (u.under ℚ))
  rw [← Supernatural.ofNat_prime_pow_le_iff]
  apply le_trans _ (w.ofNat_localDegree_finitePlaceEquiv_under_le E hw)
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  simp only [PNat.pow_coe, Nat.Primes.coe_pnat_nat, PNat.mk_coe, FinitePlace.localDegree_def]
  exact hr E u.maximalIdeal.asIdeal

/-- In a field containing all roots of unity, in particular an algebraic closure of ℚ,
the local degree of every finite place has infinite exponent at every prime. -/
theorem localDegree_eq_top_of_hasEnoughRootsOfUnity
    (h : ∀ (n : ℕ) [NeZero n], HasEnoughRootsOfUnity L n) (hw : IsNonarchimedean w.val) :
    w.localDegree hw = ⊤ := by
  ext ℓ
  have : NeZero (ℓ : ℕ) := ⟨ℓ.property.ne_zero⟩
  rw [Supernatural.top_apply]
  exact w.localDegree_apply_eq_top_of_hasEnoughRootsOfUnity ℓ (fun _ ↦ h _) hw

end AbsoluteValue.Place
