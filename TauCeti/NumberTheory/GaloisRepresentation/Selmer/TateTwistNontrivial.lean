/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# The Tate twists modulo large powers of `ℓ` are nontrivial

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Gal(E^alg/E)`, `ℓ` a prime and
`O` a `ℤ_ℓ`-algebra in which `ℓ` is a nonzerodivisor and not a unit, as in the integers of a
finite extension of `ℚ_ℓ`. For `e ≠ 0` there is a single `g ∈ G_E` which, for all large `ν`,
does not fix `1` in the Tate twist `(O/ℓ^ν)(−e)`: `cyc(g)^{−e} ≢ 1` modulo `ℓ^ν`
(`TauCeti.GaloisRep.exists_eventually_tateTwistChar_smul_one_ne_one`). So for all large `ν` the
coboundary `g ↦ cyc(g)^{−e} • 1 − 1` is a nonzero function on `G_E`.

The input is that some value of the `ℓ`-adic cyclotomic character of `G_E` is not a root of unity
(`TauCeti.exists_forall_localCyclotomicCharacter_zpow_ne_one`).

## Main results

* `TauCeti.GaloisRep.exists_eventually_tateTwistChar_smul_one_ne_one`: for `e ≠ 0`, some
  `g ∈ G_E` does not fix `1` in `(O/ℓ^ν)(−e)` for all large `ν`.

## Provenance

New: https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` has no
proof of this statement.
-/

public section

namespace TauCeti.GaloisRep

variable {E : Type*} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ i, HasEnoughRootsOfUnity (AlgebraicClosure E) (ℓ ^ i)]
  {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]

/-- **The Tate twists modulo large powers of `ℓ` are nontrivial.** Let `O` be a `ℤ_ℓ`-algebra in
which `ℓ` is a nonzerodivisor and not a unit. For `e ≠ 0` some `g ∈ Gal(E^alg/E)` does not fix `1`
in `(O/ℓ^ν)(−e)` for all large `ν`. -/
theorem exists_eventually_tateTwistChar_smul_one_ne_one (hreg : IsSMulRegular O (ℓ : O))
    (hℓ : ¬IsUnit (ℓ : O)) {e : ℕ} (he : e ≠ 0) :
    ∃ g : Gal(AlgebraicClosure E/E), ∀ᶠ ν in Filter.atTop,
      tateTwistChar ℓ E (AlgebraicClosure E) O e g • (1 : O ⧸ Ideal.span {(ℓ : O) ^ ν}) ≠ 1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(AlgebraicClosure E/E),
      cyclotomicCharacter (AlgebraicClosure E) ℓ σ.toRingEquiv ^ (-(e : ℤ)) ≠ 1 := by
    obtain ⟨σ, hσ⟩ := exists_forall_localCyclotomicCharacter_zpow_ne_one ℓ E
    exact ⟨σ, by rw [← localCyclotomicCharacter_apply]; exact hσ _ (by omega)⟩
  set u := cyclotomicCharacter (AlgebraicClosure E) ℓ σ.toRingEquiv
  have hN : (↑(u⁻¹ ^ e) : ℤ_[ℓ]) - 1 ≠ 0 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hσ
    rw [sub_ne_zero, Ne, ← Units.val_one, Units.val_inj]
    exact hσ
  refine ⟨σ, Filter.eventually_atTop.mpr ⟨(↑(u⁻¹ ^ e) - 1 : ℤ_[ℓ]).valuation + 1,
    fun ν hν h ↦ hℓ ?_⟩⟩
  set N : ℤ_[ℓ] := ↑(u⁻¹ ^ e) - 1
  -- `N = w ℓ^v` with `w` a unit and `v < ν`, while `ℓ^ν` divides the image of `N` in `O`
  have hmem : algebraMap ℤ_[ℓ] O N ∈ Ideal.span {(ℓ : O) ^ ν} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sub, map_one, sub_eq_zero]
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, tateTwistChar_apply] at h
    exact h
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hmem
  have key : (ℓ : O) ^ N.valuation * algebraMap ℤ_[ℓ] O ↑(PadicInt.unitCoeff hN) =
      (ℓ : O) ^ N.valuation * (x * (ℓ : O) ^ (ν - N.valuation)) := by
    have := congrArg (algebraMap ℤ_[ℓ] O) (PadicInt.unitCoeff_spec hN)
    rw [map_mul, map_pow, map_natCast] at this
    have hpow := pow_mul_pow_sub (ℓ : O) (show N.valuation ≤ ν by omega)
    linear_combination -this - hx - x * hpow
  have hw := hreg.pow _ key
  refine isUnit_of_dvd_unit ?_ ((PadicInt.unitCoeff hN).isUnit.map (algebraMap ℤ_[ℓ] O))
  rw [hw]
  exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

end TauCeti.GaloisRep
