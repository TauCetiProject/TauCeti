/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Functoriality
public import TauCeti.RingTheory.MilnorK.Transfer.Tower
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Group.Exponent
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.GaloisSymbol
import TauCeti.FieldTheory.GaloisCohomology.Kummer.LevelSequence
import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Torsion
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Descent of bijectivity of the Galois symbol

Let `K` be a field and `n` a natural number invertible in `K`. This file reduces the bijectivity of
the Galois symbol

```text
h_K : K_hᴹ(K)/n → Hʰ(G_K, μₙ^{⊗h})
```

to extensions of degree prime to `n` and to prime levels.

**Change of field.** Let `L/K` be a finite extension of degree `d` prime to `n`, and let `h ≥ 1`.

* If `h_L` is injective, so is `h_K`: a class that becomes divisible by `n` in `K_hᴹ(L)` is
  divisible by `n` in `K_hᴹ(K)`, by the transfer.
* If `L/K` is Galois and `h_L` is surjective, so is `h_K`. For `y ∈ Hʰ(G_K, μₙ^{⊗h})` let `z` be a
  class of `K_hᴹ(L)` with `h_L z = res y`. Then `h_L (σ z) = res y` for every `σ ∈ Gal(L/K)`, so the
  transfer `N z` satisfies `res h_K (N z) = ∑_σ h_L (σ z) = d • res y`. Restriction followed by
  corestriction is multiplication by `d`, which is invertible modulo `n`. So restriction is
  injective, `h_K (N z) = d • y`, and every class over `K` is of the form `d • y`.

**Change of level.** Surjectivity at levels `a` and `b` implies surjectivity at level `ab`, by the
exact sequence `Hʰ(μ_a^{⊗h}) → Hʰ(μ_{ab}^{⊗h}) → Hʰ(μ_b^{⊗h})`. For `K₂`, injectivity at a prime
level `ℓ` implies injectivity at level `ℓ ^ r` by Tate's theorem on the adic symbol
(`TauCeti.galoisSymbolMod_natCast_pow_injective`), and the levels `ℓ ^ r` for different `ℓ` are
independent.

Together, the Galois symbol on `K₂(K)/n` is bijective as soon as it is bijective over the cyclotomic
extension `K(ζ_ℓ)` modulo `ℓ`, for each prime `ℓ` dividing `n`
(`TauCeti.galoisSymbolMod_two_bijective_of_forall_cyclotomicField`). Over `K(ζ_ℓ)` the coefficients
are trivial, and a choice of `ζ_ℓ` turns the Galois symbol into a Brauer symbol.

## Main results

* `TauCeti.kummerTensorBaseChange_galoisSymbol_towerTransfer`: the Galois symbol of a transfer, over
  a splitting field.
* `TauCeti.galoisSymbolMod_injective_of_coprime_finrank`,
  `TauCeti.galoisSymbolMod_surjective_of_coprime_finrank`: descent along extensions of degree prime
  to `n`.
* `TauCeti.galoisSymbolMod_surjective_of_forall_prime`: surjectivity at the prime divisors of `n`
  implies surjectivity at `n`, in every degree `h ≥ 1`.
* `TauCeti.galoisSymbolMod_two_injective_of_forall_prime`: the same for injectivity on `K₂`.
* `TauCeti.galoisSymbolMod_two_bijective_of_forall_cyclotomicField`: the reduction to prime levels
  over cyclotomic extensions.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, for the
  reduction to a field containing the roots of unity by transfer, and for the passage from `ℓ` to
  `ℓ ^ r`.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), §7.5 and §8.4, for the transfer argument in all degrees and the reduction to prime levels.
-/

public section

namespace TauCeti

open ContCohomology DiagonalTensorPower

universe u

variable {K : Type u} [Field K] {n : ℕ} (hn : IsUnit (n : K)) {h : ℕ}

/-! ### Extensions of degree prime to the level -/

section Field

variable (L : Type u) [Field L] [Algebra K L] {M : Type u} [Field M] [Algebra K M]
  {y : continuousCohomology.{0, u, u} h (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))} {z : MilnorK.degree L h}

/-- If the Galois symbol of `z ∈ K_hᴹ(L)` is the image of a class `y` over `K`, then the Galois
symbol of the image of `z` under any `K`-embedding `L → M` is the image of `y` over `M`. -/
theorem galoisSymbol_degreeMap_algHom (σ : L →ₐ[K] M)
    (hz : galoisSymbol (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    galoisSymbol (by simpa using hn.map (algebraMap K M)) h (MilnorK.degreeMap (σ : L →+* M) h z) =
      kummerTensorBaseChange K M n h h y := by
  let := (σ : L →+* M).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun c ↦ (σ.commutes c).symm
  rw [← kummerTensorBaseChange_comp_apply K L M, ← hz, kummerTensorBaseChange_galoisSymbol,
    RingHom.algebraMap_toAlgebra]

/-- **The Galois symbol of a transfer, over a splitting field.** Let `L/K` be a finite extension
whose elements have minimal polynomials split over `M`, and let `z ∈ K_hᴹ(L)` have Galois symbol the
image of `y ∈ Hʰ(G_K, μₙ^{⊗h})`. Then the Galois symbol of the transfer of `z` to `K` and
`[L : K] y` have the same image in `Hʰ(G_M, μₙ^{⊗h})`. -/
theorem kummerTensorBaseChange_galoisSymbol_towerTransfer [FiniteDimensional K L] {l : List L}
    (hl : IntermediateField.adjoin K {b | b ∈ l} = ⊤)
    (hM : ∀ b : L, ((minpoly K b).map (algebraMap K M)).Splits)
    (hz : galoisSymbol (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    kummerTensorBaseChange K M n h h (galoisSymbol hn h (MilnorK.towerTransfer hl h z)) =
      Module.finrank K L • kummerTensorBaseChange K M n h h y := by
  have hcard : Field.finSepDegree K L = Nat.card (L →ₐ[K] M) :=
    Field.finSepDegree_eq_of_adjoin_splits K L M hl fun b _ ↦
      ⟨Algebra.IsIntegral.isIntegral b, hM b⟩
  rw [kummerTensorBaseChange_galoisSymbol hn M,
    MilnorK.degreeMap_algebraMap_towerTransfer_of_splits hl hM]
  -- every embedding `L → M` contributes the image of `y`
  simp only [map_nsmul, map_sum, galoisSymbol_degreeMap_algHom hn L _ hz, Finset.sum_const,
    Finset.card_univ, smul_smul]
  rw [← Nat.card_eq_fintype_card, ← hcard, mul_comm, Field.finSepDegree_mul_finInsepDegree]

/-- **Descent of injectivity** of the Galois symbol along an extension of degree prime to `n`. -/
theorem galoisSymbolMod_injective_of_coprime_finrank (hh : h ≠ 0)
    (hL : n.Coprime (Module.finrank K L))
    (H : Function.Injective
      (galoisSymbolMod (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) hh)) :
    Function.Injective (galoisSymbolMod hn hh) := by
  rw [galoisSymbolMod_injective_iff] at H ⊢
  intro x hx
  obtain ⟨y, hy⟩ := H _ (by rw [← kummerTensorBaseChange_galoisSymbol hn L x, hx, map_zero])
  exact MilnorK.exists_nsmul_eq_of_nsmul_eq_degreeMap_algebraMap hL hy

/-- **Descent of surjectivity** of the Galois symbol along a Galois extension of degree prime to
`n`. -/
theorem galoisSymbolMod_surjective_of_coprime_finrank [IsGalois K L]
    (hh : h ≠ 0) (hL : n.Coprime (Module.finrank K L))
    (H : Function.Surjective
      (galoisSymbolMod (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) hh)) :
    Function.Surjective (galoisSymbolMod hn hh) := by
  rw [galoisSymbolMod_surjective_iff] at H ⊢
  intro y
  -- the degree is prime to the exponent `n` of `Hʰ(G_K, μₙ^{⊗h})`, so `y` is a multiple of it
  obtain ⟨y, rfl⟩ := (nsmul_right_bijective_of_coprime
    (ContinuousCohomology.nsmul_continuousCohomology_eq_zero
      (X := ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))
      (nsmul_eq_zero (nsmul_additive_rootsOfUnity_eq_zero n) hh) h) hL.symm).surjective y
  -- an extension of infinite degree is only allowed for `n = 1`, where the target vanishes
  obtain h0 | h0 := eq_or_ne (Module.finrank K L) 0
  · exact ⟨0, by simp only [h0, zero_smul, map_zero]⟩
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
  obtain ⟨z, hz⟩ := H (kummerTensorBaseChange K L n h h y)
  obtain ⟨s, hs⟩ := IntermediateField.fg_top K L
  have hl : IntermediateField.adjoin K {b | b ∈ s.toList} = ⊤ := by simpa using hs
  refine ⟨MilnorK.towerTransfer hl h z, kummerTensorBaseChange_injective K n L hh hL ?_⟩
  simp only [kummerTensorBaseChange_galoisSymbol_towerTransfer hn L hl
    (fun b ↦ Normal.splits inferInstance b) hz, map_nsmul]

end Field

/-! ### Reduction to prime levels -/

section Level

/-- **Surjectivity of the Galois symbol at levels `a` and `b` implies surjectivity at level `ab`**,
in every degree `h ≥ 1`. -/
theorem galoisSymbol_surjective_mul (hh : h ≠ 0) {a b : ℕ} (ha : IsUnit (a : K))
    (hb : IsUnit (b : K)) (hab : IsUnit ((a * b : ℕ) : K))
    (Ha : Function.Surjective (galoisSymbol ha h)) (Hb : Function.Surjective (galoisSymbol hb h)) :
    Function.Surjective (galoisSymbol hab h) := by
  intro y
  -- `y` agrees at level `b` with a Galois symbol, and the difference comes from level `a`
  obtain ⟨x, hx⟩ := Hb (kummerTensorPow K (Nat.dvd_mul_left b a) h h y)
  obtain ⟨w, hw⟩ := (exact_kummerTensorIncl_kummerTensorPow hab hh h (y - galoisSymbol hab h x)).1
    (by rw [map_sub, kummerTensorPow_galoisSymbol, hx, sub_self])
  obtain ⟨z, rfl⟩ := Ha w
  refine ⟨x + b • z, ?_⟩
  rw [map_add, map_nsmul, ← kummerTensorIncl_kummerTensorPow hab hh, kummerTensorPow_galoisSymbol,
    hw, add_sub_cancel]

/-- **Surjectivity of the Galois symbol may be checked at prime levels**, in every degree
`h ≥ 1`. -/
theorem galoisSymbolMod_surjective_of_forall_prime (hh : h ≠ 0)
    (H : ∀ (p : ℕ) (hp : IsUnit (p : K)), p.Prime → p ∣ n →
      Function.Surjective (galoisSymbolMod hp hh)) :
    Function.Surjective (galoisSymbolMod hn hh) := by
  simp only [galoisSymbolMod_surjective_iff] at H ⊢
  induction n using induction_on_primes with
  | zero => simp at hn
  | one =>
    refine fun y ↦ ⟨0, ?_⟩
    rw [map_zero, ← one_smul ℕ y]
    exact (ContinuousCohomology.nsmul_continuousCohomology_eq_zero
      (nsmul_eq_zero (nsmul_additive_rootsOfUnity_eq_zero 1) hh) h y).symm
  | prime_mul p a hp ih =>
    have hp' : IsUnit (p : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_right p a)) hn
    have ha : IsUnit (a : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_left a p)) hn
    exact galoisSymbol_surjective_mul hh hp' ha hn (H p hp' hp (Nat.dvd_mul_right p a))
      (ih ha fun q hq hq' hqa ↦ H q hq hq' (hqa.mul_left p))

/-- **Injectivity of the Galois symbol on `K₂` may be checked at prime levels.** -/
theorem galoisSymbolMod_two_injective_of_forall_prime
    (H : ∀ (p : ℕ) (hp : IsUnit (p : K)), p.Prime → p ∣ n →
      Function.Injective (galoisSymbolMod hp (h := 2) two_ne_zero)) :
    Function.Injective (galoisSymbolMod hn (h := 2) two_ne_zero) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one => exact (galoisSymbolMod_injective_iff _ _).2 fun x _ ↦ ⟨x, one_smul _ x⟩
  | prime_pow p r hp hr =>
    have := Fact.mk hp
    have hp' : IsUnit (p : K) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (dvd_pow_self p hr.ne')) hn
    exact galoisSymbolMod_natCast_pow_injective hp' (H p hp' hp (dvd_pow_self p hr.ne')) r
  | coprime a b _ _ hab iha ihb =>
    have ha : IsUnit (a : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_right a b)) hn
    have hb : IsUnit (b : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_left b a)) hn
    refine (galoisSymbolMod_injective_iff _ _).2 fun x hx ↦ ?_
    -- a class divisible by the coprime numbers `a` and `b` is divisible by `a b`
    obtain ⟨y, hy⟩ := (galoisSymbolMod_injective_iff _ _).1
      (iha ha fun p hp hp' h ↦ H p hp hp' (h.mul_right b)) x
      (by rw [← kummerTensorPow_galoisSymbol hn (Nat.dvd_mul_right a b), hx, map_zero])
    obtain ⟨z, hz⟩ := (galoisSymbolMod_injective_iff _ _).1
      (ihb hb fun p hp hp' h ↦ H p hp hp' (h.mul_left a)) x
      (by rw [← kummerTensorPow_galoisSymbol hn (Nat.dvd_mul_left b a), hx, map_zero])
    obtain ⟨w, rfl, -⟩ := (nsmul_eq_nsmul_iff_of_coprime' hab).1 (hy.trans hz.symm)
    exact ⟨w, by rw [mul_smul, hy]⟩

/-- **Bijectivity of the Galois symbol on `K₂` may be checked at prime levels.** -/
theorem galoisSymbolMod_two_bijective_of_forall_prime
    (H : ∀ (p : ℕ) (hp : IsUnit (p : K)), p.Prime → p ∣ n →
      Function.Bijective (galoisSymbolMod hp (h := 2) two_ne_zero)) :
    Function.Bijective (galoisSymbolMod hn (h := 2) two_ne_zero) :=
  ⟨galoisSymbolMod_two_injective_of_forall_prime hn fun p hp hp' hpn ↦ (H p hp hp' hpn).1,
    galoisSymbolMod_surjective_of_forall_prime hn two_ne_zero fun p hp hp' hpn ↦
      (H p hp hp' hpn).2⟩

/-- **Reduction to fields containing the roots of unity.** The Galois symbol
`K₂(K)/n → H²(G_K, μₙ^{⊗2})` is bijective if, for every prime `p` dividing `n`, the Galois symbol
modulo `p` is bijective over the cyclotomic extension `K(ζ_p)`. -/
theorem galoisSymbolMod_two_bijective_of_forall_cyclotomicField
    (H : ∀ (p : ℕ) (hp : IsUnit (p : CyclotomicField p K)), p.Prime → p ∣ n →
      Function.Bijective (galoisSymbolMod hp (h := 2) two_ne_zero)) :
    Function.Bijective (galoisSymbolMod hn (h := 2) two_ne_zero) := by
  refine galoisSymbolMod_two_bijective_of_forall_prime hn fun p hp hp' hpn ↦ ?_
  have : NeZero (p : K) := ⟨hp.ne_zero⟩
  have : NeZero p := ⟨hp'.ne_zero⟩
  let L := CyclotomicField p K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  have : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  -- the degree of `K(ζ_p)` divides `p - 1`
  have hL : p.Coprime (Module.finrank K L) :=
    hp'.coprime_iff_not_dvd.2 (IsCyclotomicExtension.not_dvd_finrank K hp'.one_lt L)
  have HL := H p (by simpa using hp.map (algebraMap K L)) hp' hpn
  exact ⟨galoisSymbolMod_injective_of_coprime_finrank hp L two_ne_zero hL HL.1,
    galoisSymbolMod_surjective_of_coprime_finrank hp L two_ne_zero hL HL.2⟩

end Level

end TauCeti
