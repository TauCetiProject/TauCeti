/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Functoriality
import TauCeti.Algebra.Group.Coprime
import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Transfer
import TauCeti.FieldTheory.GaloisCohomology.Kummer.AlgebraicExtension
import TauCeti.FieldTheory.GaloisCohomology.Kummer.LevelSequence
import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Torsion
import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Descent of bijectivity of the Galois symbol

Let `K` be a field and `n` a natural number invertible in `K`. This file reduces the bijectivity of
the Galois symbol

```text
h_K : K_hᴹ(K)/n → Hʰ(G_K, μₙ^{⊗h})
```

to extensions of degree prime to `n`, to prime levels, and to fields all of whose finite extensions
have prime power degree.

**Change of field.** Let `L/K` be an algebraic extension whose finite subextensions have degree
prime to `n`, and let `h ≥ 1`. The extension may be infinite, and need not be separable or normal.
If `h_L` is injective, so is `h_K`, and if `h_L` is surjective, so is `h_K`.

* A class of `K_hᴹ(K)` that becomes divisible by `n` in `K_hᴹ(L)` is divisible by `n` in
  `K_hᴹ(E)` for a finite subextension `E`, and so in `K_hᴹ(K)`, by the transfer.
* If the image over `L` of `y ∈ Hʰ(G_K, μₙ^{⊗h})` is the Galois symbol of a class of `K_hᴹ(L)`, then
  the image of `y` over a finite subextension `E` is the Galois symbol of some `w ∈ K_hᴹ(E)`. The
  transfer `N w` satisfies `h_K (N w) = [E : K] • y`
  (`TauCeti.galoisSymbol_towerTransfer_eq_finrank_nsmul`), and `[E : K]` is invertible modulo `n`.

**Change of level.** Surjectivity at levels `a` and `b` implies surjectivity at level `ab`, by the
exact sequence `Hʰ(μ_a^{⊗h}) → Hʰ(μ_{ab}^{⊗h}) → Hʰ(μ_b^{⊗h})`. For `K₂`, injectivity at a prime
level `ℓ` implies injectivity at level `ℓ ^ r` by Tate's theorem on the adic symbol
(`TauCeti.galoisSymbolMod_two_natCast_pow_injective`), and the levels `ℓ ^ r` for different `ℓ` are
independent.

Together, the Galois symbol on `K₂(K)/n` is bijective as soon as it is bijective over the cyclotomic
extension `K(ζ_ℓ)` modulo `ℓ`, for each prime `ℓ` dividing `n`
(`TauCeti.galoisSymbolMod_two_bijective_of_forall_cyclotomicField`). Over `K(ζ_ℓ)` the coefficients
are trivial, and a choice of `ζ_ℓ` turns the Galois symbol into a Brauer symbol.

**Prime-to-`ℓ` closures.** A prime-to-`ℓ` closure of `K` in an algebraic closure is a field `L` all
of whose finite extensions have `ℓ`-power degree. It is algebraic over `K` with finite subextensions
of degree prime to `ℓ`, and it contains the `ℓ`-th roots of unity. By the change of field, the
Galois symbol modulo `ℓ` is bijective over `K` in degree `h` as soon as it is over such fields
(`TauCeti.galoisSymbolMod_bijective_of_forall_finrank_eq_pow`). With the change of level, the
Merkurjev–Suslin theorem for `K` and `n` reduces to these fields and to prime levels
(`TauCeti.galoisSymbolMod_two_bijective_of_forall_finrank_eq_pow`).

## Main results

* `TauCeti.galoisSymbolMod_injective_of_forall_coprime_finrank`,
  `TauCeti.galoisSymbolMod_surjective_of_forall_coprime_finrank`: descent of injectivity and of
  surjectivity along algebraic extensions whose finite subextensions have degree prime to `n`, in
  every degree `h ≥ 1`.
* `TauCeti.galoisSymbolMod_surjective_of_forall_prime`: surjectivity at the prime divisors of `n`
  implies surjectivity at `n`, in every degree `h ≥ 1`.
* `TauCeti.galoisSymbolMod_two_injective_of_forall_prime`: the same for injectivity on `K₂`.
* `TauCeti.galoisSymbolMod_two_bijective_of_forall_cyclotomicField`: the reduction to prime levels
  over cyclotomic extensions.
* `TauCeti.galoisSymbolMod_bijective_of_forall_finrank_eq_pow`: the reduction, at a prime level `p`
  and in every degree `h ≥ 1`, to fields containing a primitive `p`-th root of unity all of whose
  finite extensions have `p`-power degree.
* `TauCeti.galoisSymbolMod_two_bijective_of_forall_finrank_eq_pow`: the reduction of the
  Merkurjev–Suslin theorem at every level to such fields.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, for the
  reduction to a field containing the roots of unity by transfer, and for the passage from `ℓ` to
  `ℓ ^ r`.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), §7.5 and §8.4, for the transfer argument in all degrees and the reduction to prime levels,
  and §7.3 for the passage to fields whose finite extensions have `p`-power degree.
-/

public section

open IntermediateField Module

namespace TauCeti

open ContCohomology DiagonalTensorPower

universe u

variable {K : Type u} [Field K] {n : ℕ} (hn : IsUnit (n : K)) {h : ℕ}

/-! ### Extensions of degree prime to the level -/

section Field

variable (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **Descent of injectivity** of the Galois symbol along an algebraic extension whose finite
subextensions have degree prime to `n`. -/
theorem galoisSymbolMod_injective_of_forall_coprime_finrank (hh : h ≠ 0)
    (hL : ∀ E : IntermediateField K L, FiniteDimensional K E → n.Coprime (finrank K E))
    (H : Function.Injective
      (galoisSymbolMod (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) hh)) :
    Function.Injective (galoisSymbolMod hn hh) := by
  rw [galoisSymbolMod_injective_iff] at H ⊢
  intro x hx
  obtain ⟨y, hy⟩ := H _ (by rw [← kummerTensorBaseChange_galoisSymbol hn L x, hx, map_zero])
  obtain ⟨E, hE, z, hz⟩ := MilnorK.exists_finiteDimensional_nsmul_eq_degreeMap_algebraMap hy
  exact MilnorK.exists_nsmul_eq_of_nsmul_eq_degreeMap_algebraMap (hL E hE) hz

variable {L} in
/-- A class over `K` whose image over the algebraic extension `L` is a Galois symbol has as image a
Galois symbol over a finite subextension of `L/K` already. -/
private theorem exists_finiteDimensional_galoisSymbol_eq_kummerTensorBaseChange
    {y : continuousCohomology.{0, u, u} h (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))} {z : MilnorK.degree L h}
    (hz : galoisSymbol (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∃ w : MilnorK.degree E h,
      galoisSymbol (K := E) (n := n) (by simpa using hn.map (algebraMap K E)) h w =
        kummerTensorBaseChange K E n h h y := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  -- `z` comes from a finite subextension `E₁`, over which its Galois symbol differs from `y` by a
  -- class that vanishes over `L`, hence over a finite extension `E₂` of `E₁`
  obtain ⟨E₁, _, z₁, hz₁, hzz₁⟩ := MilnorK.exists_finiteDimensional_map_algebraMap_eq K z.property
  have hn₁ : IsUnit (n : E₁) := by simpa using hn.map (algebraMap K E₁)
  have hz' : MilnorK.degreeMap (algebraMap E₁ L) h ⟨z₁, hz₁⟩ = z :=
    Subtype.ext (by simpa using hzz₁)
  have h0 : kummerTensorBaseChange E₁ L n h h
      (galoisSymbol hn₁ h ⟨z₁, hz₁⟩ - kummerTensorBaseChange K E₁ n h h y) = 0 := by
    rw [map_sub, kummerTensorBaseChange_galoisSymbol hn₁ L, hz', hz,
      kummerTensorBaseChange_comp_apply, sub_self]
  obtain ⟨E₂, _, -, hE₂⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero h0
  refine ⟨E₂.restrictScalars K, .trans K E₁ E₂,
    MilnorK.degreeMap (algebraMap E₁ E₂) h ⟨z₁, hz₁⟩, ?_⟩
  rw [map_sub, kummerTensorBaseChange_galoisSymbol hn₁ E₂, kummerTensorBaseChange_comp_apply,
    sub_eq_zero] at hE₂
  exact hE₂

/-- **Descent of surjectivity** of the Galois symbol along an algebraic extension whose finite
subextensions have degree prime to `n`. The extension need not be separable or normal. -/
theorem galoisSymbolMod_surjective_of_forall_coprime_finrank (hh : h ≠ 0)
    (hL : ∀ E : IntermediateField K L, FiniteDimensional K E → n.Coprime (finrank K E))
    (H : Function.Surjective
      (galoisSymbolMod (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) hh)) :
    Function.Surjective (galoisSymbolMod hn hh) := by
  rw [galoisSymbolMod_surjective_iff] at H ⊢
  intro y
  obtain ⟨z, hz⟩ := H (kummerTensorBaseChange K L n h h y)
  obtain ⟨E, hE, w, hw⟩ := exists_finiteDimensional_galoisSymbol_eq_kummerTensorBaseChange hn hz
  obtain ⟨s, hs⟩ := fg_top K E
  have hl : adjoin K {b | b ∈ s.toList} = ⊤ := by simpa using hs
  have hN := galoisSymbol_towerTransfer_eq_finrank_nsmul hn hl hw
  -- `[E : K]` is prime to the exponent `n` of `Hʰ(G_K, μₙ^{⊗h})`, so `y` is a multiple of
  -- `[E : K] • y`
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime <| (hL E hE).symm.of_dvd_right <|
    addOrderOf_dvd_of_nsmul_eq_zero (nsmul_kummerTensor_eq_zero hh h y)
  exact ⟨m • MilnorK.towerTransfer hl h w, by rw [map_nsmul, hN, hm]⟩

end Field

/-! ### Reduction to prime levels -/

section Level

/-- **Surjectivity of the Galois symbol at levels `a` and `b` implies surjectivity at level `ab`**,
in every degree `h ≥ 1`. -/
theorem galoisSymbol_mul_surjective (hh : h ≠ 0) {a b : ℕ} (ha : IsUnit (a : K))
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
    exact fun y ↦ ⟨0, by rw [map_zero, ← one_smul ℕ y, nsmul_kummerTensor_eq_zero hh]⟩
  | prime_mul p a hp ih =>
    have hp' : IsUnit (p : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_right p a)) hn
    have ha : IsUnit (a : K) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_mul_left a p)) hn
    exact galoisSymbol_mul_surjective hh hp' ha hn (H p hp' hp (Nat.dvd_mul_right p a))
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
    exact galoisSymbolMod_two_natCast_pow_injective hp' (H p hp' hp (dvd_pow_self p hr.ne')) r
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
  -- the degree of `K(ζ_p)` divides `p - 1`
  have hL (E : IntermediateField K L) (_ : FiniteDimensional K E) : p.Coprime (finrank K E) :=
    (hp'.coprime_iff_not_dvd.2 (IsCyclotomicExtension.not_dvd_finrank K hp'.one_lt L)).of_dvd_right
      (finrank_mul_finrank K E L ▸ Nat.dvd_mul_right _ _)
  have HL := H p (by simpa using hp.map (algebraMap K L)) hp' hpn
  exact ⟨galoisSymbolMod_injective_of_forall_coprime_finrank hp L two_ne_zero hL HL.1,
    galoisSymbolMod_surjective_of_forall_coprime_finrank hp L two_ne_zero hL HL.2⟩

end Level

/-! ### Reduction to fields whose finite extensions have prime power degree -/

section PrimeToClosure

/-- **Reduction to fields whose finite extensions have `p`-power degree**, at a prime level `p` and
in every degree `h ≥ 1`. The Galois symbol `K_hᴹ(K)/p → Hʰ(G_K, μₚ^{⊗h})` is bijective if it is
bijective over every algebraic extension `L` of `K` that contains a primitive `p`-th root of unity
and all of whose finite extensions have `p`-power degree. -/
theorem galoisSymbolMod_bijective_of_forall_finrank_eq_pow {p : ℕ} (hp : IsUnit (p : K))
    (hp' : p.Prime) (hh : h ≠ 0)
    (H : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (hpL : IsUnit (p : L)),
      (∃ ζ : L, IsPrimitiveRoot ζ p) →
      (∀ (M : Type u) [Field M] [Algebra L M] [FiniteDimensional L M],
        ∃ k, finrank L M = p ^ k) →
      Function.Bijective (galoisSymbolMod hpL hh)) :
    Function.Bijective (galoisSymbolMod hp hh) := by
  obtain ⟨L, hL⟩ := exists_maximal_isPExtension {p}ᶜ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic K L := hL.prop.isAlgebraic
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨by simpa using (hp.map (algebraMap K (AlgebraicClosure K))).ne_zero⟩
  have hcop (E : IntermediateField K L) (_ : FiniteDimensional K E) : p.Coprime (finrank K E) :=
    hp'.coprime_iff_not_dvd.2
      ((isPNumber_compl_singleton_iff hp').1 (hL.prop.isPNumber_finrank E)).2
  have HL := H L (by simpa using hp.map (algebraMap K L))
    (exists_isPrimitiveRoot_of_maximal_isPExtension hL le_rfl)
    fun M _ _ _ ↦ exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure hL M
  exact ⟨galoisSymbolMod_injective_of_forall_coprime_finrank hp L hh hcop HL.1,
    galoisSymbolMod_surjective_of_forall_coprime_finrank hp L hh hcop HL.2⟩

/-- **Reduction of the Merkurjev–Suslin theorem to fields whose finite extensions have prime power
degree.** The Galois symbol `K₂(K)/n → H²(G_K, μₙ^{⊗2})` is bijective if, for every prime `p`
dividing `n`, the Galois symbol modulo `p` is bijective over every algebraic extension `L` of `K`
that contains a primitive `p`-th root of unity and all of whose finite extensions have `p`-power
degree. -/
theorem galoisSymbolMod_two_bijective_of_forall_finrank_eq_pow
    (H : ∀ p : ℕ, p.Prime → p ∣ n → ∀ (L : Type u) [Field L] [Algebra K L]
      [Algebra.IsAlgebraic K L] (hpL : IsUnit (p : L)), (∃ ζ : L, IsPrimitiveRoot ζ p) →
      (∀ (M : Type u) [Field M] [Algebra L M] [FiniteDimensional L M],
        ∃ k, finrank L M = p ^ k) →
      Function.Bijective (galoisSymbolMod hpL (h := 2) two_ne_zero)) :
    Function.Bijective (galoisSymbolMod hn (h := 2) two_ne_zero) :=
  galoisSymbolMod_two_bijective_of_forall_prime hn fun p hp hp' hpn ↦
    galoisSymbolMod_bijective_of_forall_finrank_eq_pow hp hp' two_ne_zero (H p hp' hpn)

end PrimeToClosure

end TauCeti
