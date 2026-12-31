/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.Redei.MinimalRamification
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Rat
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.NumberTheory.Redei.Existence

/-!
# Decompositions of the second kind

Let `D = d₁ d₂` be a product of two fundamental discriminants different from `1`. The decomposition
is *of the second kind* (`TauCeti.IsSecondKind`) when every prime dividing `d₁` splits in `ℚ(√d₂)`
and every prime dividing `d₂` splits in `ℚ(√d₁)`. Rédei and Reichardt used these decompositions to
describe the unramified cyclic quartic extensions of `ℚ(√D)`. This file proves the corresponding
statement for conic fields: `d₁` is of the second kind exactly when some conic field
`F = ℚ(√a, √b, √(x + y √a))`, for `a` and `b` the squarefree parts of `d₁` and `d₂`, is unramified
over `ℚ(√D)` at every prime.

If `d₁` is of the second kind, then `d₂` is a square in `ℚ_p` for `p ∣ d₁`, and `d₁` is a square in
`ℚ_p` for `p ∣ d₂`; at the other primes `a` and `b` are units, both `1` modulo `4` when `p = 2`. So
the conic of `(a, b)` has a point over every `ℚ_p`, hence a rational point, and a minimally ramified
field for `(a, b)` is unramified over `ℚ(√D)`.

Stevenhagen derives the converse from class field theory. The proof here uses inertia groups. Let
`F` be unramified over `ℚ(√(ab))` at a prime `p ∣ d₁`. An inertia group `I` above `p` has order at
most two, so it is central in the decomposition group. Since `p` ramifies in `ℚ(√a)`, some `σ ∈ I`
negates `√a`; it fixes `√b`, as only the identity in `I` fixes `√(ab)`. If `p` did not split in
`ℚ(√b)`, some element of the decomposition group would fix `√a` and negate `√b`, and such an element
does not commute with `σ`.

## Main definitions

* `TauCeti.IsSecondKind D d₁`: the decomposition `D = d₁ · (D / d₁)` is of the second kind.

## Main results

* `TauCeti.isSecondKind_mul_iff`: the condition in terms of the two factors, in symmetric form.
* `TauCeti.IsSecondKind.div`: `D / d₁` is of the second kind when `d₁` is.
* `TauCeti.IsSecondKind.isCoprime`, `TauCeti.IsSecondKind.isFundamentalDiscr_self`: the two factors
  are coprime, and `D` is a fundamental discriminant.
* `TauCeti.conicSymbol_eq_one_of_forall_kroneckerSym_eq_one`: the conic of `(a, b)` has a
  rational point when the primes dividing one of the two discriminants split in the other field.
* `TauCeti.IsConicFieldOf.kroneckerSym_fundamentalDiscriminant_eq_one`: if a conic field of `(a, b)`
  is unramified over `ℚ(√(ab))` at a prime `p` that ramifies in `ℚ(√a)`, then `p` splits in
  `ℚ(√b)`.
* `TauCeti.IsSecondKind.isUnramifiedOverQuadAt`: for `d₁` of the second kind, every minimally
  ramified field for the squarefree parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every
  prime.
* `TauCeti.isSecondKind_iff_exists_isConicFieldOf`: `d₁` is of the second kind exactly when some
  conic field for the squarefree parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every
  prime.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 4.2 and Corollary 7.4;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
* L. Rédei, H. Reichardt, *Die Anzahl der durch vier teilbaren Invarianten der Klassengruppe eines
  beliebigen quadratischen Zahlkörpers*, J. Reine Angew. Math. 170 (1934), 69–74.
-/

public section

open IntermediateField NumberField
open TauCeti.Multiquadratic
open scoped Pointwise

namespace TauCeti

/-! ### The definition -/

section Definition

variable {D d₁ d₂ : ℤ}

/-- The decomposition `D = d₁ · (D / d₁)` is *of the second kind*: `d₁` and `D / d₁` are fundamental
discriminants, `d₁` is neither `1` nor `D`, every prime dividing `d₁` splits in `ℚ(√(D / d₁))`, and
every prime dividing `D / d₁` splits in `ℚ(√d₁)`.

A prime `p` splits in the quadratic field of a fundamental discriminant `e` when the Kronecker
symbol `(e / p)` is `1`. For odd `p` this says that `e` is a nonzero square modulo `p`, and for
`p = 2` that `e ≡ 1 mod 8`. -/
structure IsSecondKind (D d₁ : ℤ) : Prop where
  /-- `d₁` divides `D`. -/
  dvd : d₁ ∣ D
  /-- `d₁` is a fundamental discriminant. -/
  isFundamentalDiscr : d₁.IsFundamentalDiscr
  /-- `D / d₁` is a fundamental discriminant. -/
  isFundamentalDiscr_div : (D / d₁).IsFundamentalDiscr
  /-- `d₁` is not `1`. -/
  ne_one : d₁ ≠ 1
  /-- `d₁` is not `D`. -/
  ne_self : d₁ ≠ D
  /-- Every prime dividing `d₁` splits in `ℚ(√(D / d₁))`. -/
  kroneckerSym_div_eq_one (p : ℕ) : p.Prime → (p : ℤ) ∣ d₁ → kroneckerSym (D / d₁) p = 1
  /-- Every prime dividing `D / d₁` splits in `ℚ(√d₁)`. -/
  kroneckerSym_eq_one (p : ℕ) : p.Prime → (p : ℤ) ∣ D / d₁ → kroneckerSym d₁ p = 1

/-- **The second kind in terms of the two factors.** The decomposition of `d₁ d₂` given by `d₁` is
of the second kind exactly when `d₁` and `d₂` are fundamental discriminants different from `1` such
that every prime dividing one of them splits in the quadratic field of the other. -/
theorem isSecondKind_mul_iff : IsSecondKind (d₁ * d₂) d₁ ↔
    d₁.IsFundamentalDiscr ∧ d₂.IsFundamentalDiscr ∧ d₁ ≠ 1 ∧ d₂ ≠ 1 ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ d₁ → kroneckerSym d₂ p = 1) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d₂ → kroneckerSym d₁ p = 1 := by
  constructor
  · rintro ⟨-, h1, h2, h3, h4, h5, h6⟩
    rw [Int.mul_ediv_cancel_left _ h1.ne_zero] at h2 h5 h6
    exact ⟨h1, h2, h3, fun h ↦ h4 (by rw [h, mul_one]), h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hdiv : d₁ * d₂ / d₁ = d₂ := Int.mul_ediv_cancel_left _ h1.ne_zero
    exact ⟨dvd_mul_right _ _, h1, by rwa [hdiv], h3,
      fun h ↦ h4 (mul_left_cancel₀ h1.ne_zero (by rw [← h, mul_one])), by rwa [hdiv],
      by rwa [hdiv]⟩

namespace IsSecondKind

/-- **Symmetry.** If `d₁` is of the second kind, then so is the complementary factor `D / d₁`. -/
theorem div (h : IsSecondKind D d₁) : IsSecondKind D (D / d₁) := by
  obtain ⟨d₂, rfl⟩ := h.dvd
  rw [Int.mul_ediv_cancel_left _ h.isFundamentalDiscr.ne_zero]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isSecondKind_mul_iff.mp h
  rw [mul_comm]
  exact isSecondKind_mul_iff.mpr ⟨h2, h1, h4, h3, h6, h5⟩

/-- The two factors of a decomposition of the second kind are coprime. -/
theorem isCoprime (h : IsSecondKind D d₁) : IsCoprime d₁ (D / d₁) :=
  h.isFundamentalDiscr_div.isCoprime_of_forall_prime_dvd_fundamentalDiscriminantChar_ne_zero
    fun p hp hpd ↦ by
      have := fundamentalDiscriminantChar_intCast h.isFundamentalDiscr_div p
      rw [Int.cast_natCast, h.kroneckerSym_div_eq_one p hp hpd] at this
      rw [this]
      exact one_ne_zero

/-- An integer with a decomposition of the second kind is a fundamental discriminant. -/
theorem isFundamentalDiscr_self (h : IsSecondKind D d₁) : D.IsFundamentalDiscr := by
  have := h.isFundamentalDiscr.mul h.isFundamentalDiscr_div h.isCoprime
  rwa [Int.mul_ediv_cancel' h.dvd] at this

/-- If `d₁` is even and of the second kind, then `D / d₁ ≡ 1 mod 8`. -/
theorem div_emod_eight_eq_one (h : IsSecondKind D d₁) (h2 : 2 ∣ d₁) : D / d₁ % 8 = 1 := by
  rw [← fundamentalDiscriminantChar_two_eq_one_iff h.isFundamentalDiscr_div]
  have := fundamentalDiscriminantChar_intCast h.isFundamentalDiscr_div 2
  rw [Int.cast_ofNat] at this
  rw [this]
  exact_mod_cast h.kroneckerSym_div_eq_one 2 Nat.prime_two h2

end IsSecondKind

end Definition

/-! ### From splitting primes to unramified conic fields -/

section Forward

variable {a b : ℤ} {p : ℕ}

/-- If `2` splits in `ℚ(√b)`, then `b ≡ 1 mod 8`. -/
private theorem emod_eight_eq_one_of_kroneckerSym_two_eq_one
    (h : kroneckerSym (fundamentalDiscriminant b) 2 = 1) : b % 8 = 1 := by
  rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight] at h
  rw [fundamentalDiscriminant_def] at h
  split_ifs at h <;> omega

/-- If `p` splits in `ℚ(√b)`, then `b` is a nonzero square in `ℚ_p`. -/
private theorem ne_zero_and_isSquare_padic_of_kroneckerSym_eq_one [hp : Fact p.Prime]
    (h : kroneckerSym (fundamentalDiscriminant b) p = 1) :
    (b : ℚ_[p]) ≠ 0 ∧ IsSquare (b : ℚ_[p]) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hb8 := emod_eight_eq_one_of_kroneckerSym_two_eq_one h
    refine ⟨Int.cast_ne_zero.mpr (by omega), ?_⟩
    have hsq : IsSquare (b : ℤ_[2]) := PadicInt.isSquare_of_toZModPow_three_eq_one (by
      rw [map_intCast]
      simpa using (ZMod.intCast_eq_intCast_iff' b 1 8).mpr (by omega))
    simpa using hsq.map (algebraMap ℤ_[2] ℚ_[2])
  · rw [kroneckerSym_eq_legendreSym _ _ hp2, legendreSym_fundamentalDiscriminant b hp2] at h
    have hpb : ¬(p : ℤ) ∣ b := fun hpb ↦ by
      rw [(legendreSym.eq_zero_iff _ _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpb)] at h
      exact zero_ne_one h
    exact ⟨Int.cast_ne_zero.mpr fun h0 ↦ hpb (h0 ▸ dvd_zero _),
      (Padic.isSquare_intCast_iff_legendreSym_eq_one hp2 hpb).mpr h⟩

/-- Over a field, the conic `r x² + s y² = 1` has a point when `s` is a nonzero square. -/
private theorem conicSymbol_eq_one_of_isSquare_right {K : Type*} [Field K] {r s : K}
    (hs : s ≠ 0 ∧ IsSquare s) : conicSymbol K r s = 1 := by
  obtain ⟨hs0, w, rfl⟩ := hs
  have hw : w ≠ 0 := left_ne_zero_of_mul hs0
  exact (conicSymbol_eq_one_iff _ _).mpr ⟨0, w⁻¹, by field_simp; ring⟩

/-- At a prime that ramifies in neither `ℚ(√a)` nor `ℚ(√b)`, the conic of `(a, b)` has a point. -/
private theorem conicSymbol_padic_eq_one_of_not_dvd [hp : Fact p.Prime]
    (hpa : ¬(p : ℤ) ∣ fundamentalDiscriminant a) (hpb : ¬(p : ℤ) ∣ fundamentalDiscriminant b) :
    conicSymbol ℚ_[p] (a : ℚ_[p]) b = 1 := by
  have hpa' : ¬(p : ℤ) ∣ a := fun h ↦ hpa (h.trans (dvd_fundamentalDiscriminant a))
  have hpb' : ¬(p : ℤ) ∣ b := fun h ↦ hpb (h.trans (dvd_fundamentalDiscriminant b))
  have ha0 : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hpa' (h ▸ dvd_zero _)
  have hb0 : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hpb' (h ▸ dvd_zero _)
  have hconic := conicSymbol_eq_hilbertSymbol two_ne_zero (Units.mk0 _ ha0) (Units.mk0 _ hb0)
  rw [Units.val_mk0, Units.val_mk0] at hconic
  rw [hconic]
  rcases eq_or_ne p 2 with rfl | hp2
  · -- Both are `1` modulo `4`, so Serre's formula has an even exponent.
    have ha4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp hpa
    have hb4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp hpb
    rw [hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := 0) (β := 0) (m := a) (n := b)
      (Int.odd_iff.mpr (by omega)) (Int.odd_iff.mpr (by omega)) (by simp) (by simp)]
    have hk : (a - 1) / 2 = 2 * ((a - 1) / 4) := by omega
    simp [hk, show (2 : ZMod 2) = 0 from rfl]
  · exact Padic.hilbertSymbol_intCast_intCast_eq_one hp2 hpa' hpb'

/-- **Solubility.** Let `a` and `b` be integers such that every prime dividing the discriminant of
one of the fields `ℚ(√a)`, `ℚ(√b)` splits in the other. Then the conic `a x² + b y² = 1` has a
rational point. Here the discriminants are given by `TauCeti.Multiquadratic.fundamentalDiscriminant`
and splitting by the Kronecker symbol; for squarefree `a` and `b` they have their usual meaning. -/
theorem conicSymbol_eq_one_of_forall_kroneckerSym_eq_one
    (hab : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant a →
      kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant b →
      kroneckerSym (fundamentalDiscriminant a) p = 1) : conicSymbol ℚ (a : ℚ) b = 1 := by
  rw [conicSymbol_rat_eq_one_iff_forall_padic]
  intro p hp
  rw [Rat.cast_intCast, Rat.cast_intCast]
  by_cases hpa : (p : ℤ) ∣ fundamentalDiscriminant a
  · exact conicSymbol_eq_one_of_isSquare_right
      (ne_zero_and_isSquare_padic_of_kroneckerSym_eq_one (hab p hp.out hpa))
  by_cases hpb : (p : ℤ) ∣ fundamentalDiscriminant b
  · rw [conicSymbol_comm]
    exact conicSymbol_eq_one_of_isSquare_right
      (ne_zero_and_isSquare_padic_of_kroneckerSym_eq_one (hba p hp.out hpb))
  · exact conicSymbol_padic_eq_one_of_not_dvd hpa hpb

/-- **Minimally ramified fields that are unramified.** Let `a` and `b` be integers such that every
prime dividing the discriminant of one of the fields `ℚ(√a)`, `ℚ(√b)` splits in the other, in the
sense of `TauCeti.conicSymbol_eq_one_of_forall_kroneckerSym_eq_one`. Then a minimally ramified field
for `(a, b)` is unramified over `ℚ(√(ab))` at every prime. -/
theorem IsMinRamified.isUnramifiedOverQuadAt_of_forall_kroneckerSym_eq_one {F : Type*} [Field F]
    [Algebra ℚ F] (h : IsMinRamified a b F)
    (hab : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant a →
      kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant b →
      kroneckerSym (fundamentalDiscriminant a) p = 1) (p : ℕ) [hp : Fact p.Prime] :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  obtain ⟨x, y, z, h⟩ := isMinRamified_iff.mp h
  rcases eq_or_ne p 2 with rfl | hp2
  · refine h.isUnramifiedOverQuadAt_two ?_
    by_cases h2a : (2 : ℤ) ∣ fundamentalDiscriminant a
    · exact .inr (.inr (emod_eight_eq_one_of_kroneckerSym_two_eq_one (hab 2 hp.out h2a)))
    by_cases h2b : (2 : ℤ) ∣ fundamentalDiscriminant b
    · exact .inr (.inl (emod_eight_eq_one_of_kroneckerSym_two_eq_one (hba 2 hp.out h2b)))
    · exact .inl ⟨(two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp h2a,
        (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp h2b⟩
  · refine h.isUnramifiedOverQuadAt_of_ne_two p hp2 fun ⟨hpa, hpb⟩ ↦ ?_
    have h0 : kroneckerSym (fundamentalDiscriminant b) p = 0 := kroneckerSym_eq_zero_iff.mpr
      fun h1 ↦ hp.out.ne_one <| Nat.dvd_one.mp <| h1 ▸ Int.natCast_dvd_natCast.mp
        (Int.dvd_coe_gcd (hpb.trans (dvd_fundamentalDiscriminant b)) dvd_rfl)
    rw [hab p hp.out (hpa.trans (dvd_fundamentalDiscriminant a))] at h0
    exact one_ne_zero h0

end Forward

/-! ### From unramified conic fields to splitting primes -/

section Converse

variable {F : Type*} [Field F] {a b : ℤ} {p : ℕ}

/-- **Frobenius elements on `√b`.** At a prime `p` that is unramified in `ℚ(√b)`, a Frobenius
element fixes `√b` exactly when `p` splits in `ℚ(√b)`. -/
private theorem isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym [NumberField F]
    [hp : Fact p.Prime]
    (hpb : ¬(p : ℤ) ∣ fundamentalDiscriminant b) {sb : F} (hsb : sb ^ 2 = algebraMap ℤ F b)
    (Q : Ideal (𝓞 F)) [Q.LiesOver (Ideal.span {(p : ℤ)})] {φ : F ≃ₐ[ℚ] F}
    (hφ : IsArithFrobAt ℤ φ Q) :
    φ sb = sb ↔ kroneckerSym (fundamentalDiscriminant b) p = 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hb4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp hpb
    have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa
    rw [isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hsb hb4 Q hφ,
      fundamentalDiscriminant_of_mod_four_eq_one hb4, Nat.cast_ofNat, kroneckerSym_two_right,
      ZMod.χ₈_int_eq_if_mod_eight]
    split_ifs <;> simp <;> omega
  · have hpb' : ¬(p : ℤ) ∣ b := fun h ↦ hpb (h.trans (dvd_fundamentalDiscriminant b))
    rw [isArithFrobAt_apply_sqrt_eq_self_iff hp2 hpb' hsb Q hφ, kroneckerSym_eq_legendreSym _ _ hp2,
      legendreSym_fundamentalDiscriminant b hp2]

/-- **Unramified conic fields force splitting.** Let `a` and `b` be squarefree and let `F` be a
conic field of `(a, b)`, at any point. If `F` is unramified over `ℚ(√(ab))` at a prime `p` that
ramifies in `ℚ(√a)`, then `p` splits in `ℚ(√b)`. -/
theorem IsConicFieldOf.kroneckerSym_fundamentalDiscriminant_eq_one [CharZero F] {x y z : ℚ}
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b)
    [hp : Fact p.Prime] (hpa : (p : ℤ) ∣ fundamentalDiscriminant a)
    (hur : IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p) :
    kroneckerSym (fundamentalDiscriminant b) p = 1 := by
  have : NumberField F := { to_finiteDimensional := h.finiteDimensional }
  have := h.isGalois
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne_zero
  obtain ⟨-, -, sa, sb, -, hsa, hsb, -⟩ := isConicFieldOf_iff.mp h
  have hsa' : sa ^ 2 = algebraMap ℤ F a := by simpa using hsa
  have hsb' : sb ^ 2 = algebraMap ℤ F b := by simpa using hsb
  have hne {s : F} {c : ℚ} (hc : c ≠ 0) (hs : s ^ 2 = algebraMap ℚ F c) : s ≠ -s :=
    self_ne_neg.mpr (pow_ne_zero_iff two_ne_zero |>.mp (hs ▸ (_root_.map_ne_zero _).mpr hc))
  obtain ⟨Q, _, -, _⟩ := NumberField.exists_prime_ne_zero_liesOver (K := F) p hp.out
  -- A rational multiple `s` of `√a √b` is a square root of the squarefree part of `ab`.
  have hsq := Rat.squarefree_squarefreePart (mul_ne_zero ha0 hb0)
  obtain ⟨c, hc, hab⟩ := Rat.exists_eq_squarefreePart_mul_sq (mul_ne_zero ha0 hb0)
  have hs := sq_algebraMap_inv_mul_eq_of_eq_mul_sq (x := sa * sb) hc hab
    (by rw [mul_pow, hsa, hsb, map_mul])
  -- So an inertia element is trivial if it fixes or negates both `√a` and `√b`.
  have hone {τ : F ≃ₐ[ℚ] F} (hτ : τ ∈ Q.inertia (F ≃ₐ[ℚ] F)) (h1 : τ (sa * sb) = sa * sb) :
      τ = 1 :=
    (isUnramifiedOverQuadAt_iff_forall_mem_inertia hsq hs Q).mp hur τ hτ
      (by rw [map_mul, τ.commutes, h1])
  obtain ⟨σ, hσ, hσa⟩ := NumberField.exists_mem_inertia_apply_eq_neg hsa
    ((mem_ramifiedPrimes_adjoin_iff_dvd_fundamentalDiscriminant ha hsa' hp.out).mpr hpa) Q
  have hσb : σ sb = sb := (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq σ hsb).resolve_right fun hσb ↦
    hne ha0 hsa (by rw [← hσa, hone hσ (by rw [map_mul, hσa, hσb, neg_mul_neg]),
      AlgEquiv.one_apply])
  -- The prime `p` is unramified in `ℚ(√b)`.
  have hpb : ¬(p : ℤ) ∣ fundamentalDiscriminant b := fun hpb ↦ by
    obtain ⟨τ, hτ, hτb⟩ := NumberField.exists_mem_inertia_apply_eq_neg hsb
      ((mem_ramifiedPrimes_adjoin_iff_dvd_fundamentalDiscriminant hb hsb' hp.out).mpr hpb) Q
    rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq τ hsa with hτa | hτa
    · have h1 := hone (mul_mem hσ hτ) (by simp [hσa, hσb, hτa, hτb])
      exact hne ha0 hsa (by simpa [hσa, hτa] using (DFunLike.congr_fun h1 sa).symm)
    · exact hne hb0 hsb (by rw [← hτb, hone hτ (by rw [map_mul, hτa, hτb, neg_mul_neg]),
        AlgEquiv.one_apply])
  -- A Frobenius element that negates `√b` gives a decomposition element that also fixes `√a`.
  obtain ⟨φ, hφ⟩ := exists_isArithFrobAt_int_of_liesOver (p := p) Q
  rw [← isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym hpb hsb' Q hφ]
  refine (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq φ hsb).resolve_right fun hφb ↦ ?_
  obtain ⟨ψ, hψ, hψa, hψb⟩ : ∃ ψ ∈ MulAction.stabilizer (F ≃ₐ[ℚ] F) Q, ψ sa = sa ∧ ψ sb = -sb := by
    rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq φ hsa with hφa | hφa
    · exact ⟨φ, hφ.mem_stabilizer, hφa, hφb⟩
    · exact ⟨φ * σ, mul_mem hφ.mem_stabilizer (Ideal.inertia_le_stabilizer Q hσ),
        by simp [hσa, hφa], by simp [hσb, hφb]⟩
  exact h.not_commute ha0 hb0 hsa hsb hσa hψa hψb (hur.commute_of_mem_inertia Q hσ hψ)

end Converse

/-! ### The second kind and unramified conic fields -/

section Main

variable {D d₁ : ℤ}

/-- The squarefree part of `D` in terms of those of the two factors `d₁` and `D / d₁`. -/
private theorem squarefreePart_eq_of_dvd (hd : d₁ ∣ D) :
    (D : ℚ).squarefreePart = (((d₁ : ℚ).squarefreePart : ℚ) *
      (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ)).squarefreePart := by
  conv_lhs => rw [← Int.mul_ediv_cancel' hd, Int.cast_mul, Rat.squarefreePart_mul]
  rw [Int.cast_mul]

namespace IsSecondKind

/-- **Solubility for decompositions of the second kind.** If `d₁` is of the second kind, then the
conic of the squarefree parts of `d₁` and `D / d₁` has a rational point. The converse fails: see
the example of `D = -820`, `d₁ = -4` below. -/
theorem conicSymbol_eq_one (h : IsSecondKind D d₁) :
    conicSymbol ℚ ((d₁ : ℚ).squarefreePart : ℚ) (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ) = 1 := by
  have h1 := h.isFundamentalDiscr
  have h2 := h.isFundamentalDiscr_div
  refine conicSymbol_eq_one_of_forall_kroneckerSym_eq_one ?_ ?_ <;>
  rw [h1.fundamentalDiscriminant_squarefreePart, h2.fundamentalDiscriminant_squarefreePart]
  exacts [h.kroneckerSym_div_eq_one, h.kroneckerSym_eq_one]

/-- **Unramified fields for decompositions of the second kind.** If `d₁` is of the second kind, then
every minimally ramified field for the squarefree parts of `d₁` and `D / d₁` is unramified over
`ℚ(√D)` at every prime. -/
theorem isUnramifiedOverQuadAt (h : IsSecondKind D d₁) {F : Type*} [Field F] [Algebra ℚ F]
    (hF : IsMinRamified (d₁ : ℚ).squarefreePart ((D / d₁ : ℤ) : ℚ).squarefreePart F) (p : ℕ)
    [Fact p.Prime] : IsUnramifiedOverQuadAt (D : ℚ).squarefreePart F p := by
  rw [squarefreePart_eq_of_dvd h.dvd]
  refine hF.isUnramifiedOverQuadAt_of_forall_kroneckerSym_eq_one ?_ ?_ p <;>
  rw [h.isFundamentalDiscr.fundamentalDiscriminant_squarefreePart,
    h.isFundamentalDiscr_div.fundamentalDiscriminant_squarefreePart]
  exacts [h.kroneckerSym_div_eq_one, h.kroneckerSym_eq_one]

/-- If `d₁` is of the second kind, then there is a minimally ramified field for the squarefree parts
of `d₁` and `D / d₁`. -/
theorem exists_isMinRamified (h : IsSecondKind D d₁) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      IsMinRamified (d₁ : ℚ).squarefreePart ((D / d₁ : ℤ) : ℚ).squarefreePart F := by
  have h1 := h.isFundamentalDiscr
  have h2 := h.isFundamentalDiscr_div
  exact (Squarefree.exists_isMinRamified_iff
    (Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h1.ne_zero))
    (Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h2.ne_zero))
    (h1.squarefreePart_eq_one_iff.not.mpr h.ne_one)
    (h2.squarefreePart_eq_one_iff.not.mpr h.div.ne_one)).mpr h.conicSymbol_eq_one

end IsSecondKind

/-- **Unramified conic fields come from the second kind.** Let `d₁ ∉ {1, D}` be a divisor of `D`
such that `d₁` and `D / d₁` are fundamental discriminants. If some conic field of the squarefree
parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every prime, then `d₁` is of the second
kind. -/
theorem IsConicFieldOf.isSecondKind {F : Type*} [Field F] [CharZero F] {x y z : ℚ}
    (h : IsConicFieldOf ((d₁ : ℚ).squarefreePart : ℚ) (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ)
      x y z F) (hd : d₁ ∣ D) (h1 : d₁.IsFundamentalDiscr) (h2 : (D / d₁).IsFundamentalDiscr)
    (hd1 : d₁ ≠ 1) (hdD : d₁ ≠ D)
    (hur : ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt (D : ℚ).squarefreePart F p) :
    IsSecondKind D d₁ := by
  have hsq1 := Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h1.ne_zero : (d₁ : ℚ) ≠ 0)
  have hsq2 := Rat.squarefree_squarefreePart
    (Int.cast_ne_zero.mpr h2.ne_zero : ((D / d₁ : ℤ) : ℚ) ≠ 0)
  have hd2 : D / d₁ ≠ 1 := fun h ↦ hdD (by simpa [h] using Int.mul_ediv_cancel' hd)
  have hns1 : ¬IsSquare ((d₁ : ℚ).squarefreePart : ℚ) := by
    rwa [hsq1.isSquare_intCast_rat_iff_eq_one, h1.squarefreePart_eq_one_iff]
  have hns2 : ¬IsSquare (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ) := by
    rwa [hsq2.isSquare_intCast_rat_iff_eq_one, h2.squarefreePart_eq_one_iff]
  rw [squarefreePart_eq_of_dvd hd] at hur
  refine ⟨hd, h1, h2, hd1, hdD, fun p hp hpd ↦ ?_, fun p hp hpd ↦ ?_⟩ <;>
  have : Fact p.Prime := ⟨hp⟩
  · rw [← h2.fundamentalDiscriminant_squarefreePart]
    exact h.kroneckerSym_fundamentalDiscriminant_eq_one hsq1 hsq2
      (by rwa [h1.fundamentalDiscriminant_squarefreePart]) (hur p)
  · rw [← h1.fundamentalDiscriminant_squarefreePart]
    exact (h.swap hns1 hns2).kroneckerSym_fundamentalDiscriminant_eq_one hsq2 hsq1
      (by rwa [h2.fundamentalDiscriminant_squarefreePart]) (by rw [mul_comm]; exact hur p)

/-- **The second kind and unramified conic fields.** Let `d₁ ∉ {1, D}` be a divisor of `D` such that
`d₁` and `D / d₁` are fundamental discriminants. Then `d₁` is of the second kind exactly when some
conic field of the squarefree parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every
prime. -/
theorem isSecondKind_iff_exists_isConicFieldOf (hd : d₁ ∣ D) (h1 : d₁.IsFundamentalDiscr)
    (h2 : (D / d₁).IsFundamentalDiscr) (hd1 : d₁ ≠ 1) (hdD : d₁ ≠ D) :
    IsSecondKind D d₁ ↔ ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x y z : ℚ),
      IsConicFieldOf ((d₁ : ℚ).squarefreePart : ℚ) (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ)
        x y z F ∧
      ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt (D : ℚ).squarefreePart F p := by
  constructor
  · intro h
    obtain ⟨F, _, _, hF⟩ := h.exists_isMinRamified
    obtain ⟨x, y, z, hxyz⟩ := isMinRamified_iff.mp hF
    exact ⟨F, _, ‹_›, x, y, z, hxyz.isConicFieldOf, h.isUnramifiedOverQuadAt hF⟩
  · rintro ⟨F, _, _, x, y, z, hF, hur⟩
    exact hF.isSecondKind hd h1 h2 hd1 hdD hur

end Main

/-! ### Examples -/

/-- The decomposition `-820 = -20 · 41` is of the second kind: `41 ≡ 1 mod 8`, `41 ≡ 1 mod 5` and
`-20 ≡ 12² mod 41`. -/
example : IsSecondKind (-820) (-20) := by
  rw [show (-820 : ℤ) = -20 * 41 by norm_num, isSecondKind_mul_iff]
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, fun p hp hpd ↦ ?_,
    fun p hp hpd ↦ ?_⟩
  · have hmem : p ∈ Nat.primeFactors 20 := Nat.mem_primeFactors.mpr
      ⟨hp, by simpa using Int.natCast_dvd.mp hpd, by decide⟩
    rw [show Nat.primeFactors 20 = {2, 5} by decide +kernel, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [Nat.cast_ofNat, kroneckerSym_two_right]
      decide
    · rw [kroneckerSym_eq_jacobiSym _ (by decide)]
      norm_num
  · obtain rfl : p = 41 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (by simpa using Int.natCast_dvd.mp hpd)
    rw [kroneckerSym_eq_jacobiSym _ (by decide)]
    norm_num

/-- The decomposition `-820 = -4 · 205` is not of the second kind, as `205 ≡ 5 mod 8`. The conic of
the squarefree parts `-1` and `205` nevertheless has a rational point. -/
example : ¬IsSecondKind (-820) (-4) ∧ conicSymbol ℚ (-1) 205 = 1 :=
  ⟨fun h ↦ absurd (h.div_emod_eight_eq_one (by decide)) (by decide),
    (conicSymbol_eq_one_iff _ _).mpr ⟨3 / 14, 1 / 14, by norm_num⟩⟩

end TauCeti
