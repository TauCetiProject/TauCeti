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
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LocalSquareClass
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rational
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Rat
import TauCeti.NumberTheory.Redei.Existence

/-!
# Decompositions of the second kind

Let `D = d₁ d₂` be a product of two fundamental discriminants different from `1`. The decomposition
is *of the second kind* (`Int.IsSecondKind`) when every prime dividing `d₁` splits in `ℚ(√d₂)`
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
does not commute with `σ`. This argument is
`TauCeti.IsConicFieldOf.kroneckerSym_fundamentalDiscriminant_eq_one`.

## Main definitions

* `Int.IsSecondKind D d₁`: the decomposition `D = d₁ · (D / d₁)` is of the second kind.

## Main results

* `Int.isSecondKind_mul_iff`: the condition in terms of the two factors, in symmetric form.
* `Int.IsSecondKind.div`: `D / d₁` is of the second kind when `d₁` is.
* `Int.IsSecondKind.isCoprime`, `Int.IsSecondKind.isFundamentalDiscr_self`: the two factors
  are coprime, and `D` is a fundamental discriminant.
* `TauCeti.conicSymbol_eq_one_of_forall_kroneckerSym_eq_one`: the conic of `(a, b)` has a
  rational point when the primes dividing one of the two discriminants split in the other field.
* `Int.IsSecondKind.isUnramifiedOverQuadAt`: for `d₁` of the second kind, every minimally
  ramified field for the squarefree parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every
  prime.
* `Dvd.dvd.isSecondKind_iff_exists_isConicFieldOf`: `d₁` is of the second kind exactly when some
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

open TauCeti TauCeti.Multiquadratic

namespace Int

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

end Int

namespace TauCeti

/-! ### From splitting primes to unramified conic fields -/

section Forward

variable {a b : ℤ}

/-- **Solubility.** Let `a` and `b` be integers such that every prime dividing the discriminant of
one of the fields `ℚ(√a)`, `ℚ(√b)` splits in the other. Then the conic `a x² + b y² = 1` has a
rational point. Here the discriminants are given by `TauCeti.Multiquadratic.fundamentalDiscriminant`
and splitting by the Kronecker symbol; for squarefree `a` and `b` they have their usual meaning. -/
theorem conicSymbol_eq_one_of_forall_kroneckerSym_eq_one
    (hab : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant a →
      kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant b →
      kroneckerSym (fundamentalDiscriminant a) p = 1) : conicSymbol ℚ (a : ℚ) b = 1 := by
  rw [Rat.conicSymbol_eq_one_iff_forall_padic]
  intro p hp
  rw [Rat.cast_intCast, Rat.cast_intCast]
  by_cases hpa : (p : ℤ) ∣ fundamentalDiscriminant a
  · have h := hab p hp.out hpa
    exact conicSymbol_eq_one_of_isSquare_right _
      (Int.cast_ne_zero.mpr
        (ne_zero_of_kroneckerSym_fundamentalDiscriminant_eq_one hp.out.ne_one h))
      (isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one h)
  by_cases hpb : (p : ℤ) ∣ fundamentalDiscriminant b
  · have h := hba p hp.out hpb
    exact conicSymbol_eq_one_of_isSquare_left _
      (Int.cast_ne_zero.mpr
        (ne_zero_of_kroneckerSym_fundamentalDiscriminant_eq_one hp.out.ne_one h))
      (isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one h)
  · exact conicSymbol_padic_eq_one_of_not_dvd_fundamentalDiscriminant hpa hpb

/-- **Minimally ramified fields that are unramified at a prime.** Let `a` and `b` be integers and
`p` a prime such that if `p` divides one of `fundamentalDiscriminant a` and
`fundamentalDiscriminant b`, then the Kronecker symbol of the other one at `p` is `1`. Then a
minimally ramified field for `(a, b)` is unramified over `ℚ(√(ab))` at `p`. For squarefree `a`
and `b` the hypotheses say that if `p` ramifies in one of the fields `ℚ(√a)`, `ℚ(√b)`, then it
splits in the other. -/
theorem IsMinRamified.isUnramifiedOverQuadAt_of_kroneckerSym_eq_one {F : Type*} [Field F]
    [Algebra ℚ F] (h : IsMinRamified a b F) (p : ℕ) [hp : Fact p.Prime]
    (hab : (p : ℤ) ∣ fundamentalDiscriminant a → kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : (p : ℤ) ∣ fundamentalDiscriminant b → kroneckerSym (fundamentalDiscriminant a) p = 1) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  obtain ⟨x, y, z, h⟩ := isMinRamified_iff.mp h
  rcases eq_or_ne p 2 with rfl | hp2
  · refine h.isUnramifiedOverQuadAt_two ?_
    by_cases h2a : (2 : ℤ) ∣ fundamentalDiscriminant a
    · exact .inr (.inr
        (emod_eight_eq_one_of_kroneckerSym_fundamentalDiscriminant_two_eq_one (hab h2a)))
    by_cases h2b : (2 : ℤ) ∣ fundamentalDiscriminant b
    · exact .inr (.inl
        (emod_eight_eq_one_of_kroneckerSym_fundamentalDiscriminant_two_eq_one (hba h2b)))
    · exact .inl ⟨(two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp h2a,
        (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp h2b⟩
  · refine h.isUnramifiedOverQuadAt_of_ne_two p hp2 fun ⟨hpa, hpb⟩ ↦ ?_
    have h0 : kroneckerSym (fundamentalDiscriminant b) p = 0 := kroneckerSym_eq_zero_iff.mpr
      fun h1 ↦ hp.out.ne_one <| Nat.dvd_one.mp <| h1 ▸ Int.natCast_dvd_natCast.mp
        (Int.dvd_coe_gcd (hpb.trans (dvd_fundamentalDiscriminant b)) dvd_rfl)
    rw [hab (hpa.trans (dvd_fundamentalDiscriminant a))] at h0
    exact one_ne_zero h0

end Forward

end TauCeti

/-! ### The second kind and unramified conic fields -/

section Main

variable {D d₁ : ℤ}

namespace Int.IsSecondKind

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
  rw [h.dvd.squarefreePart_intCast_eq]
  refine hF.isUnramifiedOverQuadAt_of_kroneckerSym_eq_one p ?_ ?_ <;>
  rw [h.isFundamentalDiscr.fundamentalDiscriminant_squarefreePart,
    h.isFundamentalDiscr_div.fundamentalDiscriminant_squarefreePart]
  exacts [h.kroneckerSym_div_eq_one p Fact.out, h.kroneckerSym_eq_one p Fact.out]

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

end Int.IsSecondKind

/-- **Unramified conic fields come from the second kind.** Let `d₁ ∉ {1, D}` be a divisor of `D`
such that `d₁` and `D / d₁` are fundamental discriminants. If some conic field of the squarefree
parts of `d₁` and `D / d₁` is unramified over `ℚ(√D)` at every prime, then `d₁` is of the second
kind. -/
theorem TauCeti.IsConicFieldOf.isSecondKind {F : Type*} [Field F] [CharZero F] {x y z : ℚ}
    (h : IsConicFieldOf ((d₁ : ℚ).squarefreePart : ℚ) (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ)
      x y z F) (hd : d₁ ∣ D) (h1 : d₁.IsFundamentalDiscr) (h2 : (D / d₁).IsFundamentalDiscr)
    (hd1 : d₁ ≠ 1) (hdD : d₁ ≠ D)
    (hur : ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt (D : ℚ).squarefreePart F p) :
    D.IsSecondKind d₁ := by
  have hsq1 := Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h1.ne_zero : (d₁ : ℚ) ≠ 0)
  have hsq2 := Rat.squarefree_squarefreePart
    (Int.cast_ne_zero.mpr h2.ne_zero : ((D / d₁ : ℤ) : ℚ) ≠ 0)
  have hd2 : D / d₁ ≠ 1 := fun h ↦ hdD (by simpa [h] using Int.mul_ediv_cancel' hd)
  have hns1 : ¬IsSquare ((d₁ : ℚ).squarefreePart : ℚ) := by
    rwa [hsq1.isSquare_intCast_rat_iff_eq_one, h1.squarefreePart_eq_one_iff]
  have hns2 : ¬IsSquare (((D / d₁ : ℤ) : ℚ).squarefreePart : ℚ) := by
    rwa [hsq2.isSquare_intCast_rat_iff_eq_one, h2.squarefreePart_eq_one_iff]
  rw [hd.squarefreePart_intCast_eq] at hur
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
theorem Dvd.dvd.isSecondKind_iff_exists_isConicFieldOf (hd : d₁ ∣ D) (h1 : d₁.IsFundamentalDiscr)
    (h2 : (D / d₁).IsFundamentalDiscr) (hd1 : d₁ ≠ 1) (hdD : d₁ ≠ D) :
    D.IsSecondKind d₁ ↔ ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x y z : ℚ),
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
example : Int.IsSecondKind (-820) (-20) := by
  rw [show (-820 : ℤ) = -20 * 41 by norm_num, Int.isSecondKind_mul_iff]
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
example : ¬Int.IsSecondKind (-820) (-4) ∧ conicSymbol ℚ (-1) 205 = 1 :=
  ⟨fun h ↦ absurd (h.div_emod_eight_eq_one (by decide)) (by decide),
    (conicSymbol_eq_one_iff _ _).mpr ⟨3 / 14, 1 / 14, by norm_num⟩⟩
