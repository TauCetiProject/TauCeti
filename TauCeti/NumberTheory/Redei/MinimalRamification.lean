/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
public import TauCeti.NumberTheory.Redei.Ramification
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Minimally ramified conic fields

Let `a, b` be squarefree integers different from `1` and `F = ℚ(√a, √b, √β)`, `β = x + y √a`, the
conic field of `(a, b)` at a point `(x, y, z)` of `x² - a y² - b z² = 0`
(`TauCeti.IsConicFieldOf`). It is cyclic of degree four over `K = ℚ(√(ab))`, and twisting the
point by a rational number moves the ramification of `F` over `K`. The Rédei symbol `[a, b, c]` is
read off from the splitting of the primes dividing `c` in a conic field that is *minimally
ramified*: unramified over `K` at the odd primes not dividing both `a` and `b`, unramified over `K`
at `2` when one of `a`, `b` is `1 mod 8` or both are `1 mod 4`, and *two-minimal* when one of them
is `3 mod 4` and the other `5 mod 8`. Two-minimality says that `F = ℚ(√a, √b, √β₀)` for some
`β₀ ∈ 1 + 2ℤ[√a]`; it stands in for the condition of Stevenhagen's definition that
`ℚ₂(√a) ⊆ F ⊗ ℚ₂` has conductor `2`, without local fields.

## Main definitions

* `TauCeti.IsTwoMinimalAt d e F`: `F = ℚ(√d, √e, r)` with `r² = (2u + 1) + 2v √d`, `u, v ∈ ℤ`.
* `TauCeti.IsMinRamifiedOf a b x y z F`: `F` is a conic field of `(a, b)` at `(x, y, z)` and is
  minimally ramified.
* `TauCeti.IsMinRamified a b F`: `F` is minimally ramified for `(a, b)` at some point.

## Main results

* `TauCeti.IsMinRamifiedOf.swap`, `TauCeti.isMinRamified_comm`: minimal ramification is symmetric
  in `a` and `b`, through the symmetry `TauCeti.IsConicFieldOf.swap` of conic fields.
* `TauCeti.IsConicFieldOf.isMinRamifiedOf_iff`: for squarefree `a, b`, `a ≠ 1`, and an integral
  point with no odd prime dividing all its coordinates, the conditions at odd primes hold
  automatically (`TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_of_squarefree`), so the conic field
  is minimally ramified exactly when the conditions at `2` hold.
* `TauCeti.IsMinRamifiedOf.even_log_valuation_add_mul`: for a minimally ramified conic field with
  `a` not a square, `x + y √a` has even valuation at the primes of `ℚ(√a)` above the odd primes not
  dividing `b`.
* `TauCeti.IsConicFieldOf.isTwoMinimalAt`: a conic field at a point with `x` odd and `y` even is
  two-minimal.
* `TauCeti.IsMinRamified.isUnramifiedOverQuadAt_of_kroneckerSym_eq_one`: a field minimally ramified
  for `(a, b)` is unramified over `ℚ(√(ab))` at a prime `p` such that if `p` ramifies in one of the
  fields `ℚ(√a)`, `ℚ(√b)`, then it splits in the other.
* `TauCeti.IsMinRamified.dvd_of_mem_ramifiedPrimes`: the primes ramified in a field minimally
  ramified for `(a, a)` divide `a`.
* `TauCeti.IsConicFieldOf.isTwoMinimalAt_of_two_mul`: for `a ≡ 3 mod 4`, so is a conic field at a
  point `(2X, 2Y, z)` with `X` even and `Y` odd.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Definitions 7.5–7.6 and Lemma 7.7;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField WithZero

namespace TauCeti

variable {F : Type*} [Field F]

/-! ### Two-minimality -/

section TwoMinimal

variable [Algebra ℚ F]

/-- `F` is *two-minimal* for `(d, e)`: it is generated over `ℚ` by square roots `sd`, `se` of `d`,
`e` and an element `r` with `r² = (2u + 1) + 2v sd` for integers `u`, `v`. So
`F = ℚ(√d, √e, √β₀)` with `β₀ ∈ 1 + 2ℤ[√d]`. -/
def IsTwoMinimalAt (d e : ℤ) (F : Type*) [Field F] [Algebra ℚ F] : Prop :=
  ∃ (sd se r : F) (u v : ℤ), sd ^ 2 = d ∧ se ^ 2 = e ∧ r ^ 2 = 2 * u + 1 + 2 * v * sd ∧
    adjoin ℚ {sd, se, r} = ⊤

/-- The defining unfolding of `TauCeti.IsTwoMinimalAt`. -/
theorem isTwoMinimalAt_iff {d e : ℤ} :
    IsTwoMinimalAt d e F ↔ ∃ (sd se r : F) (u v : ℤ), sd ^ 2 = d ∧ se ^ 2 = e ∧
      r ^ 2 = 2 * u + 1 + 2 * v * sd ∧ adjoin ℚ {sd, se, r} = ⊤ :=
  Iff.rfl

/-- **Two-minimality at a point with `x` odd and `y` even.** A conic field of `(a, b)` at a point
`(2u + 1, 2v, z)`, for integers `u`, `v`, is two-minimal for `(a, b)`. Since the conic field at
`(-x, -y, -z)` is two-minimal as well, two-minimality depends on `β = x + y √a` only up to sign. -/
theorem IsConicFieldOf.isTwoMinimalAt {a b u v : ℤ} {z : ℚ}
    (h : IsConicFieldOf (a : ℚ) b (2 * u + 1) (2 * v) z F) : IsTwoMinimalAt a b F := by
  obtain ⟨-, -, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  refine ⟨sa, sb, r, u, v, by simpa using hsa, by simpa using hsb, ?_, htop⟩
  rw [hr]
  simp only [map_add, map_mul, map_ofNat, map_intCast, map_one]

/-- **Two-minimality after a twist by `2`.** Let `a ≡ 3 mod 4`, and let `X` be even and `Y` odd.
Then a conic field of `(a, b)` at a point `(2X, 2Y, z)` is two-minimal for `(a, b)`: the product of
`2 (X + Y √a)` with the square of `(1 - √a) / 2` lies in `1 + 2ℤ[√a]`. -/
theorem IsConicFieldOf.isTwoMinimalAt_of_two_mul {a b X Y : ℤ} {z : ℚ}
    (h : IsConicFieldOf (a : ℚ) b (2 * X) (2 * Y) z F) (ha : a % 4 = 3) (hX : X % 2 = 0)
    (hY : Y % 2 = 1) : IsTwoMinimalAt a b F := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 4 * m + 3 := ⟨a / 4, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, X = 2 * k := ⟨X / 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, Y = 2 * l + 1 := ⟨Y / 2, by omega⟩
  have hN : (1 / 2 : ℚ) ^ 2 - ((4 * m + 3 : ℤ) : ℚ) * (-1 / 2) ^ 2 ≠ 0 := fun h0 ↦ by
    push_cast at h0
    have hm : 2 * (m : ℚ) + 1 = 0 := by linear_combination -2 * h0
    norm_cast at hm
    omega
  refine IsConicFieldOf.isTwoMinimalAt
    (u := 2 * k * (m + 1) - (4 * m + 3) * l - 2 * m - 2) (v := (2 * l + 1) * (m + 1) - k)
    (z := z * ((1 / 2 : ℚ) ^ 2 - ((4 * m + 3 : ℤ) : ℚ) * (-1 / 2) ^ 2)) ?_
  convert h.mul_add_sq hN using 1 <;> push_cast <;> ring

end TwoMinimal

/-! ### Minimally ramified conic fields -/

/-- `F` is *minimally ramified* for `(a, b)` at `(x, y, z)`: it is the conic field of `(a, b)` at
`(x, y, z)`, and, writing `K = ℚ(√(ab))`,
1. `K ⊆ F` is unramified over every odd prime that does not divide both `a` and `b`;
2. `K ⊆ F` is unramified over `2` when `a ≡ b ≡ 1 mod 4`, or `a ≡ 1 mod 8`, or `b ≡ 1 mod 8`;
3. `F` is two-minimal for `(a, b)` when `a ≡ 3 mod 4` and `b ≡ 5 mod 8`, and two-minimal for
   `(b, a)` when `b ≡ 3 mod 4` and `a ≡ 5 mod 8`.

Here `a` and `b` are meant to be squarefree and different from `1`; residues are the non-negative
ones of `Int.emod`. -/
structure IsMinRamifiedOf (a b : ℤ) (x y z : ℚ) (F : Type*) [Field F] [Algebra ℚ F] : Prop where
  /-- `F` is the conic field of `(a, b)` at `(x, y, z)`. -/
  isConicFieldOf : IsConicFieldOf (a : ℚ) b x y z F
  /-- `ℚ(√(ab)) ⊆ F` is unramified over every odd prime not dividing both `a` and `b`. -/
  isUnramifiedOverQuadAt_of_ne_two (p : ℕ) [Fact p.Prime] :
    p ≠ 2 → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) → IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p
  /-- `ℚ(√(ab)) ⊆ F` is unramified over `2` when `a ≡ b ≡ 1 mod 4` or one of `a`, `b` is
  `1 mod 8`. -/
  isUnramifiedOverQuadAt_two : (a % 4 = 1 ∧ b % 4 = 1) ∨ a % 8 = 1 ∨ b % 8 = 1 →
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2
  /-- `F` is two-minimal for `(a, b)` when `a ≡ 3 mod 4` and `b ≡ 5 mod 8`. -/
  isTwoMinimalAt : a % 4 = 3 → b % 8 = 5 → IsTwoMinimalAt a b F
  /-- `F` is two-minimal for `(b, a)` when `b ≡ 3 mod 4` and `a ≡ 5 mod 8`. -/
  isTwoMinimalAt_swap : b % 4 = 3 → a % 8 = 5 → IsTwoMinimalAt b a F

/-- `F` is *minimally ramified* for `(a, b)`: it is minimally ramified for `(a, b)` at some point of
the conic `x² - a y² - b z² = 0`. -/
def IsMinRamified (a b : ℤ) (F : Type*) [Field F] [Algebra ℚ F] : Prop :=
  ∃ x y z : ℚ, IsMinRamifiedOf a b x y z F

section Algebra

variable [Algebra ℚ F] {a b : ℤ} {x y z : ℚ}

/-- The defining unfolding of `TauCeti.IsMinRamified`. -/
theorem isMinRamified_iff : IsMinRamified a b F ↔ ∃ x y z : ℚ, IsMinRamifiedOf a b x y z F :=
  Iff.rfl

/-- A field minimally ramified for `(a, b)` at a point is minimally ramified for `(a, b)`. -/
theorem IsMinRamifiedOf.isMinRamified (h : IsMinRamifiedOf a b x y z F) : IsMinRamified a b F :=
  ⟨x, y, z, h⟩

/-- **Symmetry of minimal ramification.** If `a` and `b` are not squares, a field minimally ramified
for `(a, b)` at `(x, y, z)` is minimally ramified for `(b, a)` at `(2x, 2z, 2y)`. -/
theorem IsMinRamifiedOf.swap (h : IsMinRamifiedOf a b x y z F) (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) : IsMinRamifiedOf b a (2 * x) (2 * z) (2 * y) F where
  isConicFieldOf := h.isConicFieldOf.swap (Rat.isSquare_intCast_iff.not.mpr ha)
    (Rat.isSquare_intCast_iff.not.mpr hb)
  isUnramifiedOverQuadAt_of_ne_two p _ hp2 hpab := by
    rw [mul_comm]
    exact h.isUnramifiedOverQuadAt_of_ne_two p hp2 fun hab ↦ hpab ⟨hab.2, hab.1⟩
  isUnramifiedOverQuadAt_two hab := by
    rw [mul_comm]
    exact h.isUnramifiedOverQuadAt_two (by tauto)
  isTwoMinimalAt := h.isTwoMinimalAt_swap
  isTwoMinimalAt_swap := h.isTwoMinimalAt

/-- **Symmetry of minimal ramification.** If `a` and `b` are not squares, a field is minimally
ramified for `(a, b)` exactly when it is minimally ramified for `(b, a)`. -/
theorem isMinRamified_comm (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsMinRamified a b F ↔ IsMinRamified b a F :=
  ⟨fun ⟨_, _, _, h⟩ ↦ (h.swap ha hb).isMinRamified,
    fun ⟨_, _, _, h⟩ ↦ (h.swap hb ha).isMinRamified⟩

open Multiquadratic in
/-- **Minimally ramified fields that are unramified at a prime.** Let `a` and `b` be integers and
`p` a prime such that if `p` divides one of `fundamentalDiscriminant a` and
`fundamentalDiscriminant b`, then the Kronecker symbol of the other one at `p` is `1`. Then a
minimally ramified field for `(a, b)` is unramified over `ℚ(√(ab))` at `p`. For squarefree `a`
and `b` the hypotheses say that if `p` ramifies in one of the fields `ℚ(√a)`, `ℚ(√b)`, then it
splits in the other. -/
theorem IsMinRamified.isUnramifiedOverQuadAt_of_kroneckerSym_eq_one (h : IsMinRamified a b F)
    (p : ℕ) [hp : Fact p.Prime]
    (hab : (p : ℤ) ∣ fundamentalDiscriminant a → kroneckerSym (fundamentalDiscriminant b) p = 1)
    (hba : (p : ℤ) ∣ fundamentalDiscriminant b → kroneckerSym (fundamentalDiscriminant a) p = 1) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  obtain ⟨x, y, z, h⟩ := isMinRamified_iff.mp h
  rcases eq_or_ne p 2 with rfl | hp2
  · refine h.isUnramifiedOverQuadAt_two ?_
    by_cases h2a : (2 : ℤ) ∣ fundamentalDiscriminant a
    · exact .inr (.inr (kroneckerSym_fundamentalDiscriminant_two_eq_one_iff.mp (hab h2a)))
    by_cases h2b : (2 : ℤ) ∣ fundamentalDiscriminant b
    · exact .inr (.inl (kroneckerSym_fundamentalDiscriminant_two_eq_one_iff.mp (hba h2b)))
    · exact .inl ⟨(two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp h2a,
        (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp h2b⟩
  · exact h.isUnramifiedOverQuadAt_of_ne_two p hp2 fun ⟨hpa, hpb⟩ ↦
      not_dvd_of_kroneckerSym_fundamentalDiscriminant_ne_zero hp.out.ne_one
        ((hab (hpa.trans (dvd_fundamentalDiscriminant a))).trans_ne one_ne_zero) hpb

end Algebra

/-! ### The conditions at odd primes for integral points -/

namespace IsConicFieldOf

variable [Algebra ℚ F]

/-- **Minimal ramification at integral points.** Let `a`, `b` be squarefree integers with `a ≠ 1`,
and `F` a conic field of `(a, b)` at an integral point `(x, y, z)` such that no odd prime
divides all of `x`, `y`, `z` (for instance a primitive point). Then the conditions at odd primes
hold, and `F` is minimally ramified for `(a, b)` at `(x, y, z)` exactly when the conditions at `2`
hold. -/
theorem isMinRamifiedOf_iff {a b x y z : ℤ} (h : IsConicFieldOf (a : ℚ) b x y z F)
    (ha : Squarefree a) (hb : Squarefree b) (ha1 : a ≠ 1)
    (hxyz : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    IsMinRamifiedOf a b x y z F ↔
      ((a % 4 = 1 ∧ b % 4 = 1) ∨ a % 8 = 1 ∨ b % 8 = 1 →
          IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2) ∧
        (a % 4 = 3 → b % 8 = 5 → IsTwoMinimalAt a b F) ∧
        (b % 4 = 3 → a % 8 = 5 → IsTwoMinimalAt b a F) :=
  ⟨fun hF ↦ ⟨hF.isUnramifiedOverQuadAt_two, hF.isTwoMinimalAt, hF.isTwoMinimalAt_swap⟩,
    fun ⟨h2, hab, hba⟩ ↦ ⟨h, fun p hp hp2 hpab ↦
      h.isUnramifiedOverQuadAt_of_squarefree ha hb ha1 hp2 hpab (hxyz p hp.out hp2), h2,
      hab, hba⟩⟩

end IsConicFieldOf

/-- **Even valuation of `x + y √a`.** Let `a` not be a square. For a minimally ramified conic field
of `(a, b)` at `(x, y, z)`, the element `x + y √a` has even valuation at the primes of `ℚ(√a)` above
the odd primes not dividing `b`. -/
theorem IsMinRamifiedOf.even_log_valuation_add_mul [Algebra ℚ F] {a b : ℤ} {x y z : ℚ} {p : ℕ}
    [Fact p.Prime] (hF : IsMinRamifiedOf a b x y z F) (hp2 : p ≠ 2) (ha : ¬IsSquare (a : ℚ))
    (hpb : ¬(p : ℤ) ∣ b) {L : Type*} [Field L] [NumberField L] {s : L}
    (hs : s ^ 2 = algebraMap ℚ L a) (hL : adjoin ℚ {s} = ⊤) (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Even (log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * s))) := by
  have ha0 : (a : ℚ) ≠ 0 := fun h ↦ ha ⟨0, by simp [h]⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    rintro h
    simp [Int.cast_eq_zero.mp h] at hpb
  have hb : Even (padicValRat p b) := by simp [padicValInt.eq_zero_of_not_dvd hpb]
  refine hF.isConicFieldOf.even_log_valuation_add_mul hp2 ha hb0 hb (fun hpa ↦ ?_) hs hL v
  have hur := hF.isUnramifiedOverQuadAt_of_ne_two p hp2 fun h ↦ hpb h.2
  rwa [isUnramifiedOverQuadAt_squarefreePart_iff hp2 (mul_ne_zero ha0 hb0),
    ite_eq_right (by
      rw [padicValRat.mul ha0 hb0, Int.not_odd_iff_even]
      exact hpa.add hb)] at hur

/-! ### Ramified primes in the diagonal case -/

/-- If `(a, a)` has a conic field and `a ≠ 0`, the conic `a x² + a y² = 1` has a rational point. -/
private theorem IsConicFieldOf.conicSymbol_self_eq_one [Algebra ℚ F] {a x y z : ℚ}
    (h : IsConicFieldOf a a x y z F) (ha : a ≠ 0) : conicSymbol ℚ a a = 1 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp h
  have hx : x ≠ 0 := by
    rintro rfl
    have hyz : y ^ 2 + z ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hpt : a * (y ^ 2 + z ^ 2) = 0)).resolve_left ha
    obtain ⟨hy, hz⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg y) (sq_nonneg z)).mp hyz
    exact hne (by simp [pow_eq_zero_iff two_ne_zero |>.mp hy, pow_eq_zero_iff two_ne_zero |>.mp hz])
  refine (conicSymbol_eq_one_iff a a).mpr ⟨y / x, z / x, ?_⟩
  field_simp
  linear_combination -hpt

/-- The primes ramified in a field minimally ramified for `(a, a)` divide `a`. -/
theorem IsMinRamified.dvd_of_mem_ramifiedPrimes [Algebra ℚ F] {a : ℤ}
    (hF : IsMinRamified a a F) {p : ℕ} (hp : p ∈ ramifiedPrimes F) : (p : ℤ) ∣ a := by
  obtain ⟨x, y, z, h⟩ := isMinRamified_iff.mp hF
  have := h.isConicFieldOf.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := h.isConicFieldOf.isGalois
  by_contra hpa
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact hpa (dvd_zero _))
  obtain ⟨hpp, hram⟩ := mem_ramifiedPrimes_iff.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hun : IsUnramifiedOverQuadAt ((a : ℚ) * a).squarefreePart F p := by
    rcases eq_or_ne p 2 with rfl | hp2
    · have hodd : Odd a := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        exact_mod_cast hpa
      have := emod_four_eq_one_of_conicSymbol_self_eq_one hodd
        (h.isConicFieldOf.conicSymbol_self_eq_one ha0)
      exact h.isUnramifiedOverQuadAt_two (.inl ⟨this, this⟩)
    · exact h.isUnramifiedOverQuadAt_of_ne_two p hp2 fun h ↦ hpa h.1
  have hsq : ((a : ℚ) * a).squarefreePart = 1 := by
    simpa [sq] using Rat.squarefreePart_mul_sq 1 ha0
  have h1 : ¬(p : ℤ) ∣ 1 := by exact_mod_cast hpp.not_dvd_one
  rw [hsq, isUnramifiedOverQuadAt_iff, Multiquadratic.fundamentalDiscriminant_one,
    ite_eq_right h1] at hun
  refine hram (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun P _ hP ↦ ?_)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (F ≃ₐ[ℚ] F), hun]

/-! ### Examples -/

section Examples

variable [NumberField F]

/-- The real cyclic quartic field `ℚ(√2, √(2 + √2))`, the conic field of `(2, 2)` at `(2, 1, 1)`,
is minimally ramified: it is unramified over `ℚ` at the odd primes, and there is no condition at
`2`. -/
example (h : IsConicFieldOf (2 : ℚ) 2 2 1 1 F) : IsMinRamifiedOf 2 2 2 1 1 F := by
  have hsq : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have h' : IsConicFieldOf ((2 : ℤ) : ℚ) ((2 : ℤ) : ℚ) ((2 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ)
      F := by simpa using h
  refine (h'.isMinRamifiedOf_iff hsq hsq (by decide) fun p hp _ ⟨_, _, h1⟩ ↦
    hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)).mpr
      ⟨fun h ↦ absurd h (by decide), fun h _ ↦ absurd h (by decide),
        fun h _ ↦ absurd h (by decide)⟩

/-- The conic field `ℚ(i, √5, √(1 + 2i))` of `(-1, 5)` at `(1, 2, 1)` is minimally ramified: it is
two-minimal, with `1 + 2i ∈ 1 + 2ℤ[i]`, and there is no condition of unramifiedness at `2`. -/
example (h : IsConicFieldOf (-1 : ℚ) 5 1 2 1 F) : IsMinRamifiedOf (-1) 5 1 2 1 F := by
  have h' : IsConicFieldOf ((-1 : ℤ) : ℚ) ((5 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((2 : ℤ) : ℚ) ((1 : ℤ) : ℚ)
      F := by simpa using h
  have h5 : Squarefree (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime (k := 5)).mpr Nat.prime_five |>.squarefree
  refine (h'.isMinRamifiedOf_iff (isUnit_neg_one (α := ℤ)).squarefree h5 (by decide)
    fun p hp _ ⟨h1, _, _⟩ ↦
      hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)).mpr
    ⟨fun h ↦ absurd h (by decide), fun _ _ ↦ ?_, fun h _ ↦ absurd h (by decide)⟩
  exact IsConicFieldOf.isTwoMinimalAt (u := 0) (v := 1) (by simpa using h)

/-- The conic field `ℚ(i, √5, √(4 + 2i))` of `(-1, 5)` at `(4, 2, 2)` is two-minimal, although
`4 + 2i` is not in `1 + 2ℤ[i]`: its product with the square `((1 - i) / 2)² = -i / 2` is
`1 - 2i`. -/
example (h : IsConicFieldOf (-1 : ℚ) 5 4 2 2 F) : IsTwoMinimalAt (-1) 5 F :=
  IsConicFieldOf.isTwoMinimalAt_of_two_mul (X := 2) (Y := 1) (z := 2) (by norm_num; exact h)
    (by decide) (by decide) (by decide)

end Examples

end TauCeti
