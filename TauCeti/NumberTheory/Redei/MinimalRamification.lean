/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.Ramification
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification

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
* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_of_not_dvd`: for `a` not a square, a conic field
  at an integral point is unramified over `ℚ(√(ab))` at every odd prime `p` that divides neither
  `a` nor `b` and does not divide all coordinates of the point. If `𝔭` is a prime of `ℚ(√a)`
  above `p`, then `𝔭` cannot divide both `β` and its conjugate `β'`, and `β β' = b z²`, so `β` has
  even valuation at `𝔭`.
* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_of_squarefree` and
  `TauCeti.IsConicFieldOf.isMinRamifiedOf_iff`: for squarefree `a, b`, `a ≠ 1`, and an integral
  point with no odd prime dividing all its coordinates, the conditions at odd primes hold
  automatically, so the conic field is minimally ramified exactly when the conditions at `2` hold.
* `TauCeti.IsConicFieldOf.isTwoMinimalAt`: a conic field at a point with `x` odd and `y` even is
  two-minimal.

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

end Algebra

/-! ### The conditions at odd primes for integral points -/

section Odd

variable {p : ℕ} [hp : Fact p.Prime]

/-- Let `s` be a square root of an integer `a` in a number field `L`, and `v` a prime of `L` above
an odd prime `p ∤ a`. Let `x² - a y² = b z²` for integers `x, y, z, b` with `p ∤ b` and `p` not
dividing all of `x, y, z`. Then `v` does not divide both `x + y s` and `x - y s`: otherwise `p`
divides their sum `2x` and the square `4 a y²` of their difference, so `x`, `y` and then `z`. -/
private theorem valuation_add_eq_one_or_valuation_sub_eq_one {L : Type*} [Field L]
    [NumberField L] (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hp2 : p ≠ 2) {a b x y z : ℤ} {s : L} (hs : s ^ 2 = a) (hpa : ¬(p : ℤ) ∣ a)
    (hpb : ¬(p : ℤ) ∣ b) (hpt : x ^ 2 - a * y ^ 2 = b * z ^ 2)
    (hxyz : ¬((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    v.valuation L (x + y * s) = 1 ∨ v.valuation L (x - y * s) = 1 := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp2' : ¬(p : ℤ) ∣ 2 := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast h))
  -- Work with the integral elements `x ± y s` of `L`.
  let sO : 𝓞 L := ⟨s, IsIntegral.of_pow two_pos (hs ▸ isIntegral_algebraMap (x := a))⟩
  have hsO : sO ^ 2 = a := RingOfIntegers.ext (by push_cast; exact hs)
  have hcoe : ((x + y * sO : 𝓞 L) : L) = x + y * s := by push_cast; rfl
  have hcoe' : ((x - y * sO : 𝓞 L) : L) = x - y * s := by push_cast; rfl
  have hmem (n : ℤ) : (n : 𝓞 L) ∈ v.asIdeal ↔ (p : ℤ) ∣ n := by
    rw [← map_intCast (algebraMap ℤ (𝓞 L)),
      ← Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}), Int.cast_id,
      Ideal.mem_span_singleton]
  have hin (r : 𝓞 L) (hr : v.valuation L (r : L) ≠ 1) : r ∈ v.asIdeal :=
    (v.valuation_lt_one_iff_mem r).mp ((v.valuation_le_one r).lt_of_ne hr)
  rw [← hcoe, ← hcoe']
  by_contra! hne
  have h1 := hin _ hne.1
  have h2 := hin _ hne.2
  have hx : (p : ℤ) ∣ x := by
    have := (hmem (2 * x)).mp (by push_cast; convert v.asIdeal.add_mem h1 h2 using 1; ring)
    exact (hp'.dvd_or_dvd this).resolve_left hp2'
  have hy : (p : ℤ) ∣ y := by
    have := (hmem (2 * 2 * y ^ 2 * a)).mp (by
      push_cast
      convert v.asIdeal.mul_mem_left ((x + y * sO : 𝓞 L) - (x - y * sO))
        (v.asIdeal.sub_mem h1 h2) using 1
      linear_combination (-4 * (y : 𝓞 L) ^ 2) * hsO)
    rcases hp'.dvd_or_dvd this with h | h
    · rcases hp'.dvd_or_dvd h with h | h
      · exact absurd ((hp'.dvd_or_dvd h).elim id id) hp2'
      · exact hp'.dvd_of_dvd_pow h
    · exact absurd h hpa
  have hz : (p : ℤ) ∣ b * z ^ 2 :=
    hpt ▸ dvd_sub (dvd_pow hx two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hy two_ne_zero) _)
  exact hxyz ⟨hx, hy, hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd hz).resolve_left hpb)⟩

/-- Under the hypotheses of `valuation_add_eq_one_or_valuation_sub_eq_one`, and `z ≠ 0`, the
element `x + y s` has even valuation at `v`: the valuations of `x + y s` and `x - y s` multiply to
that of `b z²`, which is even, and one of them is trivial. -/
private theorem even_log_valuation_intCast_add_intCast_mul {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp2 : p ≠ 2)
    {a b x y z : ℤ} {s : L} (hs : s ^ 2 = a) (hpa : ¬(p : ℤ) ∣ a) (hpb : ¬(p : ℤ) ∣ b)
    (hz : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 = b * z ^ 2)
    (hxyz : ¬((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    Even (log (v.valuation L (x + y * s))) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hpb
  have hprod : (x + y * s) * (x - y * s) = algebraMap ℚ L ((b : ℚ) * z ^ 2) := by
    have hpt' : ((b : ℚ) * z ^ 2) = x ^ 2 - a * y ^ 2 := by exact_mod_cast hpt.symm
    rw [hpt']
    simp only [map_sub, map_mul, map_pow, map_intCast]
    linear_combination (-(y : L) ^ 2) * hs
  have hbz : (b : ℚ) * z ^ 2 ≠ 0 := by positivity
  have hbz' : (x + y * s) * (x - y * s) ≠ 0 := by
    rw [hprod]
    exact (map_ne_zero _).mpr hbz
  have hsum : log (v.valuation L (x + y * s)) + log (v.valuation L (x - y * s)) =
      -(v.asIdeal.ramificationIdx ℤ * (2 * padicValRat p z)) := by
    rw [← log_mul ((Valuation.ne_zero_iff _).mpr (left_ne_zero_of_mul hbz'))
      ((Valuation.ne_zero_iff _).mpr (right_ne_zero_of_mul hbz')), ← map_mul, hprod,
      v.valuation_algebraMap_rat (p := p) hbz, log_exp,
      padicValRat.mul (by exact_mod_cast hb0) (by exact_mod_cast pow_ne_zero 2 hz),
      padicValRat.pow]
    simp [padicValInt.eq_zero_of_not_dvd hpb]
  have heven : Even (log (v.valuation L (x + y * s)) + log (v.valuation L (x - y * s))) := by
    rw [hsum, even_neg]
    exact (even_two_mul _).mul_left _
  rcases valuation_add_eq_one_or_valuation_sub_eq_one v hp2 hs hpa hpb hpt hxyz with h | h
  · simp [h]
  · simpa [h] using heven

namespace IsConicFieldOf

variable [NumberField F]

/-- **Conic fields at integral points away from `2ab`.** Let `a`, `b` be integers with `a` not a
square, and let `p` be an odd prime dividing neither `a` nor `b`. Then a conic field of `(a, b)` at
an integral point `(x, y, z)` whose coordinates are not all divisible by `p` is unramified over
`ℚ(√(ab))` at `p`. -/
theorem isUnramifiedOverQuadAt_of_not_dvd {a b x y z : ℤ} (h : IsConicFieldOf (a : ℚ) b x y z F)
    (ha : ¬IsSquare a) (hp2 : p ≠ 2) (hpa : ¬(p : ℤ) ∣ a) (hpb : ¬(p : ℤ) ∣ b)
    (hxyz : ¬((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hpa
  have hb0 : b ≠ 0 := by rintro rfl; simp at hpb
  have ha' : ¬IsSquare (a : ℚ) := Rat.isSquare_intCast_iff.not.mpr ha
  have hva : padicValRat p (a : ℚ) = 0 := by simp [padicValInt.eq_zero_of_not_dvd hpa]
  have hvb : padicValRat p (b : ℚ) = 0 := by simp [padicValInt.eq_zero_of_not_dvd hpb]
  have hab : (a : ℚ) * b ≠ 0 := by positivity
  rw [isUnramifiedOverQuadAt_squarefreePart_iff hp2 hab, ite_eq_right (by
    simp [padicValRat.mul (Int.cast_ne_zero.mpr ha0) (Int.cast_ne_zero.mpr hb0), hva, hvb])]
  have hz : z ≠ 0 := by exact_mod_cast h.z_ne_zero ha'
  obtain ⟨-, hpt, sa, -, -, hsa, -⟩ := isConicFieldOf_iff.mp h
  have hpt' : x ^ 2 - a * y ^ 2 = b * z ^ 2 := by
    have : ((x ^ 2 - a * y ^ 2 - b * z ^ 2 : ℤ) : ℚ) = 0 := by exact_mod_cast hpt
    linear_combination Int.cast_injective (α := ℚ) (this.trans Int.cast_zero.symm)
  -- Read the ramification off at a prime `v` above `p` of `L = ℚ(√a) ⊆ F`.
  let L := adjoin ℚ {sa}
  let s : L := AdjoinSimple.gen ℚ sa
  have hs : s ^ 2 = algebraMap ℚ L a := (algebraMap L F).injective (by
    rw [map_pow, AdjoinSimple.algebraMap_gen, hsa, ← IsScalarTower.algebraMap_apply])
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  rw [h.ramificationIdxIn_eq_one_iff_even_log hp2 (by simp [hva]) (by simp [hvb]) ha'
    (Int.cast_ne_zero.mpr hb0) hs (adjoin_adjoinSimple_gen_eq_top sa) v]
  simpa using even_log_valuation_intCast_add_intCast_mul v hp2 (by simpa using hs) hpa hpb hz
    hpt' hxyz

/-- **The conditions at odd primes for integral points.** Let `a`, `b` be squarefree integers with
`a ≠ 1`, and `F` a conic field of `(a, b)` at an integral point `(x, y, z)`. Let `p` be
an odd prime that does not divide both `a` and `b`, and does not divide all of `x`, `y`, `z`. Then
`ℚ(√(ab)) ⊆ F` is unramified over `p`. -/
theorem isUnramifiedOverQuadAt_of_squarefree {a b x y z : ℤ}
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b) (ha1 : a ≠ 1)
    (hp2 : p ≠ 2) (hpab : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b))
    (hxyz : ¬((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p := by
  have ha' : ¬IsSquare a := ha.isSquare_int_iff_eq_one.not.mpr ha1
  by_cases hpa : (p : ℤ) ∣ a
  · exact h.isUnramifiedOverQuadAt_of_dvd ha hp2 hpa fun hpb ↦ hpab ⟨hpa, hpb⟩
  by_cases hpb : (p : ℤ) ∣ b
  · have hb' : ¬IsSquare b := hb.isSquare_int_iff_eq_one.not.mpr fun hb1 ↦
      hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) (hb1 ▸ hpb))
    rw [mul_comm]
    exact (h.swap (Rat.isSquare_intCast_iff.not.mpr ha') (Rat.isSquare_intCast_iff.not.mpr hb'))
      |>.isUnramifiedOverQuadAt_of_dvd hb hp2 hpb hpa
  · exact h.isUnramifiedOverQuadAt_of_not_dvd ha' hp2 hpa hpb hxyz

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

end Odd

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

end Examples

end TauCeti
