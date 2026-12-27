/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import TauCeti.NumberTheory.ProgressionPowers.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# The Frey curve of an equal-sum quadruple

Write `t_r = n + r d`. For an equal-sum quadruple `(j₁, i₁, i₂, j₂)`, with outer product
`A = t_{j₁} t_{j₂}`, inner product `B = t_{i₁} t_{i₂}` (both `progressionPairProduct`)
and `κ = j₁ j₂ - i₁ i₂`, the equal-sum condition `i₁ + i₂ = j₁ + j₂` cancels the linear terms
of the two products, so

  `A - B = κ d²`.

The Frey curve of the quadruple is `Y² = X (X² + 2 κ d X + κ A)` over `ℚ`. Its discriminant and
`c₄` are

  `Δ = -64 κ³ A² B`,  `c₄ = 16 κ (4 κ d² - 3 A)`,

so it is elliptic when the four terms are nonzero and `κ ≠ 0`, in particular for an equal-sum
quadruple of a nontrivial primitive solution of `∏ (n + i d) = y^ℓ`. For such a solution, at a
prime `p` at least the length and not dividing `κ`, the exponent `ℓ` divides the valuation of `Δ`
at `p`.

For a primitive progression, an odd prime not dividing `κ` cannot divide both `Δ` and `c₄`: it
would divide `κ d²` and `A`, hence `d` and `n`. So at such a prime the equation is minimal and its
reduction is good or multiplicative; for an equal-sum quadruple it is multiplicative exactly when
the prime divides `A B`.

For a prime `p ≠ 2` with `k ≤ 2 p` that does not divide `d` but divides a term `tᵢ` with
`i + p < k`, the quadruple `(i, i + 1, i + p - 1, i + p)` has `κ = 1 - p`, outer product
`A = tᵢ t_{i+p}` divisible by `p`, and inner product `B` prime to `p`. Its Frey curve then has
multiplicative reduction at `p`, and `ℓ` divides the valuation `2 v_p(A)` of its discriminant,
since `tᵢ` and `t_{i+p}` are the only terms below `k` that `p` divides.

## Main definitions

* `TauCeti.ProgressionPowers.quadrupleFreyCurve`: the curve `Y² = X (X² + 2 κ d X + κ A)`.

## Main results

* `quadrupleFreyCurve_Δ`, `quadrupleFreyCurve_c₄`: the discriminant and `c₄`.
* `PrimitiveSolution.isElliptic_quadrupleFreyCurve`: the Frey curve of an equal-sum quadruple of a
  primitive solution is elliptic.
* `padicValRat_quadrupleFreyCurve_Δ`: at an odd prime, when `Δ ≠ 0`,
  `v_p(Δ) = 3 v_p(κ) + 2 v_p(A) + v_p(B)`.
* `dvd_padicValRat_quadrupleFreyCurve_Δ`: at a prime at least the length and prime to `κ`, `ℓ`
  divides the valuation of the discriminant.
* `hasGoodReduction_quadrupleFreyCurve_iff`: good reduction exactly at the primes not dividing
  `2 κ A B`.
* `hasMultiplicativeReduction_quadrupleFreyCurve_iff`: for a primitive progression, at an odd
  prime not dividing `κ`, multiplicative reduction exactly when the prime divides `A B`.
* `hasGoodReduction_or_hasMultiplicativeReduction_quadrupleFreyCurve`,
  `isMinimal_quadrupleFreyCurve`: the equation is minimal and semistable at every odd prime not
  dividing `κ`.
* `hasMultiplicativeReduction_quadrupleFreyCurve_of_dvd`,
  `dvd_padicValRat_quadrupleFreyCurve_Δ_of_dvd`: at a prime `p ≠ 2` dividing `tᵢ` but not `d`, the
  quadruple `(i, i + 1, i + p - 1, i + p)` has multiplicative reduction, and when `k ≤ 2 p` the
  exponent divides the valuation of its discriminant.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §3.2, equations (11)–(13), Lemma 3.4, and the
  second case of the proof of Lemma 4.1.
-/

public section

namespace TauCeti.ProgressionPowers

open WeierstrassCurve

variable (n d : ℤ) (j₁ i₁ i₂ j₂ : ℕ)

/-- The Frey curve `Y² = X (X² + 2 κ d X + κ A)` over `ℚ` of the quadruple `(j₁, i₁, i₂, j₂)`, where
`κ = j₁ j₂ - i₁ i₂` and `A = t_{j₁} t_{j₂}` is the product of the outer terms. -/
def quadrupleFreyCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ)
  a₃ := 0
  a₄ := ((quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂ : ℤ) : ℚ)
  a₆ := 0

@[simp] theorem quadrupleFreyCurve_a₁ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₁ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₂ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₂ =
    ((2 * quadrupleKappa j₁ i₁ i₂ j₂ * d : ℤ) : ℚ) := (rfl)

@[simp] theorem quadrupleFreyCurve_a₃ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₃ = 0 := (rfl)

@[simp] theorem quadrupleFreyCurve_a₄ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₄ =
    ((quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂ : ℤ) : ℚ) := (rfl)

@[simp] theorem quadrupleFreyCurve_a₆ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).a₆ = 0 := (rfl)

variable {n d j₁ i₁ i₂ j₂}

/-- **The discriminant of the Frey curve of an equal-sum quadruple is `-64 κ³ A² B`.** -/
theorem quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      ((-64 * quadrupleKappa j₁ i₁ i₂ j₂ ^ 3 * progressionPairProduct n d j₁ j₂ ^ 2 *
          progressionPairProduct n d i₁ i₂ : ℤ) : ℚ) := by
  have key := progressionPairProduct_sub_progressionPairProduct (n := n) (d := d) hs
  rw [Δ, b₂, b₄, b₆, b₈]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄, quadrupleFreyCurve_a₆]
  push_cast
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  linear_combination
    (-64 * (quadrupleKappa j₁ i₁ i₂ j₂ : ℚ) ^ 3 * (progressionPairProduct n d j₁ j₂ : ℚ) ^ 2) * key'

/-- The `c₄` of the Frey curve of a quadruple is `16 κ (4 κ d² - 3 A)`. -/
theorem quadrupleFreyCurve_c₄ :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).c₄ =
      ((16 * quadrupleKappa j₁ i₁ i₂ j₂ * (4 * quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 -
          3 * progressionPairProduct n d j₁ j₂) : ℤ) : ℚ) := by
  rw [c₄, b₂, b₄]
  simp only [quadrupleFreyCurve_a₁, quadrupleFreyCurve_a₂, quadrupleFreyCurve_a₃,
    quadrupleFreyCurve_a₄]
  push_cast
  ring

/-- **The Frey curve of an equal-sum quadruple with nonzero outer and inner products and `κ ≠ 0` is
elliptic.** -/
theorem isElliptic_quadrupleFreyCurve (hs : i₁ + i₂ = j₁ + j₂)
    (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ≠ 0) (hA : progressionPairProduct n d j₁ j₂ ≠ 0)
    (hB : progressionPairProduct n d i₁ i₂ ≠ 0) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  rw [isElliptic_iff, quadrupleFreyCurve_Δ hs, isUnit_iff_ne_zero, Int.cast_ne_zero]
  simp [hκ, hA, hB]

variable {k ℓ : ℕ} {y : ℤ}

/-- **The Frey curve of an equal-sum quadruple of a primitive solution is elliptic.** -/
theorem PrimitiveSolution.isElliptic_quadrupleFreyCurve (hS : PrimitiveSolution n d k y ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).IsElliptic := by
  obtain ⟨hj₁, hi₁, hi₂, hj₂, -⟩ := (mem_equalSumQuadruples ..).mp hm
  exact ProgressionPowers.isElliptic_quadrupleFreyCurve (add_eq_of_mem_equalSumQuadruples hm)
    (quadrupleKappa_ne_zero hm) (hS.progressionPairProduct_ne_zero hj₁ hj₂)
    (hS.progressionPairProduct_ne_zero hi₁ hi₂)

/-! ### Valuations of the discriminant -/

/-- At an odd prime, when the discriminant of the Frey curve of an equal-sum quadruple is nonzero,
its valuation is `3 v_p(κ) + 2 v_p(A) + v_p(B)`. -/
theorem padicValRat_quadrupleFreyCurve_Δ (hs : i₁ + i₂ = j₁ + j₂) {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hΔ : (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ ≠ 0) :
    padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ =
      3 * padicValInt p (quadrupleKappa j₁ i₁ i₂ j₂) +
        2 * padicValInt p (progressionPairProduct n d j₁ j₂) +
        padicValInt p (progressionPairProduct n d i₁ i₂) := by
  rw [quadrupleFreyCurve_Δ hs] at hΔ ⊢
  generalize progressionPairProduct n d j₁ j₂ = a at hΔ ⊢
  generalize progressionPairProduct n d i₁ i₂ = b at hΔ ⊢
  generalize quadrupleKappa j₁ i₁ i₂ j₂ = κ at hΔ ⊢
  have hκ : κ ≠ 0 := by rintro rfl; simp at hΔ
  have ha : a ≠ 0 := by rintro rfl; simp at hΔ
  have hb : b ≠ 0 := by rintro rfl; simp at hΔ
  have h64 : padicValRat p 64 = 0 := by
    rw [show (64 : ℚ) = 2 ^ 6 by norm_num]
    exact_mod_cast padicValRat.prime_pow_eq_zero Nat.prime_two hp2 _
  push_cast
  simp [padicValRat.mul, h64, hκ, ha, hb]

/-- **At a prime at least the length and prime to `κ`, the exponent of a primitive progression
power divides the valuation of the discriminant of the Frey curve of each equal-sum
quadruple.** -/
theorem dvd_padicValRat_quadrupleFreyCurve_Δ (hgcd : n.gcd d = 1)
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ)
    (hm : (j₁, i₁, i₂, j₂) ∈ equalSumQuadruples k) {p : ℕ} (hp : p.Prime) (hk : k ≤ p)
    (hκ : ¬ (p : ℤ) ∣ quadrupleKappa j₁ i₁ i₂ j₂) :
    (ℓ : ℤ) ∣ padicValRat p (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ := by
  have := Fact.mk hp
  obtain ⟨hj₁, hi₁, hi₂, hj₂, hji, hii, hij, -⟩ := (mem_equalSumQuadruples ..).mp hm
  rcases eq_or_ne (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).Δ 0 with h0 | h0
  · simp [h0]
  rw [padicValRat_quadrupleFreyCurve_Δ (add_eq_of_mem_equalSumQuadruples hm) (by omega) h0,
    padicValInt.eq_zero_of_not_dvd hκ, Nat.cast_zero, mul_zero, zero_add]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
    (dvd_padicValInt_progressionPairProduct hgcd hprod hp hk hj₁ hj₂)) _)
    (Int.natCast_dvd_natCast.mpr
      (dvd_padicValInt_progressionPairProduct hgcd hprod hp hk hi₁ hi₂))

/-! ### Reduction at odd primes -/

section Reduction

open IsDedekindDomain

variable (n d j₁ i₁ i₂ j₂) in
/-- The integral equation `Y² = X (X² + 2 κ d X + κ A)` of the Frey curve of a quadruple. -/
private def quadrupleFreyModel : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 2 * quadrupleKappa j₁ i₁ i₂ j₂ * d
  a₃ := 0
  a₄ := quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂
  a₆ := 0

variable (n d j₁ i₁ i₂ j₂) in
private theorem quadrupleFreyCurve_eq_baseChange :
    quadrupleFreyCurve n d j₁ i₁ i₂ j₂ = (quadrupleFreyModel n d j₁ i₁ i₂ j₂).baseChange ℚ := by
  ext <;> simp [quadrupleFreyModel, baseChange]

/-- The discriminant of the integral model is `64 κ³ A² (κ d² - A)`. -/
private theorem quadrupleFreyModel_Δ_eq :
    (quadrupleFreyModel n d j₁ i₁ i₂ j₂).Δ = 64 * quadrupleKappa j₁ i₁ i₂ j₂ ^ 3 *
      progressionPairProduct n d j₁ j₂ ^ 2 *
        (quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 - progressionPairProduct n d j₁ j₂) := by
  simp only [quadrupleFreyModel, Δ, b₂, b₄, b₆, b₈]
  ring

/-- For an equal-sum quadruple, the discriminant of the integral model is `-64 κ³ A² B`. -/
private theorem quadrupleFreyModel_Δ (hs : i₁ + i₂ = j₁ + j₂) :
    (quadrupleFreyModel n d j₁ i₁ i₂ j₂).Δ = -64 * quadrupleKappa j₁ i₁ i₂ j₂ ^ 3 *
      progressionPairProduct n d j₁ j₂ ^ 2 * progressionPairProduct n d i₁ i₂ := by
  rw [quadrupleFreyModel_Δ_eq, ← progressionPairProduct_sub_progressionPairProduct hs]
  ring

/-- The `c₄` of the integral model is `16 κ (4 κ d² - 3 A)`. -/
private theorem quadrupleFreyModel_c₄ :
    (quadrupleFreyModel n d j₁ i₁ i₂ j₂).c₄ = 16 * quadrupleKappa j₁ i₁ i₂ j₂ *
      (4 * quadrupleKappa j₁ i₁ i₂ j₂ * d ^ 2 - 3 * progressionPairProduct n d j₁ j₂) := by
  simp only [quadrupleFreyModel, c₄, b₂, b₄]
  ring

/-- A prime ideal of `ℤ` contains the discriminant of the integral model of the Frey curve of a
quadruple exactly when it contains `2 κ A B`. -/
private theorem quadrupleFreyModel_Δ_mem_iff (hs : i₁ + i₂ = j₁ + j₂) {P : Ideal ℤ} [P.IsPrime] :
    (quadrupleFreyModel n d j₁ i₁ i₂ j₂).Δ ∈ P ↔ 2 * quadrupleKappa j₁ i₁ i₂ j₂ *
      progressionPairProduct n d j₁ j₂ * progressionPairProduct n d i₁ i₂ ∈ P := by
  have hP : P.IsPrime := ‹_›
  rw [quadrupleFreyModel_Δ hs, show (-64 : ℤ) = -(2 ^ 6) by norm_num]
  simp only [hP.mul_mem_iff_mem_or_mem, hP.pow_mem_iff_mem 2 two_pos,
    hP.pow_mem_iff_mem 3 (by norm_num), hP.pow_mem_iff_mem 6 (by norm_num), neg_mem_iff]

/-- In a primitive progression, a prime ideal of `ℤ` containing `d` contains no product of two
terms: it would contain a term, hence the initial term `n`. -/
private theorem progressionPairProduct_notMem (hgcd : n.gcd d = 1) {P : Ideal ℤ} [hP : P.IsPrime]
    (hd : d ∈ P) (r s : ℕ) : progressionPairProduct n d r s ∉ P := by
  have hn (t : ℕ) (ht : n.progressionTerm d t ∈ P) : n ∈ P := by
    simpa [Int.progressionTerm_def] using P.sub_mem ht (P.mul_mem_left t hd)
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  intro hA
  rw [progressionPairProduct_def] at hA
  have hn' := (hP.mem_or_mem hA).elim (hn r) (hn s)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr
    (huw ▸ P.add_mem (P.mul_mem_left u hn') (P.mul_mem_left w hd)))

/-- For a primitive progression, a prime ideal of `ℤ` containing neither `2` nor `κ` does not
contain both the discriminant `64 κ³ A² (κ d² - A)` and the `c₄ = 16 κ (4 κ d² - 3 A)` of the
integral model: it would contain `κ d²`, hence `d`, and `A`. -/
private theorem quadrupleFreyModel_Δ_notMem_or_c₄_notMem (hgcd : n.gcd d = 1) {P : Ideal ℤ}
    [hP : P.IsPrime] (hv : (2 : ℤ) ∉ P) (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ∉ P) :
    (quadrupleFreyModel n d j₁ i₁ i₂ j₂).Δ ∉ P ∨ (quadrupleFreyModel n d j₁ i₁ i₂ j₂).c₄ ∉ P := by
  set κ := quadrupleKappa j₁ i₁ i₂ j₂
  set A := progressionPairProduct n d j₁ j₂
  have h2 (m : ℕ) : (2 : ℤ) ^ m ∉ P := fun h ↦ hv (hP.mem_of_pow_mem m h)
  have hκ3 : κ ^ 3 ∉ P := fun h ↦ hκ (hP.mem_of_pow_mem 3 h)
  rw [or_iff_not_and_not, not_not, not_not, quadrupleFreyModel_Δ_eq, quadrupleFreyModel_c₄]
  rintro ⟨hΔ, hc₄⟩
  have hc : 4 * κ * d ^ 2 - 3 * A ∈ P := (hP.mem_or_mem hc₄).resolve_left fun h ↦
    (hP.mem_or_mem h).elim (by simpa using h2 4) hκ
  -- `P` contains `A` or `κ d² - A`, and in either case `κ d²`
  have hΔ' : A ∈ P ∨ κ * d ^ 2 - A ∈ P := by
    rcases hP.mem_or_mem hΔ with h | h
    · rcases hP.mem_or_mem h with h | h
      · exact ((hP.mem_or_mem h).elim (by simpa using h2 6) hκ3).elim
      · exact Or.inl (hP.mem_of_pow_mem 2 h)
    · exact Or.inr h
  have hκd : κ * d ^ 2 ∈ P := by
    rcases hΔ' with h | h
    · have h4 : 2 ^ 2 * (κ * d ^ 2) ∈ P := by
        have := P.add_mem hc (P.mul_mem_left 3 h)
        rwa [sub_add_cancel, show (4 : ℤ) * κ * d ^ 2 = 2 ^ 2 * (κ * d ^ 2) by ring] at this
      exact (hP.mem_or_mem h4).resolve_left (h2 2)
    · have := P.sub_mem hc (P.mul_mem_left 3 h)
      rwa [show 4 * κ * d ^ 2 - 3 * A - 3 * (κ * d ^ 2 - A) = κ * d ^ 2 by ring] at this
  have hd : d ∈ P := hP.mem_of_pow_mem 2 ((hP.mem_or_mem hκd).resolve_left hκ)
  refine progressionPairProduct_notMem hgcd hd j₁ j₂ ?_
  rcases hΔ' with h | h
  · exact h
  · simpa using P.sub_mem hκd h

variable {v : HeightOneSpectrum ℤ}

/-- **The Frey curve of an equal-sum quadruple has good reduction at a prime exactly when the
prime divides none of `2`, `κ`, `A`, `B`.** -/
theorem hasGoodReduction_quadrupleFreyCurve_iff (hs : i₁ + i₂ = j₁ + j₂) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).HasGoodReduction (Localization.AtPrime v.asIdeal) ↔
      2 * quadrupleKappa j₁ i₁ i₂ j₂ * progressionPairProduct n d j₁ j₂ *
        progressionPairProduct n d i₁ i₂ ∉ v.asIdeal := by
  rw [quadrupleFreyCurve_eq_baseChange, hasGoodReduction_baseChange_iff_Δ_notMem,
    quadrupleFreyModel_Δ_mem_iff hs]

/-- **At an odd prime not dividing `κ`, the Frey curve of an equal-sum quadruple of a primitive
progression has multiplicative reduction exactly when the prime divides `A B`.** A prime
dividing both the discriminant and `c₄` would divide `A` and `d`, hence also the initial
term `n`. -/
theorem hasMultiplicativeReduction_quadrupleFreyCurve_iff (hs : i₁ + i₂ = j₁ + j₂)
    (hgcd : n.gcd d = 1) (hv : (2 : ℤ) ∉ v.asIdeal)
    (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ∉ v.asIdeal) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).HasMultiplicativeReduction
        (Localization.AtPrime v.asIdeal) ↔
      progressionPairProduct n d j₁ j₂ * progressionPairProduct n d i₁ i₂ ∈ v.asIdeal := by
  have hΔ := quadrupleFreyModel_Δ_mem_iff hs (n := n) (d := d) (P := v.asIdeal)
  rw [mul_assoc, mul_assoc, v.isPrime.mul_mem_iff_mem_or_mem, or_iff_right hv,
    v.isPrime.mul_mem_iff_mem_or_mem, or_iff_right hκ] at hΔ
  rw [quadrupleFreyCurve_eq_baseChange,
    hasMultiplicativeReduction_baseChange_iff_Δ_mem_and_c₄_notMem, hΔ, and_iff_left_iff_imp]
  exact fun hAB ↦ (quadrupleFreyModel_Δ_notMem_or_c₄_notMem hgcd hv hκ).resolve_left
    (not_not.mpr (hΔ.mpr hAB))

/-- **The Frey curve of a quadruple of a primitive progression is semistable at every odd prime
not dividing `κ`**: its reduction there is good or multiplicative. -/
theorem hasGoodReduction_or_hasMultiplicativeReduction_quadrupleFreyCurve (hgcd : n.gcd d = 1)
    (hv : (2 : ℤ) ∉ v.asIdeal) (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ∉ v.asIdeal) :
    (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).HasGoodReduction (Localization.AtPrime v.asIdeal) ∨
      (quadrupleFreyCurve n d j₁ i₁ i₂ j₂).HasMultiplicativeReduction
        (Localization.AtPrime v.asIdeal) := by
  rw [quadrupleFreyCurve_eq_baseChange, hasGoodReduction_baseChange_iff_Δ_notMem,
    hasMultiplicativeReduction_baseChange_iff_Δ_mem_and_c₄_notMem]
  by_cases hΔ : (quadrupleFreyModel n d j₁ i₁ i₂ j₂).Δ ∈ v.asIdeal
  · exact Or.inr ⟨hΔ, (quadrupleFreyModel_Δ_notMem_or_c₄_notMem hgcd hv hκ).resolve_left
      (not_not.mpr hΔ)⟩
  · exact Or.inl hΔ

/-- **The Frey curve of a quadruple of a primitive progression is minimal at every odd prime not
dividing `κ`.** -/
theorem isMinimal_quadrupleFreyCurve (hgcd : n.gcd d = 1) (hv : (2 : ℤ) ∉ v.asIdeal)
    (hκ : quadrupleKappa j₁ i₁ i₂ j₂ ∉ v.asIdeal) :
    IsMinimal (Localization.AtPrime v.asIdeal) (quadrupleFreyCurve n d j₁ i₁ i₂ j₂) :=
  (hasGoodReduction_or_hasMultiplicativeReduction_quadrupleFreyCurve hgcd hv hκ).elim
    (·.toIsMinimal) (·.toIsMinimal)

/-! ### The quadruples of a half-interval prime -/

variable {i p : ℕ}

/-- The quadruple `(i, i + 1, i + p - 1, i + p)` has `κ = 1 - p`, which a prime `p` does not
divide. -/
private theorem not_dvd_quadrupleKappa_add_sub_one (hp : p.Prime) :
    ¬ (p : ℤ) ∣ quadrupleKappa i (i + 1) (i + p - 1) (i + p) := by
  have hκ : quadrupleKappa i (i + 1) (i + p - 1) (i + p) = 1 - p := by
    rw [quadrupleKappa_def]
    push_cast [Nat.cast_sub (by have := hp.one_le; omega : 1 ≤ i + p)]
    ring
  rw [hκ]
  intro h
  have h1 : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using dvd_add h (dvd_refl (p : ℤ))
  exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))

/-- If `p` divides `tᵢ` but not `d`, it divides neither `t_{i+1} ≡ d` nor `t_{i+p-1} ≡ -d`, so it
does not divide the inner product `B` of the quadruple `(i, i + 1, i + p - 1, i + p)`. -/
private theorem not_dvd_progressionPairProduct_add_one_add_sub_one (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ d) (hi : (p : ℤ) ∣ n.progressionTerm d i) :
    ¬ (p : ℤ) ∣ progressionPairProduct n d (i + 1) (i + p - 1) := by
  rw [progressionPairProduct_def]
  refine (Nat.prime_iff_prime_int.mp hp).not_dvd_mul (fun h ↦ hd ?_) (fun h ↦ hd ?_)
  · have : d = n.progressionTerm d (i + 1) - n.progressionTerm d i := by
      simp only [Int.progressionTerm_def]
      push_cast
      ring
    rw [this]
    exact dvd_sub h hi
  · have : d = n.progressionTerm d i + p * d - n.progressionTerm d (i + p - 1) := by
      simp only [Int.progressionTerm_def]
      push_cast [Nat.cast_sub (by have := hp.one_le; omega : 1 ≤ i + p)]
      ring
    rw [this]
    exact dvd_sub (dvd_add hi (dvd_mul_right _ _)) h

/-- **At a prime `p ≠ 2` dividing `tᵢ` but not `d`, the Frey curve of the quadruple
`(i, i + 1, i + p - 1, i + p)` has multiplicative reduction** at the height-one prime `(p)` of
`ℤ`. The prime divides `A = tᵢ t_{i+p}`, hence the discriminant, but none of `2`, `κ = 1 - p` and
`d`, so it does not divide `c₄ = 16 κ (4 κ d² - 3 A)`. -/
theorem hasMultiplicativeReduction_quadrupleFreyCurve_of_dvd (hp2 : p ≠ 2)
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) (hd : ¬ (p : ℤ) ∣ d)
    (hi : (p : ℤ) ∣ n.progressionTerm d i) :
    (quadrupleFreyCurve n d i (i + 1) (i + p - 1) (i + p)).HasMultiplicativeReduction
      (Localization.AtPrime v.asIdeal) := by
  -- `(p)` is a nonzero prime ideal, so `p` is prime
  have hpZ : Prime (p : ℤ) := by
    have hp0 : (p : ℤ) ≠ 0 := fun h ↦ v.ne_bot (by rw [hv, h, Ideal.span_singleton_eq_bot])
    exact (Ideal.span_singleton_prime hp0).mp (hv ▸ v.isPrime)
  have hp := Nat.prime_iff_prime_int.mpr hpZ
  have h2 (m : ℕ) : ¬ (p : ℤ) ∣ 2 ^ m := by exact_mod_cast hp.not_dvd_two_pow hp2 m
  have hκ := not_dvd_quadrupleKappa_add_sub_one (i := i) hp
  have hA : (p : ℤ) ∣ progressionPairProduct n d i (i + p) := by
    rw [progressionPairProduct_def]
    exact dvd_mul_of_dvd_left hi _
  -- `p` does not divide `4 κ d²`, hence not `4 κ d² - 3 A`
  have hκd : ¬ (p : ℤ) ∣ 4 * quadrupleKappa i (i + 1) (i + p - 1) (i + p) * d ^ 2 :=
    hpZ.not_dvd_mul (hpZ.not_dvd_mul (by simpa using h2 2) hκ) fun h ↦ hd (hpZ.dvd_of_dvd_pow h)
  rw [quadrupleFreyCurve_eq_baseChange,
    hasMultiplicativeReduction_baseChange_iff_Δ_mem_and_c₄_notMem, quadrupleFreyModel_c₄,
    quadrupleFreyModel_Δ_eq, hv, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hA two_ne_zero) _) _,
    hpZ.not_dvd_mul (hpZ.not_dvd_mul (by simpa using h2 4) hκ) fun hsub ↦ hκd ?_⟩
  simpa using dvd_add hsub (dvd_mul_of_dvd_right hA 3)

/-- **At a prime `p ≠ 2` with `k ≤ 2 p` dividing `tᵢ` but not `d`, the exponent of a progression
power divides the valuation of the discriminant of the Frey curve of the quadruple
`(i, i + 1, i + p - 1, i + p)`**, which is `2 v_p(A)`. -/
theorem dvd_padicValRat_quadrupleFreyCurve_Δ_of_dvd
    (hprod : ∏ r ∈ Finset.range k, n.progressionTerm d r = y ^ ℓ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : ¬ (p : ℤ) ∣ d) (hi : (p : ℤ) ∣ n.progressionTerm d i) (hk : k ≤ 2 * p)
    (hik : i + p < k) :
    (ℓ : ℤ) ∣ padicValRat p (quadrupleFreyCurve n d i (i + 1) (i + p - 1) (i + p)).Δ := by
  have := Fact.mk hp
  have hs : i + 1 + (i + p - 1) = i + (i + p) := by
    have := hp.one_le
    omega
  rcases eq_or_ne (quadrupleFreyCurve n d i (i + 1) (i + p - 1) (i + p)).Δ 0 with h0 | h0
  · simp [h0]
  rw [padicValRat_quadrupleFreyCurve_Δ hs hp2 h0,
    padicValInt.eq_zero_of_not_dvd (not_dvd_quadrupleKappa_add_sub_one hp),
    padicValInt.eq_zero_of_not_dvd (not_dvd_progressionPairProduct_add_one_add_sub_one hp hd hi),
    Nat.cast_zero, mul_zero, zero_add, add_zero]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
    (dvd_padicValInt_progressionPairProduct_add_of_le_two_mul hprod hp hd hk hik)) _

end Reduction

end TauCeti.ProgressionPowers
