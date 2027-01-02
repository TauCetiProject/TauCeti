/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.NumberField.Frobenius
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.AlgEquiv

/-!
# The Rédei value

Let `a, b, c` be squarefree integers different from `1`, and `F` a conic field of `(a, b)` that is
minimally ramified (`TauCeti.IsMinRamified`), so that `F` is cyclic of degree four over
`K = ℚ(√(ab))`. Stevenhagen's Rédei symbol `[a, b, c] ∈ 𝔽₂` is the Artin symbol in
`Gal(F / ℚ(√a, √b)) ≅ 𝔽₂` of an ideal of `K` of norm `|c|`, multiplied by the Frobenius at
infinity when `c < 0`. For an admissible triple `(a, b, c)` the primes of `K` above a prime
`p ∣ c` have residue degree one and split in `ℚ(√a, √b)`, and `F` is Galois over `ℚ`, so this Artin
symbol is read off from residue degrees: it counts, modulo `2`, the primes `p ∣ c` whose primes in
`F` have residue degree greater than one, plus one when `c < 0` and `F` is not totally real. This
file defines that count for every number field `F` and every integer `c`, which is the form of the
Rédei symbol used in Tau Ceti, and the admissibility condition on `(a, b, c)`. The comparison with
the Artin symbol is not formalized here.

## Main definitions

* `TauCeti.splitDefect F p`: `0` when the primes of `F` above `p` have residue degree one over `ℚ`
  (read at one chosen prime, by `Ideal.inertiaDegIn`), and `1` otherwise.
* `TauCeti.archDefect F c`: `1` when `c < 0` and `F` is not totally real, and `0` otherwise.
* `TauCeti.redeiValue F c`: the sum of `TauCeti.splitDefect F p` over the primes `p ∣ c`, plus
  `TauCeti.archDefect F c`, in `ZMod 2`.
* `TauCeti.IsRedeiAdmissible a b c`: `a, b, c` are squarefree and different from `1`, the three
  conics `a x² + b y² = 1`, `a x² + c y² = 1`, `b x² + c y² = 1` have rational points, and the
  fundamental discriminants of `a`, `b`, `c` have no common prime factor.

## Main results

* `TauCeti.splitDefect_eq_zero_iff_inertiaDeg_eq_one`: for `F` Galois over `ℚ`, the split defect
  can be read off at any prime above `p`.
* `TauCeti.splitDefect_eq_zero_iff_of_isArithFrobAt`: the split defect at `p` vanishes exactly when
  a Frobenius element over an intermediate field is trivial, at an unramified prime that lies over
  a prime of residue degree one.
* `TauCeti.redeiValue_mul`: for coprime nonzero `c, c'`, the Rédei value at `c c'` is the sum of
  those at `c` and `c'`.
* `TauCeti.redeiValue_squarefreePart_mul`: the Rédei value is additive on square classes: for
  squarefree `c, c'`, its value at the squarefree part of `c c'` is the sum of those at `c` and
  `c'`.
* `TauCeti.redeiValue_one`, `TauCeti.redeiValue_neg_one_eq_zero_iff`: the value at `1` is `0`, and
  the value at `-1` is `0` exactly when `F` is totally real.
* `TauCeti.redeiValue_congr`: isomorphic Galois number fields have the same Rédei values.
* `TauCeti.IsRedeiAdmissible.swap_left`, `TauCeti.IsRedeiAdmissible.swap_right`: admissibility is
  invariant under all permutations of `(a, b, c)`.
* `TauCeti.IsRedeiAdmissible.not_isSquare_left`: the first entry of an admissible triple is not a
  square in `ℚ`.
* `TauCeti.IsRedeiAdmissible.pos_of_neg`: if the last entry of an admissible triple is negative,
  the other two are positive; together with the swap lemmas, at most one entry is negative.
* `TauCeti.IsRedeiAdmissible.not_dvd_of_dvd_of_dvd`: no natural number other than `1` divides
  all three entries of an admissible triple.
* `TauCeti.IsRedeiAdmissible.squarefreePart_mul`: if `(a, b, c)` and `(a, b', c)` are admissible, so
  is `(a, b'', c)`, for the squarefree part `b'' ≠ 1` of `b b'`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Definition 7.8 and Theorem 7.9;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open NumberField

namespace TauCeti

/-! ### The defects -/

section Defects

variable (F : Type*) [Field F]

/-- The *split defect* of a number field `F` at a rational prime `p`: `0` when the primes of `F`
above `p` have residue degree one over `ℚ`, and `1` otherwise. The residue degree is Mathlib's
`Ideal.inertiaDegIn`, the value at one chosen prime above `p`; when `F` is Galois over `ℚ` all
primes above `p` have this degree (`TauCeti.splitDefect_eq_zero_iff_inertiaDeg_eq_one`). -/
noncomputable def splitDefect (p : ℕ) : ZMod 2 :=
  if (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 F) = 1 then 0 else 1

open Classical in
/-- The *archimedean defect* of a field `F` at an integer `c`: `1` when `c < 0` and `F` is not
totally real, and `0` otherwise. -/
noncomputable def archDefect (c : ℤ) : ZMod 2 :=
  if c < 0 ∧ ¬IsTotallyReal F then 1 else 0

variable {F}

/-- The split defect vanishes exactly when the residue degree of `p` in `F` is one. -/
theorem splitDefect_eq_zero_iff {p : ℕ} :
    splitDefect F p = 0 ↔ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 F) = 1 := by
  unfold splitDefect
  split_ifs with h <;> simp [h]

/-- The split defect is one exactly when the residue degree of `p` in `F` is not one. -/
theorem splitDefect_eq_one_iff {p : ℕ} :
    splitDefect F p = 1 ↔ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 F) ≠ 1 := by
  unfold splitDefect
  split_ifs with h <;> simp [h]

/-- **The split defect at any prime.** For a number field `F` Galois over `ℚ` and a prime `P` of
`𝓞 F` above `p`, the split defect at `p` vanishes exactly when `P` has residue degree one. -/
theorem splitDefect_eq_zero_iff_inertiaDeg_eq_one [NumberField F] [IsGalois ℚ F] {p : ℕ}
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    splitDefect F p = 0 ↔ P.inertiaDeg ℤ = 1 := by
  rw [splitDefect_eq_zero_iff,
    Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P (F ≃ₐ[ℚ] F)]

/-- **The split defect as a Frobenius element.** Let `F` be a number field Galois over `ℚ`, let `K`
be a subfield, and let `Q` be a prime of `𝓞 F` above `p` that is unramified over `K` and lies over a
prime of `K` of residue degree one over `ℚ`. Then the split defect of `F` at `p` vanishes exactly
when a Frobenius element of `F / K` at `Q` is trivial. -/
theorem splitDefect_eq_zero_iff_of_isArithFrobAt [NumberField F] [IsGalois ℚ F] {K : Type*}
    [Field K] [Algebra K F] {p : ℕ} (Q : Ideal (𝓞 F)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (hf : (Q.under (𝓞 K)).inertiaDeg ℤ = 1) {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    splitDefect F p = 0 ↔ σ = 1 := by
  have : CharZero K := RingHom.charZero (algebraMap K F)
  have : NumberField K := NumberField.of_tower ℚ F K
  have : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one Q, Ideal.inertiaDeg_tower (Q.under (𝓞 K)) Q, hf,
    one_mul, ← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ, orderOf_eq_one_iff]

/-- The archimedean defect is one exactly when `c < 0` and `F` is not totally real. -/
theorem archDefect_eq_one_iff {c : ℤ} : archDefect F c = 1 ↔ c < 0 ∧ ¬IsTotallyReal F := by
  classical
  unfold archDefect
  split_ifs with h <;> simp [h]

/-- The archimedean defect vanishes exactly when `c ≥ 0` or `F` is totally real. -/
theorem archDefect_eq_zero_iff {c : ℤ} : archDefect F c = 0 ↔ 0 ≤ c ∨ IsTotallyReal F := by
  classical
  unfold archDefect
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_or, not_le]
    exact h
  · simp only [true_iff]
    rw [not_and_or, not_lt, not_not] at h
    exact h

/-- The archimedean defect vanishes at nonnegative integers. -/
@[simp]
theorem archDefect_of_nonneg {c : ℤ} (hc : 0 ≤ c) : archDefect F c = 0 :=
  archDefect_eq_zero_iff.mpr (Or.inl hc)

/-- The archimedean defect of a totally real field vanishes. -/
@[simp]
theorem archDefect_of_isTotallyReal [IsTotallyReal F] (c : ℤ) : archDefect F c = 0 :=
  archDefect_eq_zero_iff.mpr (Or.inr ‹_›)

/-- The archimedean defect is additive on nonzero integers: the sign of `c c'` is the product of
the signs of `c` and `c'`. -/
theorem archDefect_mul {c c' : ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    archDefect F (c * c') = archDefect F c + archDefect F c' := by
  by_cases hF : IsTotallyReal F
  · simp
  have key {d : ℤ} : archDefect F d = if d < 0 then 1 else 0 := by
    classical
    unfold archDefect
    simp [hF]
  simp only [key, mul_neg_iff]
  rcases hc.lt_or_gt with hc | hc <;> rcases hc'.lt_or_gt with hc' | hc' <;>
    simp [hc, hc', hc.le, hc'.le, not_lt.mpr, show (1 : ZMod 2) + 1 = 0 from rfl]

end Defects

/-! ### The Rédei value -/

section RedeiValue

variable (F : Type*) [Field F]

/-- The *Rédei value* of a number field `F` at an integer `c`: the number, modulo `2`, of primes
`p ∣ c` at which `F` has nonzero split defect, plus the archimedean defect of `F` at `c`. For an
admissible triple `(a, b, c)` (`TauCeti.IsRedeiAdmissible`) and `F` minimally ramified for `(a, b)`,
it is meant as the Rédei symbol `[a, b, c]`; for other `F` and `c` it is a junk value. -/
noncomputable def redeiValue (c : ℤ) : ZMod 2 :=
  (∑ p ∈ c.natAbs.primeFactors, splitDefect F p) + archDefect F c

variable {F}

/-- The defining unfolding of `TauCeti.redeiValue`. -/
theorem redeiValue_def (c : ℤ) :
    redeiValue F c = (∑ p ∈ c.natAbs.primeFactors, splitDefect F p) + archDefect F c :=
  (rfl)

/-- The Rédei value at `0` is `0`. -/
@[simp]
theorem redeiValue_zero : redeiValue F 0 = 0 := by
  simp [redeiValue_def]

/-- The Rédei value at `1` is `0`. -/
@[simp]
theorem redeiValue_one : redeiValue F 1 = 0 := by
  simp [redeiValue_def]

/-- The Rédei value at a prime `p` is the split defect of `F` at `p`. -/
@[simp]
theorem redeiValue_natCast_of_prime {p : ℕ} (hp : p.Prime) : redeiValue F p = splitDefect F p := by
  simp [redeiValue_def, hp.primeFactors]

/-- The Rédei value at `-1` is the archimedean defect at `-1`. -/
theorem redeiValue_neg_one : redeiValue F (-1) = archDefect F (-1) := by
  simp [redeiValue_def]

/-- The Rédei value at `-1` vanishes exactly when `F` is totally real. -/
theorem redeiValue_neg_one_eq_zero_iff : redeiValue F (-1) = 0 ↔ IsTotallyReal F := by
  rw [redeiValue_neg_one, archDefect_eq_zero_iff]
  simp

/-- **Multiplicativity on coprime integers.** For coprime nonzero integers `c` and `c'`, the Rédei
value at `c c'` is the sum of the Rédei values at `c` and at `c'`. -/
theorem redeiValue_mul {c c' : ℤ} (h : IsCoprime c c') (hc : c ≠ 0) (hc' : c' ≠ 0) :
    redeiValue F (c * c') = redeiValue F c + redeiValue F c' := by
  have hcop : c.natAbs.Coprime c'.natAbs := Int.isCoprime_iff_nat_coprime.mp h
  rw [redeiValue_def, redeiValue_def, redeiValue_def, Int.natAbs_mul, hcop.primeFactors_mul,
    Finset.sum_union hcop.disjoint_primeFactors, archDefect_mul hc hc']
  ring

/-- Negating a nonzero integer adds the Rédei value at `-1`. -/
theorem redeiValue_neg {c : ℤ} (hc : c ≠ 0) :
    redeiValue F (-c) = redeiValue F c + redeiValue F (-1) := by
  rw [← redeiValue_mul (isCoprime_one_right.neg_right) hc (by decide), mul_neg_one]

/-- **Additivity on square classes.** For squarefree integers `c` and `c'`, the Rédei value at the
squarefree part of `c c'` is the sum of the Rédei values at `c` and at `c'`. -/
theorem redeiValue_squarefreePart_mul {c c' : ℤ} (hc : Squarefree c) (hc' : Squarefree c') :
    redeiValue F ((c : ℚ) * c').squarefreePart = redeiValue F c + redeiValue F c' := by
  -- Write `c = u g` and `c' = u' g` with `g = gcd(c, c') > 0` and `u`, `u'` coprime.
  obtain ⟨g, u, u', hg, huu', rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left c' hc.ne_zero)
  have hcop : IsCoprime u u' := Int.isCoprime_iff_gcd_eq_one.mpr huu'
  have hcu := squarefree_mul_iff.mp hc
  have hcu' := squarefree_mul_iff.mp hc'
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hu0 : u ≠ 0 := hcu.2.1.ne_zero
  have hu'0 : u' ≠ 0 := hcu'.2.1.ne_zero
  -- The squarefree part of `c c' = u u' g²` is `u u'`.
  have hsq : ((u * g : ℤ) : ℚ) * ((u' * g : ℤ) : ℚ) = ((u * u' : ℤ) : ℚ) * (g : ℚ) ^ 2 := by
    push_cast
    ring
  have hsf : Squarefree (u * u') :=
    squarefree_mul_iff.mpr
      ⟨isRelPrime_iff_isCoprime.mpr hcop, hcu.2.1, hcu'.2.1⟩
  rw [hsq, Rat.squarefreePart_mul_sq _ (by exact_mod_cast hg.ne'),
    Rat.squarefreePart_intCast_of_squarefree hsf, redeiValue_mul hcop hu0 hu'0,
    redeiValue_mul (isRelPrime_iff_isCoprime.mp hcu.1) hu0 hg0,
    redeiValue_mul (isRelPrime_iff_isCoprime.mp hcu'.1) hu'0 hg0]
  -- The two copies of the value at `g` cancel in `ZMod 2`.
  linear_combination -CharTwo.add_self_eq_zero (redeiValue F g)

end RedeiValue

/-! ### Invariance under isomorphism -/

section Congr

variable {F F' : Type*} [Field F] [Field F'] [NumberField F] [CharZero F'] [IsGalois ℚ F]

/-- The split defect is an isomorphism invariant of Galois number fields. -/
theorem splitDefect_congr (e : F ≃ₐ[ℚ] F') (p : ℕ) : splitDefect F p = splitDefect F' p := by
  refine ZMod.eq_iff_eq_zero_iff.mpr ?_
  rw [splitDefect_eq_zero_iff, splitDefect_eq_zero_iff, Ideal.inertiaDegIn_congr
    (F ≃ₐ[ℚ] F) (RingOfIntegers.mapRingEquiv (e : F ≃+* F')).toIntAlgEquiv]

omit [NumberField F] [CharZero F'] [IsGalois ℚ F] in
/-- The archimedean defect is an isomorphism invariant. -/
theorem archDefect_congr (e : F ≃+* F') (c : ℤ) :
    archDefect F c = archDefect F' c := by
  have key : archDefect F c = 0 ↔ archDefect F' c = 0 := by
    rw [archDefect_eq_zero_iff, archDefect_eq_zero_iff, isTotallyReal_iff_ofRingEquiv e]
  exact ZMod.eq_iff_eq_zero_iff.mpr key

/-- **The Rédei value is an isomorphism invariant** of Galois number fields. -/
theorem redeiValue_congr (e : F ≃ₐ[ℚ] F') (c : ℤ) : redeiValue F c = redeiValue F' c := by
  rw [redeiValue_def, redeiValue_def, archDefect_congr (e : F ≃+* F'),
    Finset.sum_congr rfl fun p _ ↦ splitDefect_congr e p]

end Congr

/-! ### Admissible triples -/

/-- A triple `(a, b, c)` of integers is *Rédei admissible* when `a`, `b`, `c` are squarefree and
different from `1`, the three conics `a x² + b y² = 1`, `a x² + c y² = 1` and `b x² + c y² = 1`
have rational points, and the fundamental discriminants of `a`, `b` and `c` have greatest common
divisor `1`. The Rédei symbol `[a, b, c]` of an admissible triple is intended to be the Rédei value
`TauCeti.redeiValue F c` for a field `F` minimally ramified for `(a, b)`; its independence of the
choice of `F` is not proved here. -/
structure IsRedeiAdmissible (a b c : ℤ) : Prop where
  /-- The first entry is squarefree. -/
  squarefree₁ : Squarefree a
  /-- The second entry is squarefree. -/
  squarefree₂ : Squarefree b
  /-- The third entry is squarefree. -/
  squarefree₃ : Squarefree c
  /-- The first entry is not `1`. -/
  ne_one₁ : a ≠ 1
  /-- The second entry is not `1`. -/
  ne_one₂ : b ≠ 1
  /-- The third entry is not `1`. -/
  ne_one₃ : c ≠ 1
  /-- The conic `a x² + b y² = 1` has a rational point. -/
  conicSymbol_eq_one₁₂ : conicSymbol ℚ (a : ℚ) b = 1
  /-- The conic `a x² + c y² = 1` has a rational point. -/
  conicSymbol_eq_one₁₃ : conicSymbol ℚ (a : ℚ) c = 1
  /-- The conic `b x² + c y² = 1` has a rational point. -/
  conicSymbol_eq_one₂₃ : conicSymbol ℚ (b : ℚ) c = 1
  /-- The fundamental discriminants of `a`, `b` and `c` have greatest common divisor `1`. -/
  gcd_fundamentalDiscriminant_eq_one :
    Int.gcd (Int.gcd (Multiquadratic.fundamentalDiscriminant a)
      (Multiquadratic.fundamentalDiscriminant b) : ℤ) (Multiquadratic.fundamentalDiscriminant c) = 1

namespace IsRedeiAdmissible

variable {a b c : ℤ}

/-- Admissibility is symmetric in the first two entries. -/
theorem swap_left (h : IsRedeiAdmissible a b c) : IsRedeiAdmissible b a c where
  squarefree₁ := h.squarefree₂
  squarefree₂ := h.squarefree₁
  squarefree₃ := h.squarefree₃
  ne_one₁ := h.ne_one₂
  ne_one₂ := h.ne_one₁
  ne_one₃ := h.ne_one₃
  conicSymbol_eq_one₁₂ := by rw [conicSymbol_comm, h.conicSymbol_eq_one₁₂]
  conicSymbol_eq_one₁₃ := h.conicSymbol_eq_one₂₃
  conicSymbol_eq_one₂₃ := h.conicSymbol_eq_one₁₃
  gcd_fundamentalDiscriminant_eq_one := by
    rw [Int.gcd_comm (Multiquadratic.fundamentalDiscriminant b),
      h.gcd_fundamentalDiscriminant_eq_one]

/-- Admissibility is symmetric in the last two entries. -/
theorem swap_right (h : IsRedeiAdmissible a b c) : IsRedeiAdmissible a c b where
  squarefree₁ := h.squarefree₁
  squarefree₂ := h.squarefree₃
  squarefree₃ := h.squarefree₂
  ne_one₁ := h.ne_one₁
  ne_one₂ := h.ne_one₃
  ne_one₃ := h.ne_one₂
  conicSymbol_eq_one₁₂ := h.conicSymbol_eq_one₁₃
  conicSymbol_eq_one₁₃ := h.conicSymbol_eq_one₁₂
  conicSymbol_eq_one₂₃ := by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃]
  gcd_fundamentalDiscriminant_eq_one := by
    rw [Int.gcd_assoc, Int.gcd_comm (Multiquadratic.fundamentalDiscriminant c), ← Int.gcd_assoc,
      h.gcd_fundamentalDiscriminant_eq_one]

/-- The first entry of an admissible triple is not a square in `ℚ`. By
`TauCeti.IsRedeiAdmissible.swap_left` and `TauCeti.IsRedeiAdmissible.swap_right`, neither are the
others. -/
theorem not_isSquare_left (h : IsRedeiAdmissible a b c) : ¬IsSquare (a : ℚ) :=
  h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁

/-- **A negative last entry forces the others positive.** If the last entry of an admissible
triple is negative, the first two are positive: the conic `a x² + c y² = 1` has no real point when
`a, c < 0`. Together with `TauCeti.IsRedeiAdmissible.swap_left` and
`TauCeti.IsRedeiAdmissible.swap_right`, at most one entry of an admissible triple is negative. -/
theorem pos_of_neg (h : IsRedeiAdmissible a b c) (hc : c < 0) : 0 < a ∧ 0 < b := by
  have hc' : ¬(0 : ℚ) < c := by exact_mod_cast hc.not_gt
  exact ⟨by exact_mod_cast
      (pos_or_pos_of_conicSymbol_eq_one h.conicSymbol_eq_one₁₃).resolve_right hc',
    by exact_mod_cast
      (pos_or_pos_of_conicSymbol_eq_one h.conicSymbol_eq_one₂₃).resolve_right hc'⟩

/-- No natural number other than `1` divides all entries of an admissible triple. -/
theorem not_dvd_of_dvd_of_dvd (h : IsRedeiAdmissible a b c) {p : ℕ} (hp : p ≠ 1)
    (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) : ¬(p : ℤ) ∣ a := fun hpa ↦ by
  have hdvd := Int.dvd_coe_gcd
    (Int.dvd_coe_gcd (hpa.trans (Multiquadratic.dvd_fundamentalDiscriminant a))
      (hpb.trans (Multiquadratic.dvd_fundamentalDiscriminant b)))
    (hpc.trans (Multiquadratic.dvd_fundamentalDiscriminant c))
  rw [h.gcd_fundamentalDiscriminant_eq_one] at hdvd
  exact hp (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd)

/-- **Admissibility is multiplicative in the middle argument.** If `(a, b, c)` and `(a, b', c)` are
admissible and the squarefree part `b''` of `b b'` is not `1`, then `(a, b'', c)` is admissible. -/
theorem squarefreePart_mul {b' : ℤ} (h : IsRedeiAdmissible a b c) (h' : IsRedeiAdmissible a b' c)
    (hbb' : ((b : ℚ) * b').squarefreePart ≠ 1) :
    IsRedeiAdmissible a ((b : ℚ) * b').squarefreePart c := by
  have h0 : (b : ℚ) * b' ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr h.squarefree₂.ne_zero)
      (Int.cast_ne_zero.mpr h'.squarefree₂.ne_zero)
  have hsymbol {r : ℚ} (hb : conicSymbol ℚ r b = 1) (hb' : conicSymbol ℚ r b' = 1) :
      conicSymbol ℚ r ((b : ℚ) * b').squarefreePart = 1 := by
    obtain ⟨t, ht, hbt⟩ := Rat.exists_eq_squarefreePart_mul_sq h0
    have hsq : conicSymbol ℚ r (t⁻¹ ^ 2) = 1 :=
      conicSymbol_eq_one_of_isSquare_right r (pow_ne_zero 2 (inv_ne_zero ht)) (.sq t⁻¹)
    have := conicSymbol_mul_right_eq_one two_ne_zero
      (conicSymbol_mul_right_eq_one two_ne_zero hb hb') hsq
    rwa [hbt, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one] at this
  refine ⟨h.squarefree₁, Rat.squarefree_squarefreePart h0, h.squarefree₃, h.ne_one₁, hbb',
    h.ne_one₃, hsymbol h.conicSymbol_eq_one₁₂ h'.conicSymbol_eq_one₁₂, h.conicSymbol_eq_one₁₃,
    ?_, ?_⟩
  · rw [conicSymbol_comm]
    exact hsymbol (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃])
      (by rw [conicSymbol_comm, h'.conicSymbol_eq_one₂₃])
  · -- A common prime factor of the discriminants would be one for `(a, b, c)` or `(a, b', c)`.
    by_contra hgcd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    obtain ⟨hpab, hpc⟩ := Int.dvd_coe_gcd_iff.mp (Int.natCast_dvd_natCast.mpr hpdvd)
    obtain ⟨hpa, hpb⟩ := Int.dvd_coe_gcd_iff.mp hpab
    have key {d : ℤ} (hd : IsRedeiAdmissible a d c)
        (hpd : (p : ℤ) ∣ Multiquadratic.fundamentalDiscriminant d) : False := by
      have := Int.dvd_coe_gcd (Int.dvd_coe_gcd hpa hpd) hpc
      rw [hd.gcd_fundamentalDiscriminant_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this))
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_fundamentalDiscriminant_or_of_dvd_squarefreePart_mul
      hpb).elim (key h) (key h')

end IsRedeiAdmissible

/-! ### Examples -/

/-- The triple `(41, 5, -1)` is admissible: the conics `41 x² + 5 y² = 1`, `41 x² - y² = 1` and
`5 x² - y² = 1` have the points `(2/13, 1/13)`, `(5, 32)` and `(1, 2)`, and the fundamental
discriminants `41`, `5`, `-4` are coprime. -/
example : IsRedeiAdmissible 41 5 (-1) where
  squarefree₁ := (Int.prime_iff_natAbs_prime (k := 41)).mpr (by norm_num) |>.squarefree
  squarefree₂ := (Int.prime_iff_natAbs_prime (k := 5)).mpr (by norm_num) |>.squarefree
  squarefree₃ := (isUnit_neg_one (α := ℤ)).squarefree
  ne_one₁ := by decide
  ne_one₂ := by decide
  ne_one₃ := by decide
  conicSymbol_eq_one₁₂ := (conicSymbol_eq_one_iff _ _).mpr ⟨2 / 13, 1 / 13, by norm_num⟩
  conicSymbol_eq_one₁₃ := (conicSymbol_eq_one_iff _ _).mpr ⟨5, 32, by norm_num⟩
  conicSymbol_eq_one₂₃ := (conicSymbol_eq_one_iff _ _).mpr ⟨1, 2, by norm_num⟩
  gcd_fundamentalDiscriminant_eq_one := by
    rw [Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by decide),
      Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by decide),
      Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
    decide

end TauCeti
