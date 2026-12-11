/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.AddCharacter.LiftTrace
public import TauCeti.NumberTheory.KloostermanSum.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.Analysis.SpecificLimits.PowerSum
import TauCeti.NumberTheory.KloostermanSum.BinaryCurve
import TauCeti.NumberTheory.KloostermanSum.DiscriminantCurve
import TauCeti.NumberTheory.KloostermanSum.LSeries
import TauCeti.NumberTheory.KloostermanSum.PointCount

/-!
# Weil's bound for untwisted Kloosterman sums

Let `F` be a finite field with `q` elements and `ψ` a nontrivial additive character of `F`.
For `a, b ∈ F`, not both zero, the untwisted Kloosterman sum
`K(a, b) = ∑_{x ∈ Fˣ} ψ(a x + b x⁻¹)` satisfies Weil's bound `|K(a, b)| ≤ 2 √q`. In odd
characteristic and for `a, b ≠ 0` this file proves more: the two reciprocal roots `ω₁, ω₂` of the
`L`-polynomial `1 + K(a, b) T + q T²` both have absolute value `√q`.

In odd characteristic the proof is Stepanov's elementary method. By
`TauCeti.abs_natCard_pow_sub_eq_mul_add_div_sub_le`, the curve `y ^ q - y = a z + b / z` has
`#E - 1 + O(√#E)` points with `z ≠ 0` over every finite extension `E` of `F`, with an implied
constant depending only on `q`. Character orthogonality writes the error term as minus the sum of
the lifted Kloosterman sums of the characters `ψ_t(x) = ψ(t x)`, `t ∈ Fˣ`. If `E` has degree `n`
over `F`, the lifting relation turns this into the sum of the `n`-th powers of the reciprocal
roots of the `L`-polynomials of the sums `K(1, ψ_t; a, b)`. Since the bound holds for every `n`,
the power-sum lemma bounds every reciprocal root by `√q`, and the product `ω₁ ω₂ = q` forces
equality. In characteristic two the bound is `TauCeti.norm_kloostermanSum_one_le_of_char_two`.

## Main results

* `TauCeti.norm_sum_kloostermanSum_one_mulShift_liftTrace_le`: the sum over `t ∈ Fˣ` of the
  lifted Kloosterman sums of `ψ_t` to a finite extension `E` is at most `(40 q + 25) √#E` in
  absolute value.
* `TauCeti.norm_eq_sqrt_card_of_add_eq_neg_kloostermanSum_one`: in odd characteristic, the
  reciprocal roots of the `L`-polynomial of an untwisted Kloosterman sum with nonzero
  frequencies have absolute value `√q`.
* `TauCeti.norm_kloostermanSum_one_le`: Weil's bound `|K(a, b)| ≤ 2 √q` over every finite field,
  for nontrivial `ψ` and `(a, b) ≠ (0, 0)`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  §11.7.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, §5.5.
-/

public section

namespace TauCeti

open scoped Classical in
/-- **The error term of the Kloosterman curve.** Let `F` be a finite field of characteristic
different from two with `q` elements, `ψ` a nontrivial additive character and `a, b ∈ F` nonzero.
Over every finite extension `E` of `F`, the untwisted Kloosterman sums of the characters
`x ↦ ψ(t Tr_{E/F} x)`, `t ∈ Fˣ`, at `a, b` add up to at most `(40 q + 25) √#E` in absolute
value. Up to sign, this sum is the deviation of the number of points of
`y ^ q - y = a z + b / z`, `z ≠ 0`, from `#E - 1`. -/
theorem norm_sum_kloostermanSum_one_mulShift_liftTrace_le {F : Type*} [Field F] [Fintype F]
    [NeZero (2 : F)] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (E : Type*) [Field E] [Finite E] [Algebra F E] :
    ‖∑ t : F with t ≠ 0, kloostermanSum 1 ((ψ.mulShift t).liftTrace E) (algebraMap F E a)
      (algebraMap F E b)‖ ≤ (40 * Fintype.card F + 25) * √(Nat.card E) := by
  let := Fintype.ofFinite E
  have : NeZero (2 : E) := ⟨fun h ↦ NeZero.ne (2 : F)
    ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h]))⟩
  have : NeZero (Monoid.exponent (Eˣ ⧸ (powMonoidHom 1 : Eˣ →* Eˣ).range) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let := Fintype.ofFinite (MulChar F ℂ)
  -- Character orthogonality writes the point count as `#E - 1` plus the sum of Kloosterman sums.
  have hcount := natCard_sigma_pow_card_sub_eq_sum_kloostermanSum_liftNorm (R := ℂ) hψ
    (algebraMap F E a) (algebraMap F E b) (d := 1) (one_dvd _)
  have hone (g : MulChar F ℂ → ℂ) : ∑ χ : MulChar F ℂ with χ ^ 1 = 1, g χ = g 1 :=
    Finset.sum_eq_single_of_mem 1 (by simp) fun χ hχ hne ↦ absurd (by simpa using hχ) hne
  simp only [hone, MulChar.liftNorm_one] at hcount
  -- Stepanov's bound for the discriminant model bounds the deviation of the point count.
  have hN : Nat.card (Σ z : Eˣ, {y : E // y ^ Fintype.card F - y =
      algebraMap F E a * ((z ^ 1 : Eˣ) : E) + algebraMap F E b * (((z ^ 1)⁻¹ : Eˣ) : E)}) =
      Nat.card {p : Eˣ × E // p.2 ^ Fintype.card F - p.2 =
        algebraMap F E a * p.1 + algebraMap F E b / p.1} :=
    Nat.card_congr ((Equiv.sigmaCongrRight fun z ↦ Equiv.subtypeEquivRight fun y ↦ by
      simp [div_eq_mul_inv]).trans (Equiv.subtypeProdEquivSigmaSubtype
        fun (z : Eˣ) (y : E) ↦ y ^ Fintype.card F - y =
          algebraMap F E a * z + algebraMap F E b / z).symm)
  have hbound := abs_natCard_pow_sub_eq_mul_add_div_sub_le (E := E)
    (by rw [← map_natCast (algebraMap F E), FiniteField.cast_card_eq_zero, map_zero])
    ((_root_.map_ne_zero (algebraMap F E)).2 ha) ((_root_.map_ne_zero (algebraMap F E)).2 hb)
  rw [← hN] at hbound
  have hQ : 1 ≤ Nat.card E := Nat.card_pos
  rw [eq_sub_of_add_eq' hcount.symm, Nat.cast_sub hQ]
  exact_mod_cast hbound

/-- Every pair `(s, p)` of complex numbers is the sum and product of two complex numbers, the
roots of `X ^ 2 - s X + p`. -/
private theorem exists_add_eq_and_mul_eq (s p : ℂ) : ∃ x y : ℂ, x + y = s ∧ x * y = p := by
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare (discrim 1 (-s) p))
  obtain ⟨y, -, h⟩ := vieta_formula_quadratic (b := s) (c := p) (x := x) (by linear_combination hx)
  exact ⟨x, y, h⟩

open scoped Classical in
/-- If `r t` is a pair of reciprocal roots of the `L`-polynomial of `K(1, ψ_t; a, b)` for each
`t ≠ 0` and `r 0 = 0`, then the sum of the `n`-th powers of all these roots is `O(q ^ (n / 2))`:
over the extension of degree `n`, the lifting relation makes it minus the sum of lifted
Kloosterman sums. -/
private theorem norm_sum_pow_add_pow_le {F : Type*} [Field F] [Fintype F] [NeZero (2 : F)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {r : F → ℂ × ℂ}
    (hr0 : r 0 = 0)
    (hr : ∀ t ≠ 0, (r t).1 + (r t).2 = -kloostermanSum 1 (ψ.mulShift t) a b ∧
      (r t).1 * (r t).2 = Nat.card F)
    {n : ℕ} (hn : n ≠ 0) :
    ‖∑ t, ((r t).1 ^ n + (r t).2 ^ n)‖ ≤ (40 * Fintype.card F + 25) * √(Nat.card F) ^ n := by
  have : NeZero n := ⟨hn⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let E := FiniteField.Extension F (ringChar F) n
  have hlift (t : F) (ht : t ≠ 0) :
      kloostermanSum (1 : MulChar E ℂ) ((ψ.mulShift t).liftTrace E)
        (algebraMap F E a) (algebraMap F E b) = -((r t).1 ^ n + (r t).2 ^ n) := by
    have hψt : ψ.mulShift t ≠ 1 := AddChar.IsPrimitive.of_ne_one hψ ht
    have hunit : IsUnit (-b / a) := (div_ne_zero (neg_ne_zero.2 hb) ha).isUnit
    rw [← MulChar.liftNorm_one E (F := F), kloostermanSum_lift E 1 hψt (Or.inl ha) (hr t ht).1
      (by rw [MulChar.one_apply hunit, one_mul]; exact (hr t ht).2),
      FiniteField.finrank_extension]
  -- The roots at `t = 0` vanish, so only `t ≠ 0` contributes.
  have hsum : ∑ t, ((r t).1 ^ n + (r t).2 ^ n) = -∑ t : F with t ≠ 0,
      kloostermanSum (1 : MulChar E ℂ) ((ψ.mulShift t).liftTrace E) (algebraMap F E a)
        (algebraMap F E b) := by
    have hneg : ∑ t : F with t ≠ 0, -kloostermanSum (1 : MulChar E ℂ)
        ((ψ.mulShift t).liftTrace E) (algebraMap F E a) (algebraMap F E b) =
        ∑ t : F with t ≠ 0, ((r t).1 ^ n + (r t).2 ^ n) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hlift t (Finset.mem_filter.1 ht).2, neg_neg]
    rw [← Finset.sum_neg_distrib, hneg]
    refine (Finset.sum_filter_of_ne (p := fun t : F ↦ t ≠ 0) fun t _ h ↦ ?_).symm
    rintro rfl
    exact h (by simp [hr0, zero_pow hn])
  rw [hsum, norm_neg]
  refine (norm_sum_kloostermanSum_one_mulShift_liftTrace_le hψ ha hb E).trans_eq ?_
  -- `√(q ^ n) = √q ^ n`, since `√q ^ n * √q ^ n = q ^ n`.
  have hsqrt : √((Nat.card F : ℝ) ^ n) = √(Nat.card F : ℝ) ^ n :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
      (by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)])
  rw [FiniteField.natCard_extension, Nat.cast_pow, hsqrt]

/-- **The reciprocal roots of the Kloosterman `L`-polynomial.** Let `F` be a finite field of
characteristic different from two with `q` elements, `ψ` a nontrivial additive character and
`a, b ∈ F` nonzero. If `ω₁ + ω₂ = -K(1, ψ; a, b)` and `ω₁ ω₂ = q`, that is, if
`1 + K(1, ψ; a, b) T + q T² = (1 - ω₁ T)(1 - ω₂ T)`, then `|ω₁| = √q`. -/
theorem norm_eq_sqrt_card_of_add_eq_neg_kloostermanSum_one {F : Type*} [Field F] [Finite F]
    [NeZero (2 : F)] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {ω₁ ω₂ : ℂ} (hadd : ω₁ + ω₂ = -kloostermanSum 1 ψ a b) (hmul : ω₁ * ω₂ = Nat.card F) :
    ‖ω₁‖ = √(Nat.card F) := by
  classical
  let := Fintype.ofFinite F
  set q := Nat.card F
  -- For each `t ≠ 0`, choose the reciprocal roots of the `L`-polynomial of `K(1, ψ_t; a, b)`,
  -- taking `ω₁, ω₂` at `t = 1` and the pair `(0, 0)` at `t = 0`.
  have hroots (t : F) : ∃ w : ℂ × ℂ, (t = 0 → w = 0) ∧ (t = 1 → w = (ω₁, ω₂)) ∧
      (t ≠ 0 → w.1 + w.2 = -kloostermanSum 1 (ψ.mulShift t) a b ∧ w.1 * w.2 = q) := by
    by_cases ht0 : t = 0
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd (ht0 ▸ h) zero_ne_one, fun h ↦ absurd ht0 h⟩
    by_cases ht1 : t = 1
    · subst ht1
      exact ⟨(ω₁, ω₂), fun h ↦ absurd h one_ne_zero, fun _ ↦ rfl, fun _ ↦
        ⟨by rw [AddChar.mulShift_one]; exact hadd, hmul⟩⟩
    obtain ⟨x, y, hxy⟩ := exists_add_eq_and_mul_eq (-kloostermanSum 1 (ψ.mulShift t) a b) q
    exact ⟨(x, y), fun h ↦ absurd h ht0, fun h ↦ absurd h ht1, fun _ ↦ hxy⟩
  choose r hr0 hr1 hr using hroots
  -- The power-sum lemma bounds every root, and `‖ω₁‖ ‖ω₂‖ = q` forces equality.
  have hle (i : F ⊕ F) : ‖Sum.elim (fun t ↦ (r t).1) (fun t ↦ (r t).2) i‖ ≤ √q := by
    refine norm_le_of_norm_sum_pow_le (Real.sqrt_nonneg _) (n₀ := 1)
      (C := 40 * Fintype.card F + 25) (fun n hn ↦ ?_) i
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact norm_sum_pow_add_pow_le hψ ha hb (hr0 0 rfl) hr (by omega)
  have h1 : ‖ω₁‖ ≤ √q := by simpa [hr1 1 rfl] using hle (Sum.inl 1)
  have h2 : ‖ω₂‖ ≤ √q := by simpa [hr1 1 rfl] using hle (Sum.inr 1)
  have hprod : ‖ω₁‖ * ‖ω₂‖ = √q * √q := by
    rw [← norm_mul, hmul, Complex.norm_natCast, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hpos : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.card_pos)
  exact le_antisymm h1 (by nlinarith [norm_nonneg ω₁, norm_nonneg ω₂])

/-- **Weil's bound for untwisted Kloosterman sums.** Over a finite field `F` with `q` elements,
for a nontrivial additive character `ψ` and frequencies `a, b` not both zero,
`|K(1, ψ; a, b)| ≤ 2 √q`. -/
theorem norm_kloostermanSum_one_le {F : Type*} [Field F] [Finite F] {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum 1 ψ a b‖ ≤ 2 * √(Nat.card F) := by
  by_cases h2 : ringChar F = 2
  · have := ringChar.of_eq h2
    exact norm_kloostermanSum_one_le_of_char_two hψ hab
  have : NeZero (2 : F) := ⟨Ring.two_ne_zero h2⟩
  have h1 : (1 : ℝ) ≤ 2 * √(Nat.card F) := by
    have : (1 : ℝ) ≤ √(Nat.card F) :=
      Real.one_le_sqrt.2 (by exact_mod_cast (Nat.card_pos (α := F) : 1 ≤ Nat.card F))
    linarith
  -- If one frequency vanishes, the sum is `-1`.
  by_cases ha : a = 0
  · rw [ha, ← kloostermanSum_inv_comm, inv_one,
      kloostermanSum_one_zero_right hψ (hab.resolve_left (not_not.2 ha))]
    simpa using h1
  by_cases hb : b = 0
  · rw [hb, kloostermanSum_one_zero_right hψ ha]
    simpa using h1
  -- Otherwise the sum is minus the sum of two reciprocal roots of absolute value `√q`.
  obtain ⟨ω₁, ω₂, hadd, hmul⟩ := exists_add_eq_and_mul_eq (-kloostermanSum 1 ψ a b) (Nat.card F)
  have h₁ := norm_eq_sqrt_card_of_add_eq_neg_kloostermanSum_one hψ ha hb hadd hmul
  have h₂ := norm_eq_sqrt_card_of_add_eq_neg_kloostermanSum_one hψ ha hb
    ((add_comm _ _).trans hadd) ((mul_comm _ _).trans hmul)
  rw [← norm_neg, ← hadd]
  exact (norm_add_le _ _).trans (by rw [h₁, h₂, two_mul])

end TauCeti
