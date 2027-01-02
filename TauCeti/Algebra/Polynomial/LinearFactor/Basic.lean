/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.Ring

/-!
# The linear factor `X - C x`, and its reverse

Linear factors, scalar factorizations, and the full power of a root factor.
Over a linearly ordered division ring, a polynomial of degree at most one has values of the same
strict sign at two points exactly when it has no root in the closed interval between them.

The remainder theorem holds over any ring at a point `c` that commutes with the coefficients: the
remainder of `p` modulo `X - C c` is `p.eval c`. The proof passes to the centralizer of `c`, where
`c` is central.

The *reversed* factor `C x - X` — the shape that arises as `x - θ` in `AdjoinRoot f` — has degree
`1` over a nontrivial ring, like `X - C x` itself, which is the form Mathlib states.

A polynomial of degree at most one has root `x` exactly when it is `C γ * (X - C x)` for a
single scalar `γ`. Writing it as `C a * X + C b`, the root condition gives `a * x + b = 0`,
which identifies the constant term and factors the polynomial. This works over noncommutative
rings, with the scalar factor on the left.

Over a commutative ring, factoring out the full multiplicity of a root of a nonzero polynomial
leaves a cofactor that does not vanish at the root.

Over any semiring, the Hasse derivative of order `k + 1` of `a * g`, for a polynomial `a` of degree
at most one, is `a` times that of `g` plus `derivative a` times the Hasse derivative of `g` of order
`k`. For `a = X - C r` over a ring the second term is the Hasse derivative of `g` of order `k`.

A Hasse derivative of order `k` lowers the power of a polynomial `q` that is a left factor of a
polynomial by at most `k`, provided `q` commutes with its own Hasse derivatives of order at most
`k`. This holds over any commutative semiring, and for `q = X - C r` over any ring. Over a field,
`f ^ N` therefore divides `f ^ ℓ * hasseDeriv ℓ (f ^ N * B)`, and the quotient is linear in `B`.

## Main results

* `Polynomial.modByMonic_X_sub_C_eq_C_eval_of_commute`: the remainder theorem over any ring, at
  a point commuting with the coefficients.
* `Polynomial.natDegree_C_sub_X`: the reversed linear factor `C x - X` has degree `1` over a
  nontrivial ring.
* `Polynomial.trailingCoeff_X_sub_C`: the lowest nonzero coefficient of `X - C a` is `-a` for
  `a ≠ 0`.
* `Polynomial.one_sub_C_mul_X_ne_zero`: the linear factor `1 - C c * X`, with constant
  coefficient `1`, is nonzero over a nontrivial ring.
* `Polynomial.coeff_zero_prod_one_sub_C_mul_X`, `Polynomial.prod_one_sub_C_mul_X_ne_zero`: a finite
  product of such factors over a commutative ring has constant coefficient `1`, and so is nonzero
  if the ring is nontrivial.
* `Polynomial.X_sub_C_mul_X_sub_C_eq_iff`: two products of monic linear factors over a
  noncommutative ring agree if and only if their sums and products of constant terms agree.
* `Polynomial.aeval_X_sq_sub_C_mul_X_add_C_eq_zero_iff`: if `s` and `p` map to `x + z` and `x * z`
  in a commutative algebra without zero divisors, then the roots of `X ^ 2 - C s * X + C p` there
  are exactly `x` and `z`.
* `Polynomial.isRoot_iff_exists_eq_C_mul_X_sub_C_of_natDegree_le_one`: a polynomial of
  `natDegree ≤ 1` has root `x` if and only if it is `C γ * (X - C x)` for some `γ`.
* `Polynomial.eval_mul_pos_iff_of_natDegree_le_one`: over a linearly ordered division ring, a
  polynomial of degree at most one has values of the same strict sign at two points if and only if
  it has no root in the closed interval `Set.uIcc` between them.
* `Polynomial.derivative_root_factors`: over a commutative ring, factor the derivative of a
  polynomial with two root powers.
* `Polynomial.hasseDeriv_succ_mul_of_natDegree_le_one`, `Polynomial.hasseDeriv_succ_X_sub_C_mul`:
  the Leibniz rule for Hasse derivatives of a polynomial with a left factor of degree at most one,
  over any semiring, and of a polynomial with left factor `X - C r`, over any ring.
* `Polynomial.pow_sub_dvd_hasseDeriv_of_pow_dvd_of_commute`: if `q ^ n` is a left factor of `p`
  and `q` commutes with its Hasse derivatives of order at most `k`, then `q ^ (n - k)` is a left
  factor of the Hasse derivative of `p` of order `k`, over any semiring.
* `Polynomial.pow_sub_dvd_hasseDeriv_of_pow_dvd`,
  `Polynomial.X_sub_C_pow_sub_dvd_hasseDeriv_of_pow_dvd`: its cases over a commutative semiring,
  and for `q = X - C r` over any ring.
* `Polynomial.hasseDerivCofactor`, `Polynomial.pow_mul_hasseDerivCofactor`,
  `Polynomial.natDegree_hasseDerivCofactor_le`: over a field, the exact quotient
  `f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N` as a linear map of `B`, and its degree bound
  `ℓ * f.natDegree + B.natDegree`.
* `Polynomial.pow_mul_pow_mul_hasseDeriv_div_pow`: the exactness of that division, as a simp
  lemma.
* `Polynomial.IsRoot.exists_eq_pow_succ_mul`: if `x` is a root of a nonzero polynomial over a
  commutative ring, factor out a positive power of `X - C x`, leaving a cofactor nonzero at `x`.
* `Polynomial.rootMultiplicity_add_eq_left_of_dvd`: adding to a nonzero polynomial a multiple of a
  power of `X - C x` higher than its root multiplicity at `x` leaves that multiplicity unchanged.
* `Polynomial.rootMultiplicity_neg`: negating a polynomial leaves its root multiplicities
  unchanged.

## Provenance

The forward direction of `isRoot_iff_exists_eq_C_mul_X_sub_C_of_natDegree_le_one` generalizes
the commutative-ring result adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, revision `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean`.
Its consumer is the `x - T` descent map of
`TauCeti/AlgebraicGeometry/EllipticCurve/MordellWeil/XSubT.lean`, where it pins down the line
through a `2`-torsion point.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- The remainder theorem over a noncommutative ring: dividing `p` by `X - C c` leaves the
remainder `p.eval c`, provided `c` commutes with every coefficient of `p`. This generalizes
`Polynomial.modByMonic_X_sub_C_eq_C_eval`, which assumes a commutative ring. -/
theorem modByMonic_X_sub_C_eq_C_eval_of_commute {p : R[X]} {c : R}
    (hc : ∀ n, Commute (p.coeff n) c) : p %ₘ (X - C c) = C (p.eval c) := by
  nontriviality R
  -- Over the centralizer `S` of `c` the element `c` is central, and `p` has coefficients in `S`.
  let S := Subring.centralizer ({c} : Set R)
  let c' : S := ⟨c, Subring.mem_centralizer_iff.mpr (by simp)⟩
  obtain ⟨p, rfl⟩ : ∃ q : S[X], q.map S.subtype = p :=
    (mem_lifts p).mp <| (lifts_iff_coeff_lifts p).mpr fun n =>
    ⟨⟨p.coeff n, Subring.mem_centralizer_iff.mpr (by simpa using (hc n).symm.eq)⟩, rfl⟩
  have hc' (s : S) : Commute c' s := Subtype.ext <| by
    rw [Subring.coe_mul, Subring.coe_mul]
    exact Subring.mem_centralizer_iff.mp s.property c rfl
  have key : p %ₘ (X - C c') = C (p.eval c') := by
    have hd := degree_modByMonic_lt p (monic_X_sub_C c')
    rw [degree_X_sub_C] at hd
    have hr := eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hd)
    have he := congrArg (eval c') (modByMonic_add_div p (X - C c'))
    rw [hr] at he
    simp only [eval_add, eval_C, sub_mul, X_mul, eval_sub, eval_mul_X, eval_C_mul, (hc' _).eq,
      sub_self, add_zero] at he
    rw [hr, he]
  -- Map `key` back along the inclusion `S → R`, which sends `c'` to `c`.
  have hc'c : S.subtype c' = c := rfl
  have h := congrArg (map S.subtype) key
  rwa [map_modByMonic _ (monic_X_sub_C c'), Polynomial.map_sub, map_X, map_C, map_C,
    ← eval_map_apply, hc'c] at h

/-- Over a nontrivial ring, the reversed linear polynomial `C x - X` has degree `1`, like
`X - C x`. -/
@[simp]
theorem natDegree_C_sub_X [Nontrivial R] (x : R) :
    (C x - X).natDegree = 1 := by
  rw [natDegree_sub, natDegree_X_sub_C]

/-- Over a nontrivial ring, the linear polynomial `1 - C c * X` is nonzero, its constant coefficient
being `1`. -/
theorem one_sub_C_mul_X_ne_zero [Nontrivial R] (c : R) : (1 - C c * X : R[X]) ≠ 0 :=
  fun h => by simpa using congrArg (·.coeff 0) h

/-- Over a commutative ring, a finite product `∏ i ∈ s, (1 - a i X)` has constant term one. -/
@[simp]
theorem coeff_zero_prod_one_sub_C_mul_X {ι A : Type*} [CommRing A] (s : Finset ι) (a : ι → A) :
    (∏ i ∈ s, (1 - C (a i) * X)).coeff 0 = 1 := by
  simp [coeff_zero_prod]

/-- Over a nontrivial commutative ring, a finite product `∏ i ∈ s, (1 - a i X)` is nonzero. -/
theorem prod_one_sub_C_mul_X_ne_zero {ι A : Type*} [CommRing A] [Nontrivial A] (s : Finset ι)
    (a : ι → A) : ∏ i ∈ s, (1 - C (a i) * X) ≠ 0 := fun h ↦ by
  simpa [h] using coeff_zero_prod_one_sub_C_mul_X s a

/-- The lowest nonzero coefficient of `X - C a` is `-a` when `a ≠ 0`. -/
theorem trailingCoeff_X_sub_C {a : R} (ha : a ≠ 0) : (X - C a).trailingCoeff = -a := by
  rw [trailingCoeff_eq_coeff_zero] <;> simp [ha]

/-- The expansion of a product of two monic linear factors over a noncommutative ring. -/
theorem X_sub_C_mul_X_sub_C (a b : R) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [sub_mul, mul_sub, mul_sub, X_mul_C, ← C_mul, C_add, add_mul, pow_two]
  abel

/-- Two products of monic linear factors over a noncommutative ring agree if and only if the sums
and the products of their constant terms agree. -/
theorem X_sub_C_mul_X_sub_C_eq_iff {a b c d : R} :
    (X - C a) * (X - C b) = (X - C c) * (X - C d) ↔ a + b = c + d ∧ a * b = c * d := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [X_sub_C_mul_X_sub_C, X_sub_C_mul_X_sub_C, h₁, h₂]⟩
  rw [X_sub_C_mul_X_sub_C, X_sub_C_mul_X_sub_C] at h
  exact ⟨by simpa [coeff_X_pow, coeff_C, -neg_add_rev] using congrArg (·.coeff 1) h,
    by simpa [coeff_X_pow, coeff_C] using congrArg (·.coeff 0) h⟩

/-- If `s` and `p` map to the sum `x + z` and the product `x * z` in a commutative algebra without
zero divisors, then the roots of the monic quadratic `X ^ 2 - C s * X + C p` in that algebra are
exactly `x` and `z`. -/
theorem aeval_X_sq_sub_C_mul_X_add_C_eq_zero_iff {S A : Type*} [CommRing S] [CommRing A]
    [NoZeroDivisors A] [Algebra S A] {s p : S} {x z : A} (hs : algebraMap S A s = x + z)
    (hp : algebraMap S A p = x * z) (y : A) :
    aeval y (X ^ 2 - C s * X + C p) = 0 ↔ y = x ∨ y = z := by
  have h : y ^ 2 - (x + z) * y + x * z = (y - x) * (y - z) := by ring
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, hs, hp, h, mul_eq_zero,
    sub_eq_zero]

/-- A polynomial of degree at most one has the root `x` if and only if it is a left scalar
multiple of `X - C x`, over any ring. -/
lemma isRoot_iff_exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]}
    (hdeg : p.natDegree ≤ 1) {x : R} : p.IsRoot x ↔ ∃ γ, p = C γ * (X - C x) := by
  refine ⟨fun hx => ?_, fun ⟨γ, hγ⟩ => by simp [hγ]⟩
  obtain ⟨a, b, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hx' : a * x + b = 0 := by
    simpa only [IsRoot, hp, eval_add, eval_C_mul, eval_C, eval_X] using hx
  refine ⟨a, ?_⟩
  rw [hp, mul_sub, ← C_mul, eq_neg_of_add_eq_zero_right hx', map_neg, sub_eq_add_neg]

/-- A root of a nonzero polynomial over a commutative ring factors out with positive multiplicity
and a cofactor that does not vanish at the root. -/
theorem IsRoot.exists_eq_pow_succ_mul {A : Type*} [CommRing A] {p : A[X]} {a : A}
    (ha : p.IsRoot a) (hp : p ≠ 0) :
    ∃ m : ℕ, ∃ q : A[X], p = (X - C a) ^ (m + 1) * q ∧ q.eval a ≠ 0 := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr ha).ne'
  exact ⟨m, q, by simpa only [hm] using hq, fun h => hn (dvd_iff_isRoot.mpr h)⟩

/-- Adding a multiple of a power of `X - C a` higher than the root multiplicity at `a` of a nonzero
polynomial does not change that multiplicity. -/
theorem rootMultiplicity_add_eq_left_of_dvd {p q : R[X]} {a : R}
    (hp : p ≠ 0) (hq : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ q) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a := by
  have hpq : p + q ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, dvd_neg] at hq
    exact pow_rootMultiplicity_not_dvd hp a hq
  refine le_antisymm ?_ ?_
  · rw [rootMultiplicity_le_iff hpq]
    intro h
    exact pow_rootMultiplicity_not_dvd hp a (by simpa using dvd_sub h hq)
  · apply (le_rootMultiplicity_iff hpq).mpr
    exact dvd_add (pow_rootMultiplicity_dvd p a) ((pow_dvd_pow _ (Nat.le_succ _)).trans hq)

/-- Negating a polynomial does not change its root multiplicity at any point. -/
@[simp]
theorem rootMultiplicity_neg (p : R[X]) (a : R) :
    (-p).rootMultiplicity a = p.rootMultiplicity a := by
  classical
  simp [rootMultiplicity_eq_multiplicity, multiplicity_neg]

/-- A polynomial of degree at most one takes values of the same strict sign at two points if and
only if it has no root in the closed interval between them, over a linearly ordered division
ring. -/
theorem eval_mul_pos_iff_of_natDegree_le_one {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} (hdeg : p.natDegree ≤ 1) {a b : K} :
    0 < p.eval a * p.eval b ↔ ∀ x ∈ Set.uIcc a b, p.eval x ≠ 0 := by
  -- Both sides are symmetric in `a` and `b`, so it suffices to treat `a ≤ b`.
  wlog hab : a ≤ b generalizing a b
  · simpa only [Set.uIcc_comm, mul_pos_iff, and_comm] using this (le_of_not_ge hab)
  rw [Set.uIcc_of_le hab]
  obtain ⟨α, β, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  simp only [eval_add, eval_C_mul, eval_X, eval_C]
  rcases eq_or_ne α 0 with rfl | hα
  · simp only [zero_mul, zero_add, mul_self_pos]
    exact ⟨fun h _ _ => h, fun h => h a ⟨le_rfl, hab⟩⟩
  -- The polynomial is `α * (X - C r)` for its unique root `r`.
  have hfac (t : K) : α * t + β = α * (t - -(α⁻¹ * β)) := by
    rw [sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ hα]
  generalize -(α⁻¹ * β) = r at hfac
  simp only [hfac, ne_eq, mul_eq_zero, hα, false_or, sub_eq_zero, Set.mem_Icc]
  -- Left multiplication by `α ≠ 0` preserves or reverses both signs at once.
  have key {γ : K} (hγ : 0 < γ) :
      0 < γ * (a - r) * (γ * (b - r)) ↔ 0 < (a - r) * (b - r) := by
    have hu (u : K) : (0 < γ * u ↔ 0 < u) ∧ (γ * u < 0 ↔ u < 0) :=
      ⟨mul_pos_iff_of_pos_left hγ, by simpa using mul_lt_mul_iff_right₀ hγ (b := u) (c := 0)⟩
    simp only [mul_pos_iff, (hu _).1, (hu _).2]
  have hsign : 0 < α * (a - r) * (α * (b - r)) ↔ 0 < (a - r) * (b - r) := by
    rcases hα.lt_or_gt with h | h
    · simpa only [neg_mul, mul_neg, neg_neg] using key (neg_pos.2 h)
    · exact key h
  rw [hsign, mul_pos_iff, sub_pos, sub_pos, sub_neg, sub_neg]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩) x ⟨hax, hxb⟩ rfl
    exacts [hax.not_gt h, hxb.not_gt h]
  · intro h
    rcases lt_or_ge r a with hra | har
    · exact .inl ⟨hra, hra.trans_le hab⟩
    · have hbr : b < r := lt_of_not_ge fun hrb => h r ⟨har, hrb⟩ rfl
      exact .inr ⟨hab.trans_lt hbr, hbr⟩

/-- Over a commutative ring, factor the derivative of a polynomial with two root powers, removing
one factor from each power. -/
theorem derivative_root_factors {A : Type*} [CommRing A] (a b : A) (m n : ℕ) (r : A[X]) :
    ((X - C a) ^ (m + 1) * ((X - C b) ^ (n + 1) * r)).derivative =
      (X - C a) ^ m * (X - C b) ^ n *
        (C ((m : A) + 1) * (X - C b) * r + C ((n : A) + 1) * (X - C a) * r +
          (X - C a) * (X - C b) * r.derivative) := by
  simp only [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one]
  simp only [pow_succ]
  ring

/-- The Leibniz rule for Hasse derivatives of a polynomial with a left factor `a` of degree at most
one: `D⁽ᵏ⁺¹⁾ (a * g) = a * D⁽ᵏ⁺¹⁾ g + a' * D⁽ᵏ⁾ g`. Only the Hasse derivatives of `a` of order at
most one contribute. -/
theorem hasseDeriv_succ_mul_of_natDegree_le_one {S : Type*} [Semiring S] {a : S[X]}
    (ha : a.natDegree ≤ 1) (k : ℕ) (g : S[X]) :
    hasseDeriv (k + 1) (a * g) = a * hasseDeriv (k + 1) g + derivative a * hasseDeriv k g := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, k)]
  · simp
  · rintro ⟨_ | i, j⟩ hij hne
    · simp_all
    · simp [hasseDeriv_eq_zero_of_lt_natDegree a (i + 1 + 1) (by omega)]
  · simp

/-- The Leibniz rule for Hasse derivatives of a polynomial with left factor `X - C r`:
`D⁽ᵏ⁺¹⁾ ((X - C r) * g) = (X - C r) * D⁽ᵏ⁺¹⁾ g + D⁽ᵏ⁾ g`. This is the polynomial analogue of
`PowerSeries.hasseDeriv_succ_X_sub_C_mul`. -/
theorem hasseDeriv_succ_X_sub_C_mul (k : ℕ) (r : R) (g : R[X]) :
    hasseDeriv (k + 1) ((X - C r) * g) = (X - C r) * hasseDeriv (k + 1) g + hasseDeriv k g := by
  simpa using hasseDeriv_succ_mul_of_natDegree_le_one (natDegree_X_sub_C_le r) k g

/-- If `q ^ n` is a left factor of `p` and `q` commutes with its own Hasse derivatives of order at
most `k`, then `q ^ (n - k)` is a left factor of the Hasse derivative of `p` of order `k`. Only
these orders occur in the Leibniz rule for the order-`k` derivative. This is the analogue of
`Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd` for Hasse derivatives. That result only
gives the divisibility for `k !` times the Hasse derivative, and the factor `k !` cannot in general
be cancelled. -/
theorem pow_sub_dvd_hasseDeriv_of_pow_dvd_of_commute {S : Type*} [Semiring S] {p q : S[X]} {n : ℕ}
    (k : ℕ) (hq : ∀ i ≤ k, Commute q (hasseDeriv i q)) (h : q ^ n ∣ p) :
    q ^ (n - k) ∣ hasseDeriv k p := by
  obtain ⟨s, rfl⟩ := h
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, hasseDeriv_mul]
    refine Finset.dvd_sum fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have hjk : ij.2 ≤ k := by omega
    obtain ⟨t, ht⟩ := ih ij.2 fun i hi => hq i (hi.trans hjk)
    rw [ht, ← mul_assoc]
    rcases Nat.eq_zero_or_pos ij.1 with h0 | h0
    · -- In order zero the factor `q` itself joins the power.
      rw [h0, hasseDeriv_zero', ← pow_succ']
      exact (pow_dvd_pow q (by omega)).trans (dvd_mul_right _ _)
    · -- In positive order the derivative of `q` moves past the power, losing one factor `q`.
      rw [((hq ij.1 (by omega)).pow_left (n - ij.2)).symm.eq, mul_assoc]
      exact (pow_dvd_pow q (by omega)).trans (dvd_mul_right _ _)

/-- If `q ^ n` divides `p`, then `q ^ (n - k)` divides the Hasse derivative of `p` of order `k`.
This is the analogue of `Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd` for Hasse
derivatives. That result only gives the divisibility for `k !` times the Hasse derivative, and the
factor `k !` cannot in general be cancelled. -/
theorem pow_sub_dvd_hasseDeriv_of_pow_dvd {S : Type*} [CommSemiring S] {p q : S[X]} {n : ℕ}
    (k : ℕ) (h : q ^ n ∣ p) : q ^ (n - k) ∣ hasseDeriv k p :=
  pow_sub_dvd_hasseDeriv_of_pow_dvd_of_commute k (fun _ _ => Commute.all _ _) h

/-- If `(X - C r) ^ n` is a left factor of `p`, then `(X - C r) ^ (n - k)` is a left factor of the
Hasse derivative of `p` of order `k`, over any ring. -/
theorem X_sub_C_pow_sub_dvd_hasseDeriv_of_pow_dvd {p : R[X]} {r : R} {n : ℕ} (k : ℕ)
    (h : (X - C r) ^ n ∣ p) : (X - C r) ^ (n - k) ∣ hasseDeriv k p := by
  refine pow_sub_dvd_hasseDeriv_of_pow_dvd_of_commute k (fun i _ => ?_) h
  -- The Hasse derivatives of `X - C r` are `X - C r`, `1` and then `0`.
  rcases i with _ | _ | i
  · simp
  · simp
  · simp [hasseDeriv_eq_zero_of_lt_natDegree _ _ ((natDegree_X_sub_C_le r).trans_lt
      (by omega : 1 < i + 2))]

section Cofactor

variable {K : Type*} [Field K]

/-- The cofactor of `f ^ N` in `f ^ ℓ * hasseDeriv ℓ (f ^ N * B)`, as a `K`-linear map of `B`: the
polynomial `f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N` (`Polynomial.hasseDerivCofactor_apply`).
By `Polynomial.pow_sub_dvd_hasseDeriv_of_pow_dvd` the division is exact
(`Polynomial.pow_mul_hasseDerivCofactor`). If `f ^ N = 0`, the map is zero, because the division
by `0` gives `0`. -/
noncomputable def hasseDerivCofactor (f : K[X]) (N ℓ : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (C (f ^ N).leadingCoeff⁻¹) ∘ₗ
    divByMonicHom (f ^ N * C (f ^ N).leadingCoeff⁻¹) ∘ₗ LinearMap.mulLeft K (f ^ ℓ) ∘ₗ
      hasseDeriv ℓ ∘ₗ LinearMap.mulLeft K (f ^ N)

/-- `Polynomial.hasseDerivCofactor f N ℓ B` is `f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N`. -/
@[simp]
theorem hasseDerivCofactor_apply (f : K[X]) (N ℓ : ℕ) (B : K[X]) :
    hasseDerivCofactor f N ℓ B = f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N := by
  simp [hasseDerivCofactor, div_def]

/-- The division of `f ^ ℓ * hasseDeriv ℓ (f ^ N * B)` by `f ^ N` is exact:
`f ^ N * (f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N) = f ^ ℓ * hasseDeriv ℓ (f ^ N * B)`.
This is the simp normal form of `Polynomial.pow_mul_hasseDerivCofactor` after
`Polynomial.hasseDerivCofactor_apply`, so `simp` proves that identity. -/
@[simp]
theorem pow_mul_pow_mul_hasseDeriv_div_pow (f : K[X]) (N ℓ : ℕ) (B : K[X]) :
    f ^ N * (f ^ ℓ * hasseDeriv ℓ (f ^ N * B) / f ^ N) = f ^ ℓ * hasseDeriv ℓ (f ^ N * B) := by
  rcases eq_or_ne (f ^ N) 0 with hN | hN
  · simp [hN]
  -- `f ^ N` divides `f ^ ℓ * f ^ (N - ℓ)`, and `f ^ (N - ℓ)` divides the Hasse derivative.
  have hdvd : f ^ N ∣ f ^ ℓ * hasseDeriv ℓ (f ^ N * B) := by
    refine (pow_dvd_pow f (by omega : N ≤ ℓ + (N - ℓ))).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (pow_sub_dvd_hasseDeriv_of_pow_dvd ℓ (dvd_mul_right _ _))
  exact EuclideanDomain.mul_div_cancel' hN hdvd

/-- The characteristic identity of `Polynomial.hasseDerivCofactor`:
`f ^ N * hasseDerivCofactor f N ℓ B = f ^ ℓ * hasseDeriv ℓ (f ^ N * B)`. It determines the map
when `f ^ N ≠ 0`. It is not a simp lemma: `Polynomial.hasseDerivCofactor_apply` rewrites its
left side first, and `Polynomial.pow_mul_pow_mul_hasseDeriv_div_pow` closes the result. -/
theorem pow_mul_hasseDerivCofactor (f : K[X]) (N ℓ : ℕ) (B : K[X]) :
    f ^ N * hasseDerivCofactor f N ℓ B = f ^ ℓ * hasseDeriv ℓ (f ^ N * B) := by
  simp

/-- `Polynomial.hasseDerivCofactor f N ℓ B` has degree at most `ℓ * f.natDegree + B.natDegree`. -/
theorem natDegree_hasseDerivCofactor_le (f : K[X]) (N ℓ : ℕ) (B : K[X]) :
    (hasseDerivCofactor f N ℓ B).natDegree ≤ ℓ * f.natDegree + B.natDegree := by
  rcases eq_or_ne (f ^ N) 0 with hN | hN
  · simp [hN]
  by_cases hG : hasseDerivCofactor f N ℓ B = 0
  · simp [hG]
  have h := congrArg natDegree (pow_mul_hasseDerivCofactor f N ℓ B)
  rw [natDegree_mul hN hG, natDegree_pow] at h
  have h₁ := natDegree_mul_le (p := f ^ ℓ) (q := hasseDeriv ℓ (f ^ N * B))
  have h₂ := natDegree_hasseDeriv_le (f ^ N * B) ℓ
  have h₃ := natDegree_mul_le (p := f ^ N) (q := B)
  rw [natDegree_pow] at h₁ h₃
  omega

end Cofactor

/-- Over a commutative ring, `X - C c` is not associated to `X` when `c ≠ 0`. -/
theorem not_associated_X_sub_C_X {K : Type*} [CommRing K]
     {c : K} (hc : c ≠ 0) : ¬ Associated (X - C c) X := by
  intro h; have hr := dvd_iff_isRoot.mp h.dvd; simp [IsRoot.def, hc] at hr

end Polynomial

end
