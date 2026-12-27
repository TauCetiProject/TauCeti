/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# Total Chern polynomials of finite coefficient families

`TauCeti.chernPolynomial c` is the normalized polynomial `1 + c₁ t + ⋯ + cₐ tᵃ`.
Its coefficients vanish above `a`, and coefficient homomorphisms preserve this construction.
Its reflection `X^a + c₁ X^(a-1) + ⋯ + cₐ` is monic of degree `a`; it is the relation of the
projective bundle formula.
Products of these polynomials express the relations between elementary generators of
Grassmannian-type quotient algebras. The complete series of a difference alphabet is
`E(e,-t) / E(c,-t)`. A factorization of the Chern polynomials computes this series
and all its integer-indexed coefficients from the complementary family, without
inverting elements of the coefficient ring. The quotient `E(e,t) / E(c,t)` is unchanged when both
polynomials are multiplied by a common total Chern polynomial.

The generating-series convention is Macdonald, *Symmetric Functions and Hall
Polynomials*, Chapter I, (2.6′).

`TauCeti.elementaryCoefficient` extends the coefficient family to integer indices, with zero
at negative indices, for determinantal formulas in elementary generators.
-/

public section

noncomputable section

namespace TauCeti

/-- The total Chern polynomial `1 + c₁ t + ⋯ + cₐ tᵃ` of a finite coefficient family. -/
def chernPolynomial {R : Type*} [Semiring R] {a : ℕ} (c : Fin a → R) : Polynomial R :=
  open scoped Classical in Polynomial.ofFn (a + 1) (Fin.cons 1 c)

/-- The constant coefficient of a total Chern polynomial is one. -/
@[simp] theorem chernPolynomial_coeff_zero {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) : (chernPolynomial c).coeff 0 = 1 := by
  classical
  simp [chernPolynomial]

/-- The positive coefficients are the entries of the defining family. -/
@[simp] theorem chernPolynomial_coeff_succ {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) (i : Fin a) : (chernPolynomial c).coeff (i.val + 1) = c i := by
  classical
  rw [chernPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)]
  exact (Fin.cons_succ (α := fun _ ↦ R) 1 c i)

/-- Coefficients past the last Chern class vanish. -/
@[simp] theorem chernPolynomial_coeff_eq_zero {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) {i : ℕ} (hi : a < i) : (chernPolynomial c).coeff i = 0 := by
  classical
  exact Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)

/-- The total Chern polynomial of an empty family is one. -/
@[simp] theorem chernPolynomial_fin_zero {R : Type*} [Semiring R] (c : Fin 0 → R) :
    chernPolynomial c = 1 := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp [chernPolynomial_coeff_eq_zero _ (Nat.succ_pos i), Polynomial.coeff_one]

/-- A one-element Chern family gives a linear polynomial. -/
theorem chernPolynomial_fin_one {R : Type*} [Semiring R] (c : Fin 1 → R) :
    chernPolynomial c = 1 + Polynomial.C (c 0) * Polynomial.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simpa [Polynomial.coeff_one] using chernPolynomial_coeff_succ c (0 : Fin 1)
  · simp [chernPolynomial_coeff_eq_zero _ (by omega : 1 < n + 2), Polynomial.coeff_one]

/-- A family of vanishing positive Chern classes has total Chern polynomial one. -/
@[simp] theorem chernPolynomial_zero {R : Type*} [Semiring R] (a : ℕ) :
    chernPolynomial (fun _ : Fin a ↦ (0 : R)) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    by_cases hn : n < a
    · simp only [chernPolynomial_coeff_succ _ ⟨n, hn⟩, Polynomial.coeff_one,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    · simp only [chernPolynomial_coeff_eq_zero _ (by omega : a < n + 1),
        Polynomial.coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

/-- A total Chern polynomial has degree at most the length of its coefficient family. -/
theorem natDegree_chernPolynomial_le {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) : (chernPolynomial c).natDegree ≤ a := by
  classical
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (n := a + 1) (by omega) (Fin.cons 1 c))

/-- The leading coefficient `1` of the reflected total Chern polynomial
`X^k + c₁ X^(k-1) + ⋯ + c_k`. -/
theorem coeff_reflect_chernPolynomial_self {R : Type*} [Semiring R] {k : ℕ}
    (c : Fin k → R) : (Polynomial.reflect k (chernPolynomial c)).coeff k = 1 := by
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
    chernPolynomial_coeff_zero]

/-- The reflected total Chern polynomial `X^k + c₁ X^(k-1) + ⋯ + c_k` has degree at most `k`. -/
theorem natDegree_reflect_chernPolynomial_le {R : Type*} [Semiring R] {k : ℕ}
    (c : Fin k → R) : (Polynomial.reflect k (chernPolynomial c)).natDegree ≤ k :=
  Polynomial.natDegree_reflect_le.trans (max_le le_rfl (natDegree_chernPolynomial_le c))

/-- The reflected total Chern polynomial `X^k + c₁ X^(k-1) + ⋯ + c_k` is monic. -/
theorem monic_reflect_chernPolynomial {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) :
    (Polynomial.reflect k (chernPolynomial c)).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one k (natDegree_reflect_chernPolynomial_le c)
    (coeff_reflect_chernPolynomial_self c)

/-- The reflected total Chern polynomial `X^k + c₁ X^(k-1) + ⋯ + c_k` has degree `k`. -/
@[simp] theorem natDegree_reflect_chernPolynomial {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ}
    (c : Fin k → R) : (Polynomial.reflect k (chernPolynomial c)).natDegree = k :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_chernPolynomial_le c)
    (by rw [coeff_reflect_chernPolynomial_self]; exact one_ne_zero)

/-- Total Chern polynomials commute with coefficient homomorphisms. -/
@[simp] theorem _root_.RingHom.map_chernPolynomial {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {a : ℕ} (c : Fin a → R) :
    (chernPolynomial c).map f = chernPolynomial (fun i ↦ f (c i)) := by
  ext i
  rcases i with _ | i
  · simp
  · by_cases hi : i < a
    · rw [Polynomial.coeff_map, chernPolynomial_coeff_succ c ⟨i, hi⟩,
        chernPolynomial_coeff_succ _ ⟨i, hi⟩]
    · simp [Polynomial.coeff_map, chernPolynomial_coeff_eq_zero _ (by omega : a < i + 1)]

/-- A coefficient homomorphism preserves the convolution of two Chern coefficient families. -/
theorem _root_.RingHom.map_coeff_mul_chernPolynomial {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) {a b : ℕ}
    (c : Fin a → R) (d : Fin b → R) (n : ℕ) :
    f ((chernPolynomial c * chernPolynomial d).coeff n) =
      (chernPolynomial (fun i ↦ f (c i)) * chernPolynomial (fun j ↦ f (d j))).coeff n := by
  rw [← Polynomial.coeff_map, Polynomial.map_mul,
    f.map_chernPolynomial, f.map_chernPolynomial]

/-- If the `i`th Chern class has degree `(i+1) • d`, coefficient `n` of the total
Chern polynomial has degree `n • d`, including its constant and vanishing coefficients. -/
theorem coeff_chernPolynomial_mem {A S Γ : Type*} [Semiring A] [AddCommMonoid Γ]
    [SetLike S A] [AddSubmonoidClass S A] (𝒜 : Γ → S) [SetLike.GradedMonoid 𝒜]
    {a : ℕ} {c : Fin a → A} (d : Γ) (hc : ∀ i, c i ∈ 𝒜 ((i.val + 1) • d)) (n : ℕ) :
    (chernPolynomial c).coeff n ∈ 𝒜 (n • d) := by
  cases n with
  | zero => simpa using (SetLike.GradedOne.one_mem (A := 𝒜))
  | succ n =>
    by_cases hn : n < a
    · simpa only [chernPolynomial_coeff_succ c ⟨n, hn⟩] using hc ⟨n, hn⟩
    · rw [chernPolynomial_coeff_eq_zero _ (by omega : a < n + 1)]
      exact zero_mem _

/-- Convolution of two homogeneous Chern families adds their degrees. -/
theorem coeff_mul_chernPolynomial_mem {A S Γ : Type*} [Semiring A] [AddCommMonoid Γ]
    [SetLike S A] [AddSubmonoidClass S A] (𝒜 : Γ → S) [SetLike.GradedMonoid 𝒜]
    {a b : ℕ} {c : Fin a → A} {e : Fin b → A} (d : Γ)
    (hc : ∀ i, c i ∈ 𝒜 ((i.val + 1) • d))
    (he : ∀ i, e i ∈ 𝒜 ((i.val + 1) • d)) (n : ℕ) :
    (chernPolynomial c * chernPolynomial e).coeff n ∈ 𝒜 (n • d) := by
  classical
  rw [Polynomial.coeff_mul]
  apply sum_mem
  intro ij hij
  have h := SetLike.mul_mem_graded (coeff_chernPolynomial_mem 𝒜 d hc ij.1)
    (coeff_chernPolynomial_mem 𝒜 d he ij.2)
  have hij' : ij.1 + ij.2 = n := by simpa using hij
  simpa only [← add_nsmul, hij'] using h

/-- The elementary coefficient with integer index: coefficient zero is one, coefficients
one through `a` are the specified family, and all other coefficients vanish.
Negative indices vanish rather than being truncated to coefficient zero. -/
def elementaryCoefficient {R : Type*} [Semiring R] {a : ℕ} (c : Fin a → R) (r : ℤ) : R :=
  if 0 ≤ r then (chernPolynomial c).coeff r.toNat else 0

/-- Nonnegative elementary indices are coefficients of the total Chern polynomial. -/
theorem elementaryCoefficient_of_nonneg {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) {r : ℤ} (hr : 0 ≤ r) :
    elementaryCoefficient c r = (chernPolynomial c).coeff r.toNat := by
  simp [elementaryCoefficient, hr]

/-- Negative elementary indices vanish. -/
@[simp] theorem elementaryCoefficient_of_neg {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) {r : ℤ} (hr : r < 0) : elementaryCoefficient c r = 0 := by
  simp [elementaryCoefficient, not_le.mpr hr]

/-- The constant elementary coefficient is one. -/
@[simp] theorem elementaryCoefficient_zero {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) : elementaryCoefficient c 0 = 1 := by
  simp [elementaryCoefficient]

/-- Positive elementary coefficients recover the supplied family. -/
@[simp] theorem elementaryCoefficient_succ {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) (i : Fin a) : elementaryCoefficient c ((i : ℤ) + 1) = c i := by
  rw [elementaryCoefficient_of_nonneg c (by omega)]
  simp [chernPolynomial_coeff_succ]

/-- Elementary indices above the length of the family vanish. -/
@[simp] theorem elementaryCoefficient_eq_zero {R : Type*} [Semiring R] {a : ℕ}
    (c : Fin a → R) {r : ℤ} (hr : (a : ℤ) < r) : elementaryCoefficient c r = 0 := by
  rw [elementaryCoefficient_of_nonneg c (by omega)]
  exact chernPolynomial_coeff_eq_zero c (by omega)

/-- Coefficient homomorphisms preserve elementary coefficients, including negative indices. -/
@[simp] theorem _root_.RingHom.map_elementaryCoefficient {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) {a : ℕ} (c : Fin a → R) (r : ℤ) :
    f (elementaryCoefficient c r) = elementaryCoefficient (fun i ↦ f (c i)) r := by
  unfold elementaryCoefficient
  split_ifs
  · rw [← Polynomial.coeff_map, f.map_chernPolynomial]
  · exact map_zero f

/-- Mapping a determinant of Chern coefficients amounts to mapping the coefficient family. -/
theorem _root_.RingHom.map_det_elementaryCoefficient {R S ι : Type*}
    [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (f : R →+* S) (c : Fin n → R) (k : ι → ι → ℤ) :
    f (Matrix.of fun i j ↦ elementaryCoefficient c (k i j)).det =
      (Matrix.of fun i j ↦ elementaryCoefficient (fun l ↦ f (c l)) (k i j)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    RingHom.map_elementaryCoefficient]

/-- The formal quotient `E(e,t) / E(c,t)` of two total Chern polynomials.
The denominator has constant coefficient one, so no coefficient needs to be inverted. -/
def chernQuotientSeries {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) : PowerSeries R :=
  (chernPolynomial e : PowerSeries R) * PowerSeries.invOfUnit (chernPolynomial c) 1

/-- Multiplying the Chern quotient by its denominator recovers its numerator. -/
theorem chernQuotientSeries_mul {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) :
    chernQuotientSeries c e * (chernPolynomial c : PowerSeries R) = chernPolynomial e := by
  rw [chernQuotientSeries, mul_assoc, PowerSeries.invOfUnit_mul, mul_one]
  simp

/-- The quotient of normalized Chern polynomials has constant coefficient one. -/
@[simp] theorem constantCoeff_chernQuotientSeries {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) :
    PowerSeries.constantCoeff (chernQuotientSeries c e) = 1 := by
  simp [chernQuotientSeries]

/-- Coefficient homomorphisms preserve the quotient of total Chern polynomials. -/
@[simp] theorem _root_.RingHom.map_chernQuotientSeries {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) :
    PowerSeries.map f (chernQuotientSeries c e) =
      chernQuotientSeries (fun i ↦ f (c i)) (fun i ↦ f (e i)) := by
  simp only [chernQuotientSeries, map_mul, PowerSeries.map_invOfUnit_ringHom,
    ← Polynomial.polynomial_map_coe, f.map_chernPolynomial, map_one]

/-- A factorization of total Chern polynomials identifies the quotient with its second factor. -/
theorem chernQuotientSeries_eq_of_mul {R : Type*} [CommRing R] {a b n : ℕ}
    (c : Fin a → R) (d : Fin b → R) (e : Fin n → R)
    (h : chernPolynomial c * chernPolynomial d = chernPolynomial e) :
    chernQuotientSeries c e = (chernPolynomial d : PowerSeries R) := by
  rw [chernQuotientSeries, ← h, Polynomial.coe_mul, mul_right_comm,
    PowerSeries.mul_invOfUnit, one_mul]
  simp

/-- With an empty numerator family, the Chern quotient is the inverse `E(c,t)⁻¹` of the
denominator. -/
@[simp] theorem chernQuotientSeries_fin_zero {R : Type*} [CommRing R] {a : ℕ} (c : Fin a → R)
    (e : Fin 0 → R) :
    chernQuotientSeries c e = PowerSeries.invOfUnit (chernPolynomial c) 1 := by
  simp [chernQuotientSeries]

/-- The quotient of total Chern polynomials is unchanged when numerator and denominator are both
multiplied by a common total Chern polynomial `E(v,t)`: it is invariant under stabilization. -/
theorem chernQuotientSeries_eq_of_mul_of_mul {R : Type*} [CommRing R] {a b n a' n' : ℕ}
    (c : Fin a → R) (e : Fin n → R) (v : Fin b → R) (c' : Fin a' → R) (e' : Fin n' → R)
    (hc : chernPolynomial c * chernPolynomial v = chernPolynomial c')
    (he : chernPolynomial e * chernPolynomial v = chernPolynomial e') :
    chernQuotientSeries c' e' = chernQuotientSeries c e := by
  have hu : IsUnit (chernPolynomial c' : PowerSeries R) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  refine hu.mul_left_injective ?_
  dsimp only
  rw [chernQuotientSeries_mul, ← hc, ← he, Polynomial.coe_mul, Polynomial.coe_mul, ← mul_assoc,
    chernQuotientSeries_mul]

/-- The complete-symmetric series of a difference alphabet with elementary families
`c` and `e`: the quotient `E(e,-t) / E(c,-t)`. The denominator has constant term one,
so its inverse exists over every commutative ring. -/
def chernDifferenceSeries {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) : PowerSeries R :=
  PowerSeries.rescale (-1 : R) (chernQuotientSeries c e)

/-- Multiplying the complete difference series by `E(c,-t)` recovers `E(e,-t)`. -/
theorem chernDifferenceSeries_mul {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) :
    chernDifferenceSeries c e * PowerSeries.rescale (-1 : R) (chernPolynomial c) =
      PowerSeries.rescale (-1 : R) (chernPolynomial e) := by
  rw [chernDifferenceSeries, ← map_mul, chernQuotientSeries_mul]

/-- Coefficient homomorphisms preserve the complete series of a difference alphabet. -/
@[simp] theorem _root_.RingHom.map_chernDifferenceSeries {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) :
    PowerSeries.map f (chernDifferenceSeries c e) =
      chernDifferenceSeries (fun i ↦ f (c i)) (fun i ↦ f (e i)) := by
  simp only [chernDifferenceSeries, ← PowerSeries.rescale_map, map_neg, map_one,
    f.map_chernQuotientSeries]

/-- If the total Chern polynomial factors as `E(c,t) E(b,t) = E(e,t)`, the complete
series of the difference alphabet is the polynomial `E(b,-t)`. -/
theorem chernDifferenceSeries_eq_of_mul {R : Type*} [CommRing R] {a b n : ℕ}
    (c : Fin a → R) (d : Fin b → R) (e : Fin n → R)
    (h : chernPolynomial c * chernPolynomial d = chernPolynomial e) :
    chernDifferenceSeries c e = PowerSeries.rescale (-1 : R) (chernPolynomial d) := by
  rw [chernDifferenceSeries, chernQuotientSeries_eq_of_mul c d e h]

/-- The integer-indexed complete coefficient of the difference alphabet; negative indices
are zero, as required in Jacobi–Trudi matrices. -/
def chernDifferenceCoeff {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) (r : ℤ) : R :=
  if 0 ≤ r then PowerSeries.coeff r.toNat (chernDifferenceSeries c e) else 0

/-- A negative complete index contributes zero. -/
@[simp] theorem chernDifferenceCoeff_of_neg {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) {r : ℤ} (hr : r < 0) :
    chernDifferenceCoeff c e r = 0 := by
  simp [chernDifferenceCoeff, not_le.mpr hr]

/-- Nonnegative complete indices are coefficients of the difference series. -/
theorem chernDifferenceCoeff_of_nonneg {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) {r : ℤ} (hr : 0 ≤ r) :
    chernDifferenceCoeff c e r = PowerSeries.coeff r.toNat (chernDifferenceSeries c e) := by
  simp [chernDifferenceCoeff, hr]

/-- Coefficient homomorphisms preserve difference coefficients, including negative indices. -/
@[simp] theorem _root_.RingHom.map_chernDifferenceCoeff {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) (r : ℤ) :
    f (chernDifferenceCoeff c e r) =
      chernDifferenceCoeff (fun i ↦ f (c i)) (fun i ↦ f (e i)) r := by
  by_cases hr : 0 ≤ r
  · rw [chernDifferenceCoeff_of_nonneg c e hr, chernDifferenceCoeff_of_nonneg _ _ hr,
      ← PowerSeries.coeff_map, f.map_chernDifferenceSeries]
  · simp [chernDifferenceCoeff_of_neg _ _ (lt_of_not_ge hr)]

/-- The constant complete coefficient of a difference alphabet is one. -/
@[simp] theorem chernDifferenceCoeff_zero {R : Type*} [CommRing R] {a n : ℕ}
    (c : Fin a → R) (e : Fin n → R) : chernDifferenceCoeff c e 0 = 1 := by
  have h := congrArg PowerSeries.constantCoeff (chernDifferenceSeries_mul c e)
  simp only [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, Polynomial.coeff_coe, chernPolynomial_coeff_zero, mul_one] at h
  rw [chernDifferenceCoeff_of_nonneg c e le_rfl, Int.toNat_zero, h]

/-- A Chern factorization computes every difference coefficient from the complementary
family, including zero and out-of-range indices. -/
theorem chernDifferenceCoeff_eq_of_mul {R : Type*} [CommRing R] {a b n : ℕ}
    (c : Fin a → R) (d : Fin b → R) (e : Fin n → R)
    (h : chernPolynomial c * chernPolynomial d = chernPolynomial e) (r : ℤ) :
    chernDifferenceCoeff c e r = (-1 : R) ^ r.toNat * elementaryCoefficient d r := by
  by_cases hr : 0 ≤ r
  · simp only [chernDifferenceCoeff_of_nonneg c e hr,
      chernDifferenceSeries_eq_of_mul c d e h, PowerSeries.coeff_rescale,
      Polynomial.coeff_coe, elementaryCoefficient_of_nonneg d hr]
  · rw [chernDifferenceCoeff, ite_eq_right hr, elementaryCoefficient_of_neg d (by omega : r < 0),
      mul_zero]

end TauCeti
