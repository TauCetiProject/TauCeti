/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.GradedMonoid

/-!
# Total Chern polynomials of finite coefficient families

`TauCeti.chernPolynomial c` is the normalized polynomial `1 + c₁ t + ⋯ + cₐ tᵃ`.
Its coefficients vanish above `a`, and coefficient homomorphisms preserve this construction.
Products of these polynomials express the relations between elementary generators of
Grassmannian-type quotient algebras.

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

end TauCeti
