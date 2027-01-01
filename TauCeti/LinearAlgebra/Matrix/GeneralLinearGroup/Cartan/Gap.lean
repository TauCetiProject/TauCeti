/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.Localization.Away.Units
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Integral Cartan gaps

Over the fraction field of a discrete valuation ring, successive differences of the
ordered Cartan exponents are independent of the uniformizer and of the scalar
representative of a projective transformation. Inversion reverses the list of gaps.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-- The adjacent difference of an exponent tuple, extended by zero at both ends. -/
def exponentGap (a : Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k < n then a ⟨k, h.2⟩ - a ⟨k - 1, by omega⟩ else 0

/-- Inside the index range the gap compares consecutive entries. -/
theorem exponentGap_eq_sub (a : Fin n → ℤ) {k : ℕ} (hn : k < n) :
    exponentGap a k = a ⟨k, hn⟩ - a ⟨k - 1, by omega⟩ := by
  by_cases hk : 1 ≤ k
  · exact dite_eq_left ⟨hk, hn⟩
  · obtain rfl : k = 0 := by omega
    simp [exponentGap]

/-- There is no gap before the first entry. -/
@[simp] theorem exponentGap_zero (a : Fin n → ℤ) : exponentGap a 0 = 0 :=
  dite_eq_right (by omega)

/-- There are no gaps beyond the tuple. -/
@[simp] theorem exponentGap_of_le (a : Fin n → ℤ) {k : ℕ} (h : n ≤ k) :
    exponentGap a k = 0 :=
  dite_eq_right (by omega)

/-- Increasing exponent tuples have nonnegative gaps. -/
theorem exponentGap_nonneg {a : Fin n → ℤ} (ha : Monotone a) (k : ℕ) :
    0 ≤ exponentGap a k := by
  unfold exponentGap
  split
  · exact sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (Nat.sub_le _ _)))
  · exact le_rfl

/-- Negating and reversing a tuple reverses its gaps. -/
theorem exponentGap_neg_rev (a : Fin n → ℤ) (k : ℕ) :
    exponentGap (fun i ↦ -a i.rev) k = exponentGap a (n - k) := by
  unfold exponentGap
  split_ifs with h h' h'
  · rw [neg_sub_neg]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · omega
  · omega
  · rfl

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {n : ℕ} {K : Type*} [Field K] (R : Type*) [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]

/-- The integral gap between Cartan exponents at indices `k - 1` and `k` (zero-based),
extended by zero outside `1 ≤ k < n`. -/
noncomputable def cartanGap (g : GL (Fin n) K) (k : ℕ) : ℤ :=
  exponentGap (g.cartanExponents R) k

/-- Express a Cartan gap in terms of the ordered exponent tuple. -/
theorem cartanGap_def (g : GL (Fin n) K) (k : ℕ) :
    g.cartanGap R k = exponentGap (g.cartanExponents R) k := (rfl)

/-- The zero index precedes the first Cartan exponent. -/
@[simp] theorem cartanGap_zero (g : GL (Fin n) K) : g.cartanGap R 0 = 0 :=
  exponentGap_zero _

/-- The gap vanishes at and beyond the dimension. -/
@[simp] theorem cartanGap_of_le (g : GL (Fin n) K) {k : ℕ} (h : n ≤ k) :
    g.cartanGap R k = 0 :=
  exponentGap_of_le _ h

/-- Ordered Cartan exponents give nonnegative gaps. -/
theorem cartanGap_nonneg (g : GL (Fin n) K) (k : ℕ) : 0 ≤ g.cartanGap R k :=
  exponentGap_nonneg (monotone_cartanExponents g) k

/-- The identity has no nonzero gaps. -/
@[simp] theorem cartanGap_one (k : ℕ) : (1 : GL (Fin n) K).cartanGap R k = 0 := by
  simp [cartanGap, exponentGap]

/-- Integral automorphisms have zero gaps. -/
@[simp] theorem cartanGap_map (u : GL (Fin n) R) (k : ℕ) :
    (map (algebraMap R K) u).cartanGap R k = 0 := by
  simp [cartanGap, cartanExponents_map, exponentGap]

/-- Left multiplication by an integral automorphism preserves gaps. -/
@[simp] theorem cartanGap_mul_map_left (u : GL (Fin n) R) (g : GL (Fin n) K) (k : ℕ) :
    (map (algebraMap R K) u * g).cartanGap R k = g.cartanGap R k := by
  simp only [cartanGap, cartanExponents_mul_map_left]

/-- Right multiplication by an integral automorphism preserves gaps. -/
@[simp] theorem cartanGap_mul_map_right (g : GL (Fin n) K) (u : GL (Fin n) R) (k : ℕ) :
    (g * map (algebraMap R K) u).cartanGap R k = g.cartanGap R k := by
  simp only [cartanGap, cartanExponents_mul_map_right]

/-- Scaling shifts all exponents equally, so gaps depend only on the projective class. -/
@[simp] theorem cartanGap_scalar_mul (x : Kˣ) (g : GL (Fin n) K) (k : ℕ) :
    (scalar (Fin n) x * g).cartanGap R k = g.cartanGap R k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := hϖ.isLocalizationAway_fractionRing (K := K)
  obtain ⟨u, m, hx⟩ := IsLocalization.Away.exists_unit_mul_zpow_of_prime ϖ hϖ.prime
    (IsRegular.of_ne_zero hϖ.ne_zero).left x
  have hπ := (IsLocalization.Away.algebraMap_isUnit (S := K) ϖ).unit_spec.symm
  -- The localization lemma uses RingHom.toMonoidHom where map_scalar uses a coercion.
  have hx' : x = Units.map (algebraMap R K) u *
      (IsLocalization.Away.algebraMap_isUnit (S := K) ϖ).unit ^ m := hx
  rw [hx', map_mul, ← map_scalar, mul_assoc, cartanGap_mul_map_left]
  simp only [cartanGap, exponentGap, cartanExponents_scalar_zpow_mul hϖ hπ,
    add_sub_add_right_eq_sub]

/-- Scalar matrices have zero gaps. -/
@[simp] theorem cartanGap_scalar (x : Kˣ) (k : ℕ) :
    (scalar (Fin n) x).cartanGap R k = 0 := by
  simpa only [mul_one, cartanGap_one] using cartanGap_scalar_mul R x (1 : GL (Fin n) K) k

/-- Inversion exchanges the gaps at complementary indices, including the zero extension. -/
@[simp] theorem cartanGap_inv (g : GL (Fin n) K) (k : ℕ) :
    g⁻¹.cartanGap R k = g.cartanGap R (n - k) := by
  have hinv : g⁻¹.cartanExponents R = fun i ↦ -(g.cartanExponents R i.rev) :=
    funext (cartanExponents_inv g)
  rw [cartanGap_def, hinv, exponentGap_neg_rev, cartanGap_def]

/-- In rank two the gap is the absolute difference of the two diagonal exponents.
In particular the exponents `1, -1` give gap `2` even in that order. -/
theorem cartanGap_diagonal_zpow_fin_two {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin 2 → ℤ) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i).cartanGap R 1 = |a 1 - a 0| := by
  rw [← abs_of_nonneg (cartanGap_nonneg R _ _), cartanGap_def,
    exponentGap_eq_sub _ (k := 1) (by decide), cartanExponents_diagGL_zpow_sort hϖ hπ]
  exact (Tuple.sort a).apply_comp_fin_two (f := fun b : Fin 2 → ℤ ↦ |b 1 - b 0|)
    (fun x y ↦ abs_sub_comm y x) a

end Matrix.GeneralLinearGroup
