/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Integral Cartan gaps

Over the fraction field of a discrete valuation ring, successive differences of the
ordered Cartan exponents are independent of the uniformizer and of the scalar
representative of a projective transformation. Inversion reverses the list of gaps.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} {K : Type*} [Field K] (R : Type*) [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]

/-- The integral gap between Cartan exponents at indices `k - 1` and `k` (zero-based),
extended by zero outside `1 ≤ k < n`. -/
noncomputable def cartanGap (g : GL (Fin n) K) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k < n then
    g.cartanExponents R ⟨k, h.2⟩ - g.cartanExponents R ⟨k - 1, by omega⟩
  else 0

/-- Ordered Cartan exponents give nonnegative gaps. -/
theorem cartanGap_nonneg (g : GL (Fin n) K) (k : ℕ) : 0 ≤ g.cartanGap R k := by
  unfold cartanGap
  split
  · exact sub_nonneg.mpr (monotone_cartanExponents g (Fin.mk_le_mk.mpr (Nat.sub_le _ _)))
  · exact le_rfl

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
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨m, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ x.ne_zero
  have hx : x = Units.map (algebraMap R K) u * π ^ m := by
    apply Units.ext
    rw [hu, Units.smul_def, Algebra.smul_def, hπ, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl
  rw [hx, map_mul, ← map_scalar, mul_assoc, cartanGap_mul_map_left]
  simp only [cartanGap, cartanExponents_scalar_zpow_mul hϖ hπ, add_sub_add_right_eq_sub]

/-- Inversion exchanges the gaps at complementary indices, including the zero extension. -/
@[simp] theorem cartanGap_inv (g : GL (Fin n) K) (k : ℕ) :
    g⁻¹.cartanGap R k = g.cartanGap R (n - k) := by
  unfold cartanGap
  split_ifs with h h' h'
  · rw [cartanExponents_inv, cartanExponents_inv, neg_sub_neg]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · omega
  · omega
  · rfl

/-- In rank two the gap is the absolute difference of the two diagonal exponents.
In particular the exponents `1, -1` give gap `2` even in that order. -/
theorem cartanGap_diagonal_zpow_fin_two {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin 2 → ℤ) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i).cartanGap R 1 = |a 1 - a 0| := by
  rw [← abs_of_nonneg (cartanGap_nonneg R _ _), cartanGap, dite_eq_left (by decide),
    cartanExponents_diagGL_zpow_sort hϖ hπ]
  let σ := Tuple.sort a
  change |a (σ 1) - a (σ 0)| = _
  have h : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hor : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by omega
  rcases hor with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, abs_sub_comm]

end Matrix.GeneralLinearGroup
