/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.RingTheory.Binomial
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Module

/-!
# Finite antidiagonals for contragredient coefficients

This file isolates the finite reindexing and generalized-binomial convolution used in the
mode-by-mode proof of the Frenkel--Huang--Lepowsky contragredient identity.  It keeps the native
mode convention: mode `n` is the coefficient of Laurent exponent `-n-1`.

We deeply thank Fedor K. Popov and Leonardo Rastelli for the original Lean VOA work and
mathematical foundations.  The formulas are adapted from `ContragredientFHLBase.lean` and
`ContragredientClose.lean` in [the maintained source](
https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1),
which derives the construction from FHL, Theorem 5.2.1.  See also Popov and Rastelli,
_Vertex Operator Algebras in Lean_, v1.1, section 12.7: the Jacobi identity is stated on
printed page 600 and the coefficient calculation is proved on printed page 601.

Source work aided by Muse Spark and Codex.  The maintained source records that its development
was aided by Claude.
-/

public section

noncomputable section

open scoped BigOperators VertexOperator
open Finset

namespace TauCeti.VertexCoefficientComparison

/-- The generalized binomial coefficient with an integer lower index, extended by zero below
zero. -/
def lowerIntegerChoose (D i : ℤ) : ℤ :=
  if 0 ≤ i then Ring.choose D i.toNat else 0

@[simp]
theorem lowerIntegerChoose_of_neg (D : ℤ) {i : ℤ} (hi : i < 0) :
    lowerIntegerChoose D i = 0 := by
  simp [lowerIntegerChoose, not_le.mpr hi]

@[simp]
theorem lowerIntegerChoose_of_nonneg (D : ℤ) {i : ℤ} (hi : 0 ≤ i) :
    lowerIntegerChoose D i = Ring.choose D i.toNat := by
  simp [lowerIntegerChoose, hi]

@[simp]
theorem lowerIntegerChoose_natCast (D : ℤ) (i : ℕ) :
    lowerIntegerChoose D i = Ring.choose D i := by
  simp [lowerIntegerChoose]

/-- The shear `(i,j) ↦ (i+j,j)` used to collect a double sum by antidiagonals. -/
def antidiagonalShear : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
theorem antidiagonalShear_apply (p : ℤ × ℕ) :
    antidiagonalShear p = (p.1 + p.2, p.2) := by
  simp [antidiagonalShear]

@[simp]
theorem antidiagonalShear_symm_apply (p : ℤ × ℕ) :
    antidiagonalShear.symm p = (p.1 - p.2, p.2) := by
  simp [antidiagonalShear]

/-- Every nonzero term after antidiagonal shearing has the exact bounds `0 ≤ j ≤ r < N`.
In particular the support is empty when `N ≤ 0`. -/
theorem antidiagonal_support_bounds {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (g : ℤ → ℕ → R) (T : ℤ → M) (N : ℤ)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (hT : ∀ r, N ≤ r → T r = 0) :
    Function.support (fun p : ℤ × ℕ ↦ g (p.1 - p.2) p.2 • T p.1) ⊆
      {p | 0 ≤ (p.2 : ℤ) ∧ (p.2 : ℤ) ≤ p.1 ∧ p.1 < N} := by
  intro p hp
  rw [Function.mem_support] at hp
  refine ⟨by omega, ?_, ?_⟩
  · by_contra h
    exact hp (by rw [hg _ (by omega)]; simp)
  · by_contra h
    exact hp (by rw [hT _ (by omega), smul_zero])

/-- Before shearing, every nonzero term has `0 ≤ i` and `i+j < N`. -/
theorem antidiagonal_unsheared_support_bounds {R M : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M]
    (g : ℤ → ℕ → R) (T : ℤ → M) (N : ℤ)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (hT : ∀ r, N ≤ r → T r = 0) :
    Function.support (fun p : ℤ × ℕ ↦ g p.1 p.2 • T (p.1 + p.2)) ⊆
      Set.Icc (0, 0) (N, N.toNat) := by
  intro p hp
  rw [Function.mem_support] at hp
  have hi : 0 ≤ p.1 := by
    by_contra h
    exact hp (by rw [hg _ (by omega) p.2, zero_smul])
  have hr : p.1 + (p.2 : ℤ) < N := by
    by_contra h
    exact hp (by rw [hT _ (by omega), smul_zero])
  rw [Set.mem_Icc]
  exact ⟨⟨hi, Nat.zero_le _⟩, by omega, by omega⟩

/-- The sheared and unsheared vector families both have finite support. -/
theorem antidiagonal_vector_support_finite {R M : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M]
    (g : ℤ → ℕ → R) (T : ℤ → M) (N : ℤ)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (hT : ∀ r, N ≤ r → T r = 0) :
    (fun p : ℤ × ℕ ↦ g p.1 p.2 • T (p.1 + p.2)).HasFiniteSupport ∧
      (fun p : ℤ × ℕ ↦ g (p.1 - p.2) p.2 • T p.1).HasFiniteSupport := by
  refine ⟨(Set.finite_Icc _ _).subset (antidiagonal_unsheared_support_bounds g T N hg hT), ?_⟩
  exact (Set.finite_Icc (0, 0) (N, N.toNat)).subset
    ((antidiagonal_support_bounds g T N hg hT).trans (by
      rintro p ⟨_, hjr, hrN⟩
      rw [Set.mem_Icc]
      exact ⟨⟨by omega, Nat.zero_le _⟩, by omega, by omega⟩))

/-- Each scalar fiber `j ↦ g(r-j,j)` has finite support, with `j ≤ r`. -/
theorem antidiagonal_fiber_support_finite {R : Type*} [Zero R]
    (g : ℤ → ℕ → R) (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (r : ℤ) :
    (fun j : ℕ ↦ g (r - j) j).HasFiniteSupport := by
  apply Set.Finite.subset (Set.finite_Icc 0 r.toNat)
  intro j hj
  rw [Function.mem_support] at hj
  have : (j : ℤ) ≤ r := by
    by_contra h
    exact hj (hg _ (by omega) j)
  rw [Set.mem_Icc]
  exact ⟨Nat.zero_le _, by omega⟩

/-- If the truncation bound is nonpositive, the sheared antidiagonal family is identically
zero. -/
theorem antidiagonal_eq_zero_of_nonpos {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (g : ℤ → ℕ → R) (T : ℤ → M) (N : ℤ)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (hT : ∀ r, N ≤ r → T r = 0)
    (hN : N ≤ 0) (p : ℤ × ℕ) :
    g (p.1 - p.2) p.2 • T p.1 = 0 := by
  by_contra hp
  rcases antidiagonal_support_bounds g T N hg hT hp with ⟨_, hjr, hrN⟩
  omega

/-- Finite antidiagonal reindexing.  The inverse change of variables is
`(r,j) ↦ (r-j,j)`, and all terms satisfy `0 ≤ j ≤ r < N`. -/
theorem finsum_antidiagonal_reindex {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (g : ℤ → ℕ → R) (T : ℤ → M) (N : ℤ)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) (hT : ∀ r, N ≤ r → T r = 0) :
    (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, g i j • T (i + j)) =
      ∑ᶠ r : ℤ, (∑ᶠ j : ℕ, g (r - j) j) • T r := by
  let F : ℤ × ℕ → M := fun p ↦ g p.1 p.2 • T (p.1 + p.2)
  let G : ℤ × ℕ → M := fun p ↦ g (p.1 - p.2) p.2 • T p.1
  obtain ⟨hF, hG⟩ := antidiagonal_vector_support_finite g T N hg hT
  calc
    (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, g i j • T (i + j)) = ∑ᶠ p : ℤ × ℕ, F p := by
      rw [finsum_curry F hF]
    _ = ∑ᶠ p : ℤ × ℕ, G (antidiagonalShear p) := by
      apply finsum_congr
      intro p
      simp [F, G, antidiagonalShear]
    _ = ∑ᶠ p : ℤ × ℕ, G p := finsum_comp_equiv antidiagonalShear
    _ = ∑ᶠ r : ℤ, ∑ᶠ j : ℕ, g (r - j) j • T r := finsum_curry G hG
    _ = ∑ᶠ r : ℤ, (∑ᶠ j : ℕ, g (r - j) j) • T r := by
      apply finsum_congr
      intro r
      exact (finsum_smul' (antidiagonal_fiber_support_finite g hg r) (T r)).symm

/-- The FHL generalized Chu--Vandermonde convolution, first in natural total degree. -/
theorem fhlVandermonde_nat (D H : ℤ) (r : ℕ) :
    ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * lowerIntegerChoose D (r - (j : ℤ)) *
        Ring.choose (H - r + j) j =
      (-1 : ℤ) ^ r * Ring.choose (H - D) r := by
  rw [← sum_range_reflect
    (fun j ↦ (-1 : ℤ) ^ j * lowerIntegerChoose D (r - (j : ℤ)) *
      Ring.choose (H - r + j) j) (r + 1)]
  have hterm (k : ℕ) (hk : k ∈ range (r + 1)) :
      (-1 : ℤ) ^ (r + 1 - 1 - k) *
          lowerIntegerChoose D (r - ((r + 1 - 1 - k : ℕ) : ℤ)) *
          Ring.choose (H - r + (r + 1 - 1 - k : ℕ)) (r + 1 - 1 - k) =
        Ring.choose D k * Ring.choose ((r : ℤ) - H - 1) (r - k) := by
    rw [mem_range] at hk
    have hsub : r + 1 - 1 - k = r - k := by omega
    rw [hsub]
    have hidx : (r : ℤ) - ((r - k : ℕ) : ℤ) = k := by omega
    rw [hidx, lowerIntegerChoose_natCast]
    have hneg := Ring.choose_neg (R := ℤ) ((k : ℤ) - H) (r - k)
    have hupp : -((k : ℤ) - H) = H - r + (r - k : ℕ) := by omega
    have hshift : (k : ℤ) - H + (r - k : ℕ) - 1 = (r : ℤ) - H - 1 := by omega
    rw [hupp, hshift, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul] at hneg
    simp only [Int.cast_id] at hneg
    rw [hneg]
    have hsign : (-1 : ℤ) ^ (r - k) * (-1 : ℤ) ^ (r - k) = 1 := by
      rw [← pow_add, show r - k + (r - k) = 2 * (r - k) by omega, pow_mul]
      norm_num
    calc
      _ = ((-1 : ℤ) ^ (r - k) * (-1 : ℤ) ^ (r - k)) *
          (Ring.choose D k * Ring.choose ((r : ℤ) - H - 1) (r - k)) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [sum_congr rfl hterm]
  have hsum :
      (∑ k ∈ range (r + 1), Ring.choose D k * Ring.choose ((r : ℤ) - H - 1) (r - k)) =
        ∑ ij ∈ antidiagonal r,
          Ring.choose D ij.1 * Ring.choose ((r : ℤ) - H - 1) ij.2 := by
    simpa only [Nat.succ_eq_add_one] using
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose D i * Ring.choose ((r : ℤ) - H - 1) j) r).symm
  rw [hsum]
  rw [← Ring.add_choose_eq r (Commute.all _ _)]
  have hright := Ring.choose_neg (R := ℤ) (D - H) r
  have hleft : -(D - H) = H - D := by omega
  have hshift : D - H + (r : ℤ) - 1 = D + ((r : ℤ) - H - 1) := by ring
  rw [hleft, hshift, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul] at hright
  simp only [Int.cast_id] at hright
  rw [hright, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The FHL generalized Chu--Vandermonde convolution for every integer total degree.  Its support
is `j ≤ r`; both sides are zero when `r < 0`. -/
theorem fhlVandermonde (D H r : ℤ) :
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ j * lowerIntegerChoose D (r - j) *
        Ring.choose (H - r + j) j) =
      r.negOnePow * lowerIntegerChoose (H - D) r := by
  rcases lt_or_ge r 0 with hr | hr
  · have hz : (∑ᶠ j : ℕ, (-1 : ℤ) ^ j * lowerIntegerChoose D (r - j) *
        Ring.choose (H - r + j) j) = ∑ᶠ _j : ℕ, (0 : ℤ) := by
      apply finsum_congr
      intro j
      rw [lowerIntegerChoose_of_neg D (by omega), mul_zero, zero_mul]
    rw [hz]
    simp [lowerIntegerChoose_of_neg _ hr]
  · obtain ⟨rn, rfl⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg hr).symm⟩
    rw [finsum_eq_sum_of_support_subset _ (s := range (rn + 1))]
    · rw [fhlVandermonde_nat, lowerIntegerChoose_natCast,
        Int.coe_negOnePow_natCast]
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      apply hj
      rw [lowerIntegerChoose_of_neg D (by omega), mul_zero, zero_mul]

/-! ## The two FHL coefficient blocks -/

/-- The sign `(-1)^a`, represented by Mathlib's integer-parity unit and coerced to `ℤ`. -/
def integerSign (a : ℤ) : ℤ := a.negOnePow

@[simp]
theorem integerSign_natCast (n : ℕ) : integerSign n = (-1 : ℤ) ^ n := by
  simp [integerSign, Int.coe_negOnePow_natCast]

theorem integerSign_add (a b : ℤ) : integerSign (a + b) = integerSign a * integerSign b := by
  simp [integerSign, Int.negOnePow_add]

@[simp]
theorem integerSign_neg (a : ℤ) : integerSign (-a) = integerSign a := by
  simp [integerSign, Int.negOnePow_neg]

@[simp]
theorem integerSign_mul_self (a : ℤ) : integerSign a * integerSign a = 1 := by
  simp [integerSign, ← Units.val_mul]

@[simp]
theorem neg_integerSign (a : ℤ) : -integerSign a = integerSign (a + 1) := by
  rw [integerSign_add]
  simp [integerSign]

/-- The skew-transported FHL block after splitting
`-(-1)^(ℓ+r-j) = -(-1)^(ℓ+r) (-1)^j`. -/
def fhlSkewCoefficientBlock (D H ℓ r : ℤ) : ℤ :=
  -integerSign (ℓ + r) *
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * lowerIntegerChoose D (r - j) *
      Ring.choose (H - r + j) j

/-- The skew block collapses to `(-1)^(ℓ+1) (H-D choose r)`, including negative `r`. -/
theorem fhlSkewCoefficientBlock_eq (D H ℓ r : ℤ) :
    fhlSkewCoefficientBlock D H ℓ r =
      integerSign (ℓ + 1) * lowerIntegerChoose (H - D) r := by
  rw [fhlSkewCoefficientBlock, fhlVandermonde]
  change -integerSign (ℓ + r) * (integerSign r * lowerIntegerChoose (H - D) r) = _
  rw [integerSign_add ℓ r]
  calc
    _ = -(integerSign ℓ * (integerSign r * integerSign r)) *
        lowerIntegerChoose (H - D) r := by ring
    _ = _ := by simp

/-- The skew block with the FHL weights and `L(1)` powers `A,B`; the `B`-dependence cancels and
the remaining upper index is shifted only by `A`. -/
theorem fhlSkewCoefficientBlock_fhl (p q ℓ m n : ℤ) (A B : ℕ) (r : ℤ) :
    fhlSkewCoefficientBlock (2 * q - ℓ - n - 2 - B)
        (2 * p + 2 * q - 2 * ℓ - m - n - 4 - A - B) ℓ r =
      integerSign (ℓ + 1) * lowerIntegerChoose (2 * p - ℓ - m - 2 - A) r := by
  rw [fhlSkewCoefficientBlock_eq]
  congr 2
  ring

/-- The state-product FHL block after splitting
`(-1)^(p+q-ℓ-r+j-1) = (-1)^(p+q-ℓ-r-1) (-1)^j`. -/
def fhlStateProductCoefficientBlock (p q ℓ m : ℤ) (A : ℕ) (r : ℤ) : ℤ :=
  integerSign (p + q - ℓ - r - 1) *
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * lowerIntegerChoose m (r - j) *
      Ring.choose ((2 * p - ℓ - 2 - A) - r + j) j

/-- The state-product block is the skew block times the global sign `(-1)^(p+q)`. -/
theorem fhlStateProductCoefficientBlock_eq (p q ℓ m : ℤ) (A : ℕ) (r : ℤ) :
    fhlStateProductCoefficientBlock p q ℓ m A r =
      integerSign (p + q) * integerSign (ℓ + 1) *
        lowerIntegerChoose (2 * p - ℓ - m - 2 - A) r := by
  rw [fhlStateProductCoefficientBlock,
    fhlVandermonde m (2 * p - ℓ - 2 - A) r]
  change integerSign (p + q - ℓ - r - 1) *
      (integerSign r * lowerIntegerChoose _ r) = _
  have he : p + q - ℓ - r - 1 + r = p + q + (-(ℓ + 1)) := by ring
  calc
    _ = integerSign (p + q - ℓ - r - 1 + r) *
        lowerIntegerChoose (2 * p - ℓ - m - 2 - A) r := by
      rw [integerSign_add]
      ring_nf
    _ = integerSign (p + q + (-(ℓ + 1))) *
        lowerIntegerChoose (2 * p - ℓ - m - 2 - A) r := by rw [he]
    _ = _ := by rw [integerSign_add, integerSign_neg]

/-- Setting both `L(1)` powers to zero recovers the quasi-primary skew coefficient. -/
theorem fhlSkewCoefficientBlock_quasiPrimary (p q ℓ m n r : ℤ) :
    fhlSkewCoefficientBlock (2 * q - ℓ - n - 2)
        (2 * p + 2 * q - 2 * ℓ - m - n - 4) ℓ r =
      integerSign (ℓ + 1) * lowerIntegerChoose (2 * p - ℓ - m - 2) r := by
  simpa using fhlSkewCoefficientBlock_fhl p q ℓ m n 0 0 r

/-! ## Native state-mode towers -/

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- The native state-product tower.  Its mode is `H-r`, hence its Laurent exponent is
`r-H-1`. -/
def nativeProductTower (A : FormalVertexAxioms R V) (B : A.WeakModule M)
    (u v : V) (ell H r : ℤ) (x : M) : M :=
  ((B.field (((A.field u)[[ell + r]]) v))[[H - r]]) x

/-- The retained mode `H-r` is the coefficient of Laurent exponent `r-H-1`. -/
theorem nativeProductTower_laurentExponent (H r : ℤ) : -(H - r) - 1 = r - H - 1 := by
  ring

/-- State-product truncation supplies an upper bound for the native tower. -/
theorem exists_nativeProductTower_eq_zero (A : FormalVertexAxioms R V) (B : A.WeakModule M)
    (u v : V) (ell H : ℤ) (x : M) :
    ∃ N : ℤ, ∀ r : ℤ, N ≤ r → nativeProductTower A B u v ell H r x = 0 := by
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  refine ⟨(K : ℤ) - ell, fun r hr ↦ ?_⟩
  rw [nativeProductTower, hK (ell + r) (by omega), map_zero]
  rfl

/-- The antidiagonal reindexing applied to the actual native state-product tower. -/
theorem nativeProductTower_antidiagonal (A : FormalVertexAxioms R V) (B : A.WeakModule M)
    (u v : V) (ell H : ℤ) (x : M) (g : ℤ → ℕ → R)
    (hg : ∀ i, i < 0 → ∀ j, g i j = 0) :
    (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, g i j • nativeProductTower A B u v ell H (i + j) x) =
      ∑ᶠ r : ℤ, (∑ᶠ j : ℕ, g (r - j) j) • nativeProductTower A B u v ell H r x := by
  obtain ⟨N, hN⟩ := exists_nativeProductTower_eq_zero A B u v ell H x
  exact finsum_antidiagonal_reindex g (fun r ↦ nativeProductTower A B u v ell H r x) N hg hN

end TauCeti.VertexCoefficientComparison
