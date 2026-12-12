/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.UnitaryStrings
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Satake parameters of unitary and complementary strings

A block of length `m` with character value `z` and real twist `s` contributes the unramified
parameters `z q^((m-1)/2-s-j)`, for `0 ≤ j < m`. The Hecke normalization multiplies each by
`q^((n-1)/2)`. We compute the resulting string tops, their norms and arguments, and the
multiset of roots for a finite family of blocks. Each position has its own index even when
several positions contribute the same root.
-/

public section

open Polynomial

namespace TauCeti

/-- The top of the Hecke root string of a length-`m` block with character value `z` and
twist `s`, in rank `N` and at scale `q`. -/
noncomputable def satakeStringTop (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  z * (q ^ (((N : ℝ) + m - 2) / 2 - s) : ℝ)

variable {q : ℝ} {N : ℤ} {m : ℕ} {z : ℂ} {s : ℝ}

/-- Explicit value of the normalized string top. -/
theorem satakeStringTop_def (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    satakeStringTop q N m z s = z * (q ^ (((N : ℝ) + m - 2) / 2 - s) : ℝ) :=
  (rfl)

/-- The normalization and the real twist preserve the character's argument. -/
@[simp]
theorem arg_satakeStringTop (hq : 0 < q) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    (satakeStringTop q N m z s).arg = z.arg :=
  Complex.arg_mul_ofReal z (Real.rpow_pos_of_pos hq _)

/-- The squared norm of a string top with unitary character value. -/
theorem norm_sq_satakeStringTop (hq : 0 ≤ q) (hz : ‖z‖ = 1) (N : ℤ) (m : ℕ) (s : ℝ) :
    ‖satakeStringTop q N m z s‖ ^ 2 = q ^ ((N : ℝ) + m - 2 - 2 * s) := by
  rw [satakeStringTop, norm_mul, hz, one_mul,
    Complex.norm_of_nonneg (Real.rpow_nonneg hq _), ← Real.rpow_mul_natCast hq]
  congr 1
  push_cast
  ring

/-- A block without twist gives a unitary string. -/
theorem isUnitaryRootString_satakeStringTop (hq : 0 ≤ q) (hz : ‖z‖ = 1) (N : ℤ) (m : ℕ) :
    IsUnitaryRootString q N (satakeStringTop q N m z 0) m := by
  rw [isUnitaryRootString_iff, norm_sq_satakeStringTop hq hz, ← Real.rpow_intCast]
  simp

/-- Either sign of a nonzero twist of magnitude less than one half gives a
complementary-series string. -/
theorem isComplementaryRootString_satakeStringTop (hq : 1 < q) (hz : ‖z‖ = 1)
    (hs : |s| < 1 / 2) (hs₀ : s ≠ 0) (N : ℤ) (m : ℕ) :
    IsComplementaryRootString q N (satakeStringTop q N m z s) m := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  rw [isComplementaryRootString_iff, norm_sq_satakeStringTop hq₀.le hz]
  simp only [← Real.rpow_intCast, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one]
  obtain ⟨hl, hu⟩ := abs_lt.mp hs
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hq (by linarith),
    Real.rpow_lt_rpow_of_exponent_lt hq (by linarith), ?_⟩
  intro he
  exact hs₀ (by linarith [(Real.rpow_right_inj hq₀ hq.ne').mp he])

/-- The squared norms of the two tops in a complementary pair multiply to the square of the
unitary squared norm for the same length. -/
theorem norm_sq_satakeStringTop_mul_neg (hq : 0 < q) (hz : ‖z‖ = 1) (N : ℤ) (m : ℕ) (s : ℝ) :
    ‖satakeStringTop q N m z s‖ ^ 2 * ‖satakeStringTop q N m z (-s)‖ ^ 2 =
      q ^ (2 * (N + (m : ℤ) - 2)) := by
  rw [norm_sq_satakeStringTop hq.le hz, norm_sq_satakeStringTop hq.le hz,
    ← Real.rpow_add hq, ← Real.rpow_intCast]
  congr 1
  push_cast
  ring

/-- In the Hecke normalization, moving down `j` steps from the top gives the Satake
parameter of the `j`-th position multiplied by `q^((N-1)/2)`. -/
theorem satakeStringTop_mul_zpow_neg (hq : 0 < q) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) (j : ℕ) :
    satakeStringTop q N m z s * (q : ℂ) ^ (-(j : ℤ)) =
      (q ^ (((N : ℝ) - 1) / 2) : ℝ) * (z * (q ^ (((m : ℝ) - 1) / 2 - s - j) : ℝ)) := by
  have hpow : q ^ (((N : ℝ) + m - 2) / 2 - s) / q ^ j =
      q ^ (((N : ℝ) - 1) / 2) * q ^ (((m : ℝ) - 1) / 2 - s - j) := by
    rw [← Real.rpow_sub_natCast hq.ne', ← Real.rpow_add hq]
    congr 1
    ring
  rw [satakeStringTop, zpow_neg, zpow_natCast, mul_assoc, ← div_eq_mul_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, hpow, Complex.ofReal_mul, mul_left_comm]

section Blocks

variable {ι : Type*} {n : ℕ} {lengths : ι → ℕ}

/-- The Satake parameter of a position in a family of blocks. The second index counts
downwards from the top of each string, starting at zero. -/
noncomputable def satakeBlockParameter (q : ℝ) (z : ι → ℂ) (s : ι → ℝ)
    (x : Σ a, Fin (lengths a)) : ℂ :=
  z x.1 * (q ^ (((lengths x.1 : ℝ) - 1) / 2 - s x.1 - (x.2 : ℕ)) : ℝ)

/-- The Hecke eigenvalues obtained by the normalized Satake substitution on a block family.
The equivalence `e` lists the positions of all blocks in any order. -/
noncomputable def satakeBlockEigenvalues (q : ℝ) (z : ι → ℂ) (s : ι → ℝ)
    (e : Fin n ≃ Σ a, Fin (lengths a)) (i : Fin (n + 1)) : ℂ :=
  (Real.sqrt q : ℂ) ^ ((i : ℕ) * (n - i)) *
    (Finset.univ.val.map (satakeBlockParameter q z s ∘ e)).esymm i

variable (z : ι → ℂ) (s : ι → ℝ) (e : Fin n ≃ Σ a, Fin (lengths a))

/-- The unnormalized value at a given block position. -/
theorem satakeBlockParameter_apply (q : ℝ) (x : Σ a, Fin (lengths a)) :
    satakeBlockParameter q z s x =
      z x.1 * (q ^ (((lengths x.1 : ℝ) - 1) / 2 - s x.1 - (x.2 : ℕ)) : ℝ) :=
  (rfl)

/-- The eigenvalue at index `i` is a normalized elementary symmetric sum. -/
theorem satakeBlockEigenvalues_apply (q : ℝ) (i : Fin (n + 1)) :
    satakeBlockEigenvalues q z s e i = (Real.sqrt q : ℂ) ^ ((i : ℕ) * (n - i)) *
      (Finset.univ.val.map (satakeBlockParameter q z s ∘ e)).esymm i :=
  (rfl)

/-- The Hecke polynomial factors into one linear factor per position of each string.
The product is independent of the ordering of the parameters. -/
theorem glnHeckePolynomial_satakeBlockEigenvalues [Fintype (Σ a, Fin (lengths a))] (hq : 0 < q) :
    glnHeckePolynomial n (q : ℂ) (satakeBlockEigenvalues q z s e) =
      ∏ x : Σ a, Fin (lengths a),
        (X - C (satakeStringTop q n (lengths x.1) (z x.1) (s x.1) *
          (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)))) := by
  have h := glnHeckePolynomial_pow_mul_esymm (Real.sqrt q : ℂ)
    (satakeBlockParameter q z s ∘ e)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le] at h
  refine h.trans ?_
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hn : 1 ≤ n := (Nat.zero_le j.val).trans_lt j.isLt
  have hsqrt : Real.sqrt q ^ (n - 1) = q ^ (((n : ℝ) - 1) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hq.le, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [satakeStringTop_mul_zpow_neg hq, Int.cast_natCast, ← Complex.ofReal_pow, hsqrt]
  rfl

/-- The root multiset keeps all occurrences of each position, including coincidences
between different strings. -/
theorem roots_glnHeckePolynomial_satakeBlockEigenvalues [Fintype (Σ a, Fin (lengths a))]
    (hq : 0 < q) :
    (glnHeckePolynomial n (q : ℂ) (satakeBlockEigenvalues q z s e)).roots =
      Finset.univ.val.map fun x : Σ a, Fin (lengths a) ↦
        satakeStringTop q n (lengths x.1) (z x.1) (s x.1) * (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)) := by
  rw [glnHeckePolynomial_satakeBlockEigenvalues z s e hq]
  exact roots_prod_X_sub_C_map _ _

/-- Blocks of unitary characters with twists of magnitude less than one half supply the
root strings needed for the upward root-chain bounds. No pairing assumption on the twists
is needed for this conclusion. -/
theorem hasTadicStringDecomposition_glnHeckePolynomial_satakeBlockEigenvalues
    (hq : 1 ≤ q) (hz : ∀ a, 0 < lengths a → ‖z a‖ = 1)
    (hs : ∀ a, 0 < lengths a → |s a| < 1 / 2) :
    HasTadicStringDecomposition q n (glnHeckePolynomial n (q : ℂ)
      (satakeBlockEigenvalues q z s e)) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let _ := Fintype.ofEquiv (Fin n) e
  rw [hasTadicStringDecomposition_iff, glnHeckePolynomial_satakeBlockEigenvalues z s e hq₀]
  intro x hx
  obtain ⟨⟨a, j⟩, _, hj⟩ := (isRoot_prod ..).mp hx
  have hm : 0 < lengths a := (Nat.zero_le j.val).trans_lt j.isLt
  refine ⟨satakeStringTop q n (lengths a) (z a) (s a), lengths a,
    mem_rootString_iff.mpr ⟨j, j.isLt, ?_⟩, ?_, ?_⟩
  · symm
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hj
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_rootString_iff.mp hy
    refine (isRoot_prod ..).mpr ⟨⟨a, ⟨k, hk⟩⟩, Finset.mem_univ _, ?_⟩
    simp [Polynomial.IsRoot.def]
  · rcases hq.eq_or_lt with rfl | hq'
    · left
      rw [isUnitaryRootString_iff, norm_sq_satakeStringTop hq₀.le (hz a hm), Real.one_rpow,
        one_zpow]
    by_cases ha : s a = 0
    · rw [ha]
      exact Or.inl (isUnitaryRootString_satakeStringTop hq₀.le (hz a hm) _ _)
    exact Or.inr (isComplementaryRootString_satakeStringTop hq' (hz a hm) (hs a hm) ha _ _)

end Blocks

end TauCeti
