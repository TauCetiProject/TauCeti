/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj.OuterExponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Exponent
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing

/-!
# Outer powering on the derived subgroup of `Uₙ(R)` in small rank

Let `R` be a ring of prime characteristic `p` and let `U^2 ≤ Uₙ₊₁(R)` be the derived subgroup of
the upper-unitriangular group, the matrices whose first superdiagonal vanishes
(`TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup 2`, Harpaz–Wittenberg's `U¹`). This file
proves that for `n ≤ 6` every power `Q ^ a` with `a ≡ 1 [MOD p]` of `Q ∈ U^2` is conjugate to `Q`
inside `U^2`. So powering by numbers prime to the exponent acts on the conjugacy classes of `U^2`
through `(ℤ/p)ˣ`, and the outer exponent of `U^2` (`TauCeti.outerExponent`) is `p` for odd `p` and
`2 ≤ n ≤ 6`, and `1` for `p = 2`. This is what lets a cyclotomic character, known only modulo `p`,
prescribe the power of a conjugacy class of `U^2`.

The proof splits according to the exponent bound
`TauCeti.UpperUnitriangularGroup.pow_eq_one_of_mem_superdiagonalSubgroup`:

* If `n + 1 ≤ 2 p`, then `Q ^ p = 1`, so `Q ^ a = Q`.
* If `p = 2` and `4 ≤ n ≤ 6`, then `Q ^ 4 = 1` and the odd powers are `Q` and `Q⁻¹`. Let `D` be
  the block-diagonal part of `Q` for the blocks `{0, 1, 2, 3}` and `{4, …, n}`. Each block has size
  at most four, so `D` is an involution, and `D Q` differs from the identity only in the
  off-diagonal block, so it is an involution too. Hence `Q = D (D Q)` is conjugate to `Q⁻¹` by `D`.
* If `p = 3` and `n = 6`, then `Q ^ 9 = 1`, and the powers to consider are `Q`, `Q ^ 4` and
  `Q ^ 16 = (Q ^ 4) ^ 4`. Writing `Q = 1 + X`, Frobenius gives `Q ^ 4 = (1 + X ^ 3) Q = Q + X ^ 3`,
  and `X ^ 3 = Q₀₂ Q₂₄ Q₄₆ E₀₆` lives in the corner, so `Q ^ 4 = Q + Q₀₂ Q₂₄ Q₄₆ E₀₆`.
  Conjugating by `e₂₆(t)` with `t = Q₂₄ Q₄₆` subtracts `Q₀₂ t E₀₆` and returns `Q`.

The statements hold over every ring of characteristic `p`, not only over `𝔽_p`.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.isConj_inv_superdiagonalSubgroup_two`: in characteristic two
  and for `n ≤ 6`, every `Q ∈ U^2` is conjugate to `Q⁻¹` inside `U^2`.
* `TauCeti.UpperUnitriangularGroup.coe_pow_four_eq_add_single`: in characteristic three,
  `Q ^ 4 = Q + Q₀₂ Q₂₄ Q₄₆ E₀₆` for `Q ∈ U^2 ≤ U₇(R)`.
* `TauCeti.UpperUnitriangularGroup.transvection_mul_pow_four_mul_inv` and
  `TauCeti.UpperUnitriangularGroup.isConj_pow_four_superdiagonalSubgroup_two`: in characteristic
  three, `e₂₆(Q₂₄ Q₄₆)` conjugates `Q ^ 4` to `Q`.
* `TauCeti.UpperUnitriangularGroup.isConj_pow_superdiagonalSubgroup_two`: **outer powering in
  small rank**, `Q ^ a` is conjugate to `Q` inside `U^2` for `a ≡ 1 [MOD p]` and `n ≤ 6`.
* `TauCeti.UpperUnitriangularGroup.isConjPowModulus_superdiagonalSubgroup_two`: `p` is a modulus
  for the powering of the conjugacy classes of `U^2`.
* `TauCeti.UpperUnitriangularGroup.outerExponent_superdiagonalSubgroup_two_eq` and
  `TauCeti.UpperUnitriangularGroup.outerExponent_superdiagonalSubgroup_two_eq_one`: the outer
  exponent of `U^2` is `p` for odd `p` and `2 ≤ n ≤ 6`, and `1` for `p = 2`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §4, Lemma 4.7, p. 14. The lemma gives the outer exponent `p` also for `p = 2`; the
  least modulus there is `1`, as every odd power of an element of `U^2` is conjugate to it.
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} [Ring R] {n : ℕ}

/-- Two elements of `U^r` are equal when their matrices are. -/
private theorem superdiagonalSubgroup_ext {r : ℕ} {g h : superdiagonalSubgroup (R := R) (n := n) r}
    (hgh : (((g : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ((h : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R)) : g = h :=
  Subtype.ext (Subtype.ext (Units.ext hgh))

/-! ### Characteristic two -/

section CharTwo

/-- The block-diagonal part of a matrix for the blocks `{i | i < 4}` and `{i | 4 ≤ i}`. -/
private def blockPart (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if ((i : ℕ) < 4 ↔ (j : ℕ) < 4) then X i j else 0

/-- The block-diagonal part of a matrix vanishing below a superdiagonal vanishes below it. -/
private theorem vanishesBelow_blockPart {r : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : VanishesBelow r X) : VanishesBelow r (blockPart X) :=
  vanishesBelow_iff.2 fun i j hij ↦ by simp [blockPart, hX.apply_eq_zero hij]

/-- Within a block of size at most four, a product of two entries at distance at least two
vanishes. -/
private theorem blockPart_mul_blockPart (hn : n ≤ 7) {X : Matrix (Fin n) (Fin n) R}
    (hX : VanishesBelow 2 X) : blockPart X * blockPart X = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [blockPart, Matrix.of_apply]
  split_ifs with h₁ h₂
  · by_cases hik : (k : ℕ) < i + 2
    · rw [hX.apply_eq_zero hik, zero_mul]
    · rw [hX.apply_eq_zero (i := k) (j := j) (by omega), mul_zero]
  all_goals simp

/-- If `X` vanishes below the second superdiagonal, then in characteristic two the matrix
`(1 + blockPart X) * (1 + X) - 1` vanishes outside the off-diagonal block `{i < 4} × {4 ≤ j}`. -/
private theorem blockPart_mul_apply_eq_zero [CharP R 2] (hn : n ≤ 7) {X : Matrix (Fin n) (Fin n) R}
    (hX : VanishesBelow 2 X) {i j : Fin n} (hij : ¬((i : ℕ) < 4 ∧ 4 ≤ (j : ℕ))) :
    (blockPart X + X + blockPart X * X) i j = 0 := by
  have hprod : (blockPart X * X) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [blockPart, Matrix.of_apply]
    split_ifs with h₁
    · by_cases hik : (k : ℕ) < i + 2
      · rw [hX.apply_eq_zero hik, zero_mul]
      · rw [hX.apply_eq_zero (i := k) (j := j) (by omega), mul_zero]
    · exact zero_mul _
  rw [Matrix.add_apply, Matrix.add_apply, hprod, add_zero]
  simp only [blockPart, Matrix.of_apply]
  split_ifs with h
  · exact CharTwo.add_self_eq_zero _
  · rw [zero_add, hX.apply_eq_zero (by omega)]

/-- A matrix vanishing outside the off-diagonal block `{i < 4} × {4 ≤ j}` squares to zero. -/
private theorem mul_self_eq_zero_of_apply_eq_zero {Y : Matrix (Fin n) (Fin n) R}
    (hY : ∀ i j : Fin n, ¬((i : ℕ) < 4 ∧ 4 ≤ (j : ℕ)) → Y i j = 0) : Y * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < 4
  · rw [hY i k (by omega), zero_mul]
  · rw [hY k j (by omega), mul_zero]

/-- **Inversion is conjugation on `U^2` in characteristic two, up to size seven.** Over a ring of
characteristic two, every element `Q` of the derived subgroup `U^2` of `Uₙ₊₁(R)` with `n ≤ 6` is
conjugate to `Q⁻¹` inside `U^2`. -/
theorem isConj_inv_superdiagonalSubgroup_two [CharP R 2] (hn : n ≤ 6)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) : IsConj Q Q⁻¹ := by
  set X : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (((Q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1 with hXdef
  have hX : VanishesBelow 2 X := (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 Q.property
  have hQX : (((Q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 + X := by rw [hXdef, add_sub_cancel]
  have hXd := vanishesBelow_blockPart hX
  -- `D = 1 + blockPart X` is the block-diagonal part of `Q`, for blocks of sizes `4` and `n - 3`.
  have hD : (1 + blockPart X).IsUpperUnitriangular := by
    refine (isUpperUnitriangular_iff _).2 ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne', hXd.apply_eq_zero (by omega), add_zero]
    · rw [Matrix.add_apply, Matrix.one_apply_eq, hXd.apply_eq_zero (by omega), add_zero]
  let D : superdiagonalSubgroup (R := R) (n := n + 1) 2 :=
    ⟨⟨hD.toGL, toGL_mem_upperUnitriangularGroup hD⟩, by
      rw [mem_superdiagonalSubgroup_iff_vanishesBelow]
      simpa only [IsUpperUnitriangular.coe_toGL, add_sub_cancel_left] using hXd⟩
  have hDX : (((D : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 + blockPart X := hD.coe_toGL
  -- In characteristic two, `1 + Y` is an involution when `Y * Y = 0`.
  have hinv {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hY : Y * Y = 0) :
      (1 + Y) * (1 + Y) = 1 := by
    rw [← pow_two, add_pow_expChar_of_commute 2 (Commute.one_left Y), one_pow, pow_two, hY,
      add_zero]
  -- Both `D` and `D * Q` are involutions.
  have hDD : D * D = 1 := superdiagonalSubgroup_ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one]
    rw [hDX, hinv (blockPart_mul_blockPart (by omega) hX)]
  have hDQ : D * Q * (D * Q) = 1 := superdiagonalSubgroup_ext <| by
    have hDQX : (1 + blockPart X) * (1 + X) = 1 + (blockPart X + X + blockPart X * X) := by
      noncomm_ring
    simp only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one]
    rw [hDX, hQX, hDQX, hinv (mul_self_eq_zero_of_apply_eq_zero fun i j hij ↦
      blockPart_mul_apply_eq_zero (by omega) hX hij)]
  -- So `Q = D * (D * Q)` is a product of two involutions, and `D` conjugates it to its inverse.
  refine isConj_iff.2 ⟨D, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hDD, eq_inv_iff_mul_eq_one, ← hDQ]
  group

end CharTwo

/-! ### Characteristic three and size seven -/

section CharThree

variable [CharP R 3]

/-- **The fourth power in characteristic three.** For `Q` in the derived subgroup `U^2` of
`U₇(R)` over a ring of characteristic three, `Q ^ 4 = Q + Q₀₂ Q₂₄ Q₄₆ E₀₆`. -/
theorem coe_pow_four_eq_add_single {Q : upperUnitriangularGroup (Fin 7) R}
    (hQ : Q ∈ superdiagonalSubgroup 2) :
    (((Q ^ 4 : upperUnitriangularGroup (Fin 7) R) : GL (Fin 7) R) : Matrix (Fin 7) (Fin 7) R) =
      ((Q : GL (Fin 7) R) : Matrix (Fin 7) (Fin 7) R) + single 0 6
        ((Q : GL (Fin 7) R) 0 2 * (Q : GL (Fin 7) R) 2 4 * (Q : GL (Fin 7) R) 4 6) := by
  set G : Matrix (Fin 7) (Fin 7) R := ((Q : GL (Fin 7) R) : Matrix (Fin 7) (Fin 7) R)
  have hX : VanishesBelow 2 (G - 1) := (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 hQ
  -- The cube of `G - 1` vanishes below the sixth superdiagonal, that is, off the corner.
  have hcube : (G - 1) ^ 3 = single 0 6 (G 0 2 * G 2 4 * G 4 6) := by
    ext i j
    by_cases hij : (i : ℕ) = 0 ∧ (j : ℕ) = 6
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 6 := ⟨Fin.ext hij.1, Fin.ext hij.2⟩
      rw [single_apply_same, pow_succ, (hX.pow 2).mul_apply_eq_mul hX (k := 4) rfl (by simp),
        pow_two, hX.mul_apply_eq_mul hX (k := 2) rfl (by simp)]
      simp [Matrix.sub_apply, Matrix.one_apply_ne]
    · have hne : ¬((0 : Fin 7) = i ∧ (6 : Fin 7) = j) := fun h ↦ hij ⟨by rw [← h.1]; rfl,
        by rw [← h.2]; rfl⟩
      exact ((hX.pow 3).apply_eq_zero (by omega)).trans (single_apply_of_ne _ _ _ _ _ hne).symm
  have hfrob : G ^ 3 = 1 + (G - 1) ^ 3 := by
    simpa using add_pow_expChar_of_commute 3 (Commute.one_left (G - 1))
  have hfour : (G - 1) ^ 4 = 0 := hX.pow_eq_zero (by norm_num)
  calc (((Q ^ 4 : upperUnitriangularGroup (Fin 7) R) : GL (Fin 7) R) :
        Matrix (Fin 7) (Fin 7) R) = G ^ 3 * (1 + (G - 1)) := by
        rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, add_sub_cancel, ← pow_succ]
    _ = G + (G - 1) ^ 3 + (G - 1) ^ 4 := by rw [hfrob]; noncomm_ring
    _ = G + single 0 6 (G 0 2 * G 2 4 * G 4 6) := by rw [hfour, add_zero, hcube]

omit [CharP R 3] in
/-- If `G - 1` vanishes below the second superdiagonal of a `7 × 7` matrix, then
`e₂₆(t) (G + Q₀₂ t E₀₆) = G e₂₆(t)` for `t = G₂₄ G₄₆`. -/
private theorem one_add_single_mul_add_single {G : Matrix (Fin 7) (Fin 7) R}
    (hX : VanishesBelow 2 (G - 1)) :
    (1 + single 2 6 (G 2 4 * G 4 6)) * (G + single 0 6 (G 0 2 * G 2 4 * G 4 6)) =
      G * (1 + single 2 6 (G 2 4 * G 4 6)) := by
  -- Off the diagonal, `G` vanishes below the second superdiagonal.
  have hG {a b : Fin 7} (hab : a ≠ b) (h : (b : ℕ) < a + 2) : G a b = 0 := by
    simpa [Matrix.sub_apply, Matrix.one_apply_ne hab] using hX.apply_eq_zero h
  have hdiag (a : Fin 7) : G a a = 1 := by
    rw [← sub_eq_zero, ← Matrix.one_apply_eq a, ← Matrix.sub_apply]
    exact hX.apply_eq_zero (by omega)
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, add_assoc]
  congr 1
  -- Compare `t E₂₆ G + c E₀₆ + t E₂₆ c E₀₆` with `G (t E₂₆)` entry by entry.
  ext a b
  by_cases hb : b = 6
  · subst hb
    by_cases ha : a = 2
    · subst ha
      simp [hdiag]
    by_cases ha0 : a = 0
    · subst ha0
      simp [mul_assoc]
    · simp [ha, Ne.symm ha0, hG ha (by omega)]
  · by_cases ha : a = 2
    · subst ha
      simp [hb, hG (Ne.symm hb) (by omega)]
    · simp [ha, hb, Ne.symm hb]

/-- **The transvection that undoes the fourth power.** For `Q` in the derived subgroup `U^2` of
`U₇(R)` over a ring of characteristic three, conjugating `Q ^ 4` by `e₂₆(Q₂₄ Q₄₆)` gives `Q`. -/
theorem transvection_mul_pow_four_mul_inv {Q : upperUnitriangularGroup (Fin 7) R}
    (hQ : Q ∈ superdiagonalSubgroup 2) :
    transvection (show (2 : Fin 7) < 6 by decide)
        ((Q : GL (Fin 7) R) 2 4 * (Q : GL (Fin 7) R) 4 6) * Q ^ 4 *
      (transvection (show (2 : Fin 7) < 6 by decide)
        ((Q : GL (Fin 7) R) 2 4 * (Q : GL (Fin 7) R) 4 6))⁻¹ = Q := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Units.ext ?_)
  rw [coe_mul, coe_mul, coe_pow_four_eq_add_single hQ, coe_transvection,
    coe_transvectionUnit_eq_one_add_single]
  exact one_add_single_mul_add_single ((mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 hQ)

/-- **The fourth power is conjugate in characteristic three.** Over a ring of characteristic three,
every element `Q` of the derived subgroup `U^2` of `U₇(R)` is conjugate to `Q ^ 4` inside `U^2`,
by the transvection `e₂₆(Q₂₄ Q₄₆)`. -/
theorem isConj_pow_four_superdiagonalSubgroup_two (Q : superdiagonalSubgroup (R := R) (n := 7) 2) :
    IsConj Q (Q ^ 4) := by
  have h26 : (2 : Fin 7) < 6 := by decide
  set t : R := ((Q : upperUnitriangularGroup (Fin 7) R) : GL (Fin 7) R) 2 4 *
    ((Q : upperUnitriangularGroup (Fin 7) R) : GL (Fin 7) R) 4 6
  refine (isConj_iff.2 ⟨⟨transvection h26 t, transvection_mem_superdiagonalSubgroup h26
    (by decide) t⟩, Subtype.ext ?_⟩).symm
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow] using
    transvection_mul_pow_four_mul_inv Q.property

end CharThree

/-! ### Outer powering -/

/-- **Outer powering in small rank** (Harpaz–Wittenberg, Lemma 4.7). Let `R` be a ring of prime
characteristic `p` and `n ≤ 6`. Every power `Q ^ a` with `a ≡ 1 [MOD p]` of an element `Q` of the
derived subgroup `U^2` of `Uₙ₊₁(R)` is conjugate to `Q` inside `U^2`. -/
theorem isConj_pow_superdiagonalSubgroup_two (p : ℕ) [Fact p.Prime] [CharP R p] (hn : n ≤ 6)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) {a : ℕ} (ha : a ≡ 1 [MOD p]) :
    IsConj Q (Q ^ a) := by
  have hp := (Fact.out : p.Prime).two_le
  -- Powers of `Q` only depend on the exponent modulo `p ^ m` once `n + 1 ≤ 2 p ^ m`.
  have hpow {m b c : ℕ} (hm : n + 1 ≤ 2 * p ^ m) (hbc : b ≡ c [MOD p ^ m]) : Q ^ b = Q ^ c :=
    pow_eq_pow_iff_modEq.2 <| hbc.of_dvd <| orderOf_dvd_of_pow_eq_one <| Subtype.ext <| by
      simpa only [SubgroupClass.coe_pow, OneMemClass.coe_one] using
        pow_eq_one_of_mem_superdiagonalSubgroup p hm Q.property
  by_cases h2p : n + 1 ≤ 2 * p
  · -- The exponent of `U^2` divides `p`, so `Q ^ a = Q`.
    rw [hpow (m := 1) (by simpa using h2p) (by simpa using ha), pow_one]
  obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
  · -- The exponent of `U^2` divides `4`, and `Q ^ 3 = Q⁻¹` is conjugate to `Q`.
    obtain h | h : a ≡ 1 [MOD 2 ^ 2] ∨ a ≡ 3 [MOD 2 ^ 2] := by
      simp only [Nat.ModEq] at ha ⊢
      omega
    · rw [hpow (by omega) h, pow_one]
    · have h3 : Q ^ 3 = Q⁻¹ := eq_inv_of_mul_eq_one_left <| by
        rw [← pow_succ, hpow (m := 2) (b := 3 + 1) (c := 0) (by omega) (by decide), pow_zero]
      rw [hpow (by omega) h, h3]
      exact isConj_inv_superdiagonalSubgroup_two hn Q
  · -- Here `n = 6`. The exponent of `U^2` divides `9`, and `Q ^ 4` is conjugate to `Q`.
    obtain rfl : n = 6 := by omega
    have h4 : IsConj Q (Q ^ 4) := isConj_pow_four_superdiagonalSubgroup_two Q
    obtain h | h | h : a ≡ 1 [MOD 3 ^ 2] ∨ a ≡ 4 [MOD 3 ^ 2] ∨ a ≡ 4 * 4 [MOD 3 ^ 2] := by
      simp only [Nat.ModEq] at ha ⊢
      omega
    · rw [hpow (by omega) h, pow_one]
    · rwa [hpow (by omega) h]
    · rw [hpow (by omega) h, pow_mul]
      exact h4.trans (h4.pow 4)

/-- In prime characteristic `p` and for `n ≤ 6`, `p` is a modulus for the powering of the
conjugacy classes of the derived subgroup `U^2` of `Uₙ₊₁(R)`. -/
theorem isConjPowModulus_superdiagonalSubgroup_two (p : ℕ) [Fact p.Prime] [CharP R p]
    (hn : n ≤ 6) : IsConjPowModulus (superdiagonalSubgroup (R := R) (n := n + 1) 2) p :=
  isConjPowModulus_iff_pow_eq_self.2 fun a _ ha C ↦ by
    obtain ⟨Q, rfl⟩ := ConjClasses.mk_surjective C
    rw [ConjClasses.mk_pow, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_pow_superdiagonalSubgroup_two p hn Q ha).symm

/-- **The outer exponent of `U^2` in characteristic two.** Over a ring of characteristic two and
for `n ≤ 6`, the outer exponent of the derived subgroup `U^2` of `Uₙ₊₁(R)` is `1`: every odd power
of an element is conjugate to it. -/
theorem outerExponent_superdiagonalSubgroup_two_eq_one [CharP R 2] (hn : n ≤ 6) :
    outerExponent (superdiagonalSubgroup (R := R) (n := n + 1) 2) = 1 := by
  refine outerExponent_eq_one_iff.2 (isConjPowModulus_iff_pow_eq_self.2 fun a ha _ C ↦ ?_)
  -- The exponent divides `4`, so a power prime to it is odd unless the exponent is `1`.
  have hd := exponent_superdiagonalSubgroup_dvd (R := R) (n := n + 1) 2 (r := 2) (m := 2)
    (by omega)
  rcases Nat.even_or_odd a with he | ho
  · have h1 : Monoid.exponent (superdiagonalSubgroup (R := R) (n := n + 1) 2) = 1 := by
      obtain ⟨k, -, hdk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rcases k with _ | k
      · simpa using hdk
      · refine absurd (Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right ?_ ha))
          (Nat.not_odd_iff_even.2 he)
        exact hdk ▸ dvd_pow_self 2 k.succ_ne_zero
    rw [C.pow_eq_pow_of_modEq (b := 1) (by rw [h1]; exact Nat.modEq_one), C.pow_one]
  · exact isConjPowModulus_superdiagonalSubgroup_two 2 hn |>.pow_eq_pow C ha
      (Nat.coprime_one_left _) (Nat.odd_iff.1 ho) |>.trans C.pow_one

/-- **The outer exponent of `U^2` in odd characteristic.** Over a ring of odd prime
characteristic `p` and for `2 ≤ n ≤ 6`, the outer exponent of the derived subgroup `U^2` of
`Uₙ₊₁(R)` is `p`. -/
theorem outerExponent_superdiagonalSubgroup_two_eq (p : ℕ) [Fact p.Prime] [CharP R p]
    (hp : p ≠ 2) (hn₂ : 2 ≤ n) (hn : n ≤ 6) :
    outerExponent (superdiagonalSubgroup (R := R) (n := n + 1) 2) = p := by
  have hprime := (Fact.out : p.Prime)
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one hprime.one_lt.ne'
  refine (hprime.eq_one_or_self_of_dvd _ (outerExponent_dvd_iff.2
    (isConjPowModulus_superdiagonalSubgroup_two p hn))).resolve_left fun h1 ↦ ?_
  -- Otherwise squaring fixes every conjugacy class, since `2` is prime to the exponent, which
  -- divides `p ^ 2`. But conjugation does not change the `(0, 2)` entry, which squaring doubles.
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have h2 : (2 : ℕ).Coprime (Monoid.exponent (superdiagonalSubgroup (R := R) (n := n + 1) 2)) :=
    Nat.Coprime.coprime_dvd_right (exponent_superdiagonalSubgroup_dvd p (m := 2) (by nlinarith))
      (Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hprime).2 hp.symm))
  have h02 : (⟨0, by omega⟩ : Fin (n + 1)) < ⟨2, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
  let E : superdiagonalSubgroup (R := R) (n := n + 1) 2 :=
    ⟨transvection h02 1, transvection_mem_superdiagonalSubgroup h02 (by simp) 1⟩
  have hE := (outerExponent_eq_one_iff.1 h1).pow_eq_pow (ConjClasses.mk E) h2
    (Nat.coprime_one_left _) Nat.modEq_one
  rw [ConjClasses.mk_pow, ConjClasses.mk_pow, pow_one, ConjClasses.mk_eq_mk_iff_isConj] at hE
  obtain ⟨c, hc⟩ := isConj_iff.1 hE
  have hc' : (c : upperUnitriangularGroup (Fin (n + 1)) R) * transvection h02 (1 + 1) *
      (c : upperUnitriangularGroup (Fin (n + 1)) R)⁻¹ = transvection h02 1 := by
    rw [transvection_add, ← pow_two]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow] using
      congrArg Subtype.val hc
  have hentry := congrArg (fun g : upperUnitriangularGroup (Fin (n + 1)) R ↦
    (g : GL (Fin (n + 1)) R) ⟨0, by omega⟩ ⟨2, by omega⟩) hc'
  rw [conj_apply_of_le_add _ (transvection_mem_superdiagonalSubgroup (r := 2) h02 le_rfl _)
      le_rfl,
    coe_transvection_apply_same, coe_transvection_apply_same, add_eq_left] at hentry
  exact one_ne_zero hentry

end TauCeti.UpperUnitriangularGroup
