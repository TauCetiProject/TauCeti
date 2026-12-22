/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Sign
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The torus partition function as a combination of four determinants

On a torus one Kasteleyn determinant does not count the tilings: in the Leibniz expansion of
`det K_{ab}` a torus tiling of height change `(h₁, h₂)` has the sign
`(−1)^{h₁ h₂ + (n₂ + 1 + b) h₁ + (n₁ + 1 + a) h₂}` (`IsTorusTiling.torusTilingSign_eq`). Let
`ε_{ab} = −1` if `a ≡ n₁` and `b ≡ n₂` modulo `2`, and `ε_{ab} = 1` otherwise, so that
`ε_{ab} = (−1)^{(n₁ + 1 + a)(n₂ + 1 + b)}`. Multiplied by `ε_{ab}`, the sign of the tiling becomes
`(−1)^{(n₁ + 1 + a + h₁)(n₂ + 1 + b + h₂)}`, and as `(a, b)` runs over `{0, 1}²` the two factors
of the exponent run over all pairs of parities, of which one is odd-odd. So the four signs of
every tiling add up to `1 + 1 + 1 − 1 = 2`, whatever its height change, and for every `L`-periodic
weight, of any signs, the torus partition function is
`Z = (ε₀₀ det K₀₀ + ε₀₁ det K₀₁ + ε₁₀ det K₁₀ + ε₁₁ det K₁₁) / 2`.

For nonnegative weights `|det K_{ab}| ≤ Z`, since `det K_{ab}` is a signed sum of the terms of
`Z`. So `Z⁻¹` times the formula writes `1` as a sum of four coefficients `ε_{ab} det K_{ab} / (2Z)`
of absolute value at most `1/2`, the weights with which the four matrices enter the correlation
functions of the torus Boltzmann measure.

## Main definitions

* `TauCeti.torusDetSign n₁ n₂ a b`: the sign `ε_{ab}`.

## Main statements

* `TauCeti.IsTorusTiling.sum_torusDetSign_mul_torusTilingSign`: for every torus tiling the four
  signs weighted by `ε_{ab}` sum to `2`.
* `TauCeti.torus_partitionFunction_eq`: **the torus partition function** is half the sum of the
  four determinants weighted by `ε_{ab}`.
* `TauCeti.abs_det_twistedKasteleyn_le`: `|det K_{ab}| ≤ Z` for nonnegative weights.
* `TauCeti.sum_torusDetSign_mul_det_div_eq_one`, `TauCeti.abs_torusDetSign_mul_det_div_le`: the
  coefficients `ε_{ab} det K_{ab} / (2Z)` sum to `1` and are at most `1/2` in absolute value.
* `TauCeti.torusPartitionFunction_eq_sum_choice`: the torus partition function as a sum over the
  choices of a direction at every white face of the fundamental domain.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 3.10.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Lemma 7.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), equation (3).
-/

public section

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-! ### The signs of the four determinants -/

variable (n₁ n₂) in
/-- The sign `ε_{ab}` of `det K_{ab}` in the torus partition function: `−1` if `a ≡ n₁` and
`b ≡ n₂` modulo `2`, and `1` otherwise. -/
def torusDetSign (a b : Fin 2) : ℝ :=
  if (a : ℕ) ≡ n₁ [MOD 2] ∧ (b : ℕ) ≡ n₂ [MOD 2] then -1 else 1

theorem torusDetSign_def (a b : Fin 2) : torusDetSign n₁ n₂ a b =
    if (a : ℕ) ≡ n₁ [MOD 2] ∧ (b : ℕ) ≡ n₂ [MOD 2] then -1 else 1 :=
  (rfl)

/-- `ε_{ab}` as a power of `−1`. -/
theorem torusDetSign_eq_neg_one_pow (a b : Fin 2) :
    torusDetSign n₁ n₂ a b = (-1) ^ ((n₁ + 1 + (a : ℕ)) * (n₂ + 1 + (b : ℕ))) := by
  have key (n c : ℕ) : c ≡ n [MOD 2] ↔ Odd (n + 1 + c) := by
    rw [Nat.ModEq, Nat.odd_iff]
    omega
  simp only [torusDetSign_def, key, ← Nat.odd_mul]
  split_ifs with h
  · exact h.neg_one_pow.symm
  · exact (Nat.not_odd_iff_even.1 h).neg_one_pow.symm

@[simp] theorem abs_torusDetSign (a b : Fin 2) : |torusDetSign n₁ n₂ a b| = 1 := by
  rw [torusDetSign_eq_neg_one_pow, abs_neg_one_pow]

/-- As `(a, b)` runs over `{0, 1}²`, the parities of `(x + a, y + b)` run over all four pairs, and
`(−1)^{(x + a)(y + b)}` is `−1` for the odd-odd pair only. -/
private theorem sum_neg_one_pow_add_mul_add (x y : ℕ) :
    ∑ a : Fin 2, ∑ b : Fin 2, (-1 : ℝ) ^ ((x + (a : ℕ)) * (y + (b : ℕ))) = 2 := by
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy <;>
    simp [pow_mul, hx.neg_one_pow, hy.neg_one_pow, hx.add_one.neg_one_pow,
      hy.add_one.neg_one_pow] <;> norm_num

variable [NeZero n₁] [NeZero n₂]

/-- **The four signs of a torus tiling, weighted by `ε_{ab}`, sum to `2`**, whatever its height
change. -/
theorem IsTorusTiling.sum_torusDetSign_mul_torusTilingSign {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    ∑ a, ∑ b, torusDetSign n₁ n₂ a b * torusTilingSign n₁ n₂ a b M = 2 := by
  rw [← sum_neg_one_pow_add_mul_add (n₁ + 1 + (heightChange n₁ n₂ M).1)
    (n₂ + 1 + (heightChange n₁ n₂ M).2)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [torusDetSign_eq_neg_one_pow, h.torusTilingSign_eq, ← pow_add]
  congr 1
  ring

/-! ### The partition function -/

variable {w : TriEdge → ℝ}

/-- **The torus partition function.** For every `L`-periodic weight `w`, of any signs,
`Z = (ε₀₀ det K₀₀ + ε₀₁ det K₀₁ + ε₁₀ det K₁₀ + ε₁₁ det K₁₁) / 2`, where `ε_{ab} = −1` exactly when
`(a, b) ≡ (n₁, n₂)` modulo `2` and `ε_{ab} = 1` otherwise. -/
theorem torus_partitionFunction_eq
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) :
    torusPartitionFunction n₁ n₂ w =
      (∑ a, ∑ b, torusDetSign n₁ n₂ a b * (twistedKasteleyn n₁ n₂ w a b).det) / 2 := by
  classical
  rw [eq_div_iff two_ne_zero, torusPartitionFunction_eq_sum (NeZero.pos n₁) (NeZero.pos n₂),
    Finset.sum_mul]
  simp_rw [det_twistedKasteleyn_eq_sum_of_periodic hw, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp_rw [← Finset.sum_mul]
  rw [((Set.Finite.mem_toFinset _).1 hM).sum_torusDetSign_mul_torusTilingSign, mul_comm]

/-- **`|det K_{ab}| ≤ Z`** for a nonnegative `L`-periodic weight: `det K_{ab}` is a signed sum of
the terms of the partition function `Z`. -/
theorem abs_det_twistedKasteleyn_le
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (hw₀ : ∀ e, 0 ≤ w e)
    (a b : Fin 2) : |(twistedKasteleyn n₁ n₂ w a b).det| ≤ torusPartitionFunction n₁ n₂ w := by
  classical
  rw [torusPartitionFunction_eq_sum (NeZero.pos n₁) (NeZero.pos n₂),
    det_twistedKasteleyn_eq_sum_of_periodic hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun M hM => ?_)
  have hs : |torusTilingSign n₁ n₂ a b M| = 1 := by
    rcases torusTilingSign_eq_one_or_neg_one a b ((Set.Finite.mem_toFinset _).1 hM) with h | h <;>
      simp [h]
  rw [abs_mul, hs, one_mul, abs_of_nonneg (Finset.prod_nonneg fun e _ => hw₀ e)]

/-- **The coefficients `ε_{ab} det K_{ab} / (2Z)` sum to `1`** when the partition function `Z` of
the `L`-periodic weight does not vanish. -/
theorem sum_torusDetSign_mul_det_div_eq_one
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e)
    (hZ : torusPartitionFunction n₁ n₂ w ≠ 0) :
    ∑ a, ∑ b, torusDetSign n₁ n₂ a b * (twistedKasteleyn n₁ n₂ w a b).det /
      (2 * torusPartitionFunction n₁ n₂ w) = 1 := by
  simp_rw [← Finset.sum_div]
  rw [div_eq_one_iff_eq (mul_ne_zero two_ne_zero hZ), torus_partitionFunction_eq hw]
  ring

/-- **The coefficients `ε_{ab} det K_{ab} / (2Z)` are at most `1/2` in absolute value** for a
nonnegative `L`-periodic weight. -/
theorem abs_torusDetSign_mul_det_div_le
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (hw₀ : ∀ e, 0 ≤ w e)
    (a b : Fin 2) :
    |torusDetSign n₁ n₂ a b * (twistedKasteleyn n₁ n₂ w a b).det /
      (2 * torusPartitionFunction n₁ n₂ w)| ≤ 1 / 2 := by
  have h := abs_det_twistedKasteleyn_le hw hw₀ a b
  have hZ := (abs_nonneg _).trans h
  rw [abs_div, abs_mul, abs_torusDetSign, one_mul, abs_of_nonneg (mul_nonneg zero_le_two hZ)]
  exact div_le_of_le_mul₀ (mul_nonneg zero_le_two hZ) one_half_pos.le (by linarith)

/-- **The partition function as a sum over direction choices.** For an `L`-periodic weight, the
torus partition function is the sum, over the choices `f` of a direction at every white face of the
fundamental domain for which `u ↦ torusColumn u (f u)` is bijective, of the product of the weights
of the chosen edges. -/
theorem torusPartitionFunction_eq_sum_choice
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e)
    [DecidablePred fun f : Fin n₁ × Fin n₂ → Fin 3 =>
      Function.Bijective fun u => torusColumn u (f u)] :
    torusPartitionFunction n₁ n₂ w =
      ∑ f : Fin n₁ × Fin n₂ → Fin 3 with Function.Bijective fun u => torusColumn u (f u),
        ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (f u)) := by
  classical
  rw [torusPartitionFunction_eq_sum (NeZero.pos n₁) (NeZero.pos n₂)]
  refine Finset.sum_nbij' (torusChoice n₁ n₂) (choiceEdges n₁ n₂) (fun M hM => ?_)
    (fun f hf => ?_) (fun M hM => ?_) (fun f _ => torusChoice_choiceEdges f) (fun M hM => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((Set.Finite.mem_toFinset _).1 hM).bijective_torusColumn_torusChoice⟩
  · simpa [isTorusTiling_choiceEdges_iff] using hf
  · exact ((Set.Finite.mem_toFinset _).1 hM).choiceEdges_torusChoice
  · exact (prod_edge_torusChoice_eq_prod ((Set.Finite.mem_toFinset _).1 hM) hw).symm

end TauCeti
