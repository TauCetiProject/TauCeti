/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.ExponentialStructure.Count

import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Enumerative.Bell.Finpartition

/-!
# The exponential formula for exponential structures

Let `Q` be an exponential structure and let `M(n)` be the number of minimal elements of `Q n`. The
elements below an element `π` of `Q n` form the product of the `Q i` over the parts `i` of exactly
one partition of `n`, the *type* of `π`. This file proves Stanley's compositional formula. Give `π`
the weight `g k * ∏ f i`, where `i` runs over the `k` parts of its type, and let `h n` be the sum of
the weights of the elements of `Q n`. If `f 0 = 0`, then `∑ h(n) Xⁿ / (n! M(n))` is the composite of
`∑ g(k) Xᵏ / k!` with `∑ f(n) Xⁿ / (n! M(n))`. For `g = 1` this is the exponential formula.

For the partition lattices `Π_n` every `M(n)` is `1`, the type of a set partition consists of its
block sizes, and the formula is `TauCeti.egf_sum_finpartition_eq_subst`. The general case follows
from this one: the number of elements of type `p` in `Q n`, divided by `M(n)`, is the number of set
partitions with block sizes `p`, divided by the product of the `M(i)` over the parts `i` of `p`.

## Main definitions

* `TauCeti.ExponentialStructure.denomEGF Q a`: the series `∑ a(n) Xⁿ / (n! M(n))`.

## Main results

* `TauCeti.IsExponentialStructure.one_div_denom_smul_sum_eq_sum_partition`: the sum over `Q n`
  of any weight that depends only on the type, as a sum over the partitions of `n`.
* `TauCeti.IsExponentialStructure.denomEGF_sum_eq_subst`: the compositional formula.
* `TauCeti.IsExponentialStructure.denomEGF_sum_eq_exp`: the exponential formula.
* `TauCeti.IsExponentialStructure.denomEGF_natCard_eq_exp`: the numbers of elements of the `Q n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Theorem 5.5.4 and Corollary 5.5.5.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82,
  Theorem 3.2 and Corollary 3.3.
* The definition is adapted from `denomEGF` in `EnumerativeCombinatorics/Definitions.lean`, and
  `denomEGF_eq_egf`, `denomEGF_sum_eq_subst` and `denomEGF_sum_eq_exp` from `denomEGF_eq_egf`,
  `IsExponentialStructure.denomEGF_eq_subst` and `IsExponentialStructure.denomEGF_eq_exp_subst` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`, of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The theorems there assume `g 0 = 1`; here `g 0` is
  arbitrary.
-/

public section

open Finset PowerSeries
open scoped Nat

namespace TauCeti

namespace ExponentialStructure

section Semiring

variable {K : Type*} [Semiring K] [Algebra ℚ K] (Q : ℕ → Type*) [∀ n, LE (Q n)]

/-- The generating function `∑ a(n) Xⁿ / (n! M(n))` of a sequence `a` with values in a `ℚ`-algebra,
where `M(n)` is the number `TauCeti.ExponentialStructure.denom Q n` of minimal elements of `Q n`. -/
noncomputable def denomEGF (a : ℕ → K) : K⟦X⟧ :=
  PowerSeries.mk fun n => algebraMap ℚ K (1 / (n ! * denom Q n)) * a n

@[simp]
theorem coeff_denomEGF (a : ℕ → K) (n : ℕ) :
    coeff n (denomEGF Q a) = algebraMap ℚ K (1 / (n ! * denom Q n)) * a n := by
  simp [denomEGF]

/-- The series `∑ a(n) Xⁿ / (n! M(n))` is the exponential generating function of `a(n) / M(n)`. -/
theorem denomEGF_eq_egf (a : ℕ → K) :
    denomEGF Q a = egf fun n => algebraMap ℚ K (1 / denom Q n) * a n := by
  ext n
  rw [coeff_denomEGF, coeff_egf, ← mul_assoc, ← map_mul, one_div_mul_one_div]

@[simp]
theorem denomEGF_zero : denomEGF Q (0 : ℕ → K) = 0 := by
  ext n
  simp

@[simp]
theorem denomEGF_add (a b : ℕ → K) : denomEGF Q (a + b) = denomEGF Q a + denomEGF Q b := by
  ext n
  simp [mul_add]

@[simp]
theorem denomEGF_smul {S : Type*} [Semiring S] [Module S K] (s : S) (a : ℕ → K) :
    denomEGF Q (s • a) = s • denomEGF Q a := by
  ext n
  let _ : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℚ
  simp only [coeff_denomEGF, PowerSeries.coeff_smul, Pi.smul_apply, ← Algebra.smul_def,
    smul_comm _ s]

/-- For the partition lattices, whose denominators are `1`, the series `∑ a(n) Xⁿ / (n! M(n))` is
the exponential generating function. -/
@[simp]
theorem denomEGF_finpartition (a : ℕ → K) :
    denomEGF (fun n => Finpartition (univ : Finset (Fin n))) a = egf a := by
  simp [denomEGF_eq_egf]

end Semiring

end ExponentialStructure

namespace IsExponentialStructure

open ExponentialStructure

variable {Q : ℕ → Type*} [∀ n, PartialOrder (Q n)] {K : Type*}

section Semiring

variable [Semiring K] [Algebra ℚ K]

/-- The constant coefficient of `∑ a(n) Xⁿ / (n! M(n))` is `a 0`, because `M(0) = 1`. -/
@[simp]
theorem constantCoeff_denomEGF (hQ : IsExponentialStructure Q) (a : ℕ → K) :
    constantCoeff (denomEGF Q a) = a 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, hQ]

/-- The sequence is recovered from its generating function:
`n! M(n) [Xⁿ] ∑ a(m) Xᵐ / (m! M(m)) = a(n)`. -/
theorem factorial_mul_denom_mul_coeff_denomEGF (hQ : IsExponentialStructure Q) (a : ℕ → K)
    (n : ℕ) : (n ! * denom Q n : K) * coeff n (denomEGF Q a) = a n := by
  have hM : (denom Q n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (denom_pos hQ n).ne'
  simpa only [coeff_denomEGF, map_mul, map_natCast, map_one, one_mul, mul_assoc] using
    congrArg (fun r : ℚ => algebraMap ℚ K r * a n)
      (mul_one_div_cancel (by positivity : (n ! * denom Q n : ℚ) ≠ 0))

/-- A sequence is determined by its generating function `∑ a(n) Xⁿ / (n! M(n))`. -/
@[simp]
theorem denomEGF_inj (hQ : IsExponentialStructure Q) {a b : ℕ → K} :
    denomEGF Q a = denomEGF Q b ↔ a = b :=
  ⟨fun h => funext fun n => by
    rw [← hQ.factorial_mul_denom_mul_coeff_denomEGF a n, h,
      hQ.factorial_mul_denom_mul_coeff_denomEGF], fun h => h ▸ rfl⟩

end Semiring

/-- Let the weights lie in a `ℚ`-module. If an element of `Q n` of type `p` has the weight `G p`,
then the sum of the weights, divided by `M(n)`, is the sum over the partitions `p` of `n` of
`G p / ∏ M(i)` times the number of partitions of `Fin n` with block sizes `p`. The product is over
the parts `i` of `p`. -/
theorem one_div_denom_smul_sum_eq_sum_partition {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (hQ : IsExponentialStructure Q) {n : ℕ} [Fintype (Q n)] (w : Q n → V) (G : n.Partition → V)
    (hw : ∀ π, ∃ p : n.Partition,
      Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) ∧ w π = G p) :
    (1 / denom Q n : ℚ) • ∑ π, w π =
      ∑ p : n.Partition, p.parts.bell • (1 / (p.parts.map (denom Q)).prod : ℚ) • G p := by
  classical
  choose t ht hwt using hw
  have hiff (π : Q n) (p : n.Partition) :
      t π = p ↔ Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) :=
    ⟨fun h => h ▸ ht π, (hQ.existsUnique_nonempty_orderIso_Iic π).unique (ht π)⟩
  simp_rw [hwt]
  rw [← sum_card_filter_nsmul_eq_sum_comp (g := t) (fun _ _ => mem_univ _) G, smul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hN := hQ.natCard_nonempty_orderIso_Iic_mul_prod_denom p
  simp_rw [← hiff] at hN
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hN
  have hM : (denom Q n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (denom_pos hQ n).ne'
  have hP : ((p.parts.map (denom Q)).prod : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <|
    Multiset.prod_ne_zero fun h => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact (denom_pos hQ i).ne' hi
  have key : (1 / denom Q n : ℚ) * #{π | t π = p} =
      p.parts.bell * (1 / (p.parts.map (denom Q)).prod) := by
    field_simp
    exact_mod_cast hN
  simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using congrArg (· • G p) key

variable [CommRing K] [Algebra ℚ K] [∀ n, Fintype (Q n)]

/-- **The compositional formula for exponential structures** (Stanley, *Enumerative Combinatorics*,
vol. 2, Theorem 5.5.4). Let `f 0 = 0`. Suppose that every element `π` of `Q n` has the weight
`w n π = g k * ∏ f i`, where the product is over the `k` parts `i` of the partition `p` of `n` for
which the elements below `π` form the product of the `Q i`. If `h n` is the sum of the weights of
the elements of `Q n`, then `∑ h(n) Xⁿ / (n! M(n))` is the composite of `∑ g(k) Xᵏ / k!` with
`∑ f(n) Xⁿ / (n! M(n))`. -/
theorem denomEGF_sum_eq_subst (hQ : IsExponentialStructure Q) (f g : ℕ → K) (hf : f 0 = 0)
    (w : ∀ n, Q n → K)
    (hw : ∀ n (π : Q n), ∃ p : n.Partition, Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) ∧
      w n π = g (Multiset.card p.parts) * (p.parts.map f).prod) :
    denomEGF Q (fun n => ∑ π, w n π) = (egf g).subst (denomEGF Q f) := by
  rw [denomEGF_eq_egf, denomEGF_eq_egf, ← egf_sum_finpartition_eq_subst _ _ (by simp [hf])]
  congr 1 with n
  rw [← Algebra.smul_def, hQ.one_div_denom_smul_sum_eq_sum_partition (w n)
    (fun p => g (Multiset.card p.parts) * (p.parts.map f).prod) (hw n)]
  have h := sum_finpartition_map_card_parts_eq_sum_partition (univ : Finset (Fin n))
    fun m => g (Multiset.card m) * (m.map fun i => algebraMap ℚ K (1 / denom Q i) * f i).prod
  rw [card_univ, Fintype.card_fin] at h
  simp only [Multiset.card_map, card_val, Multiset.map_map, Function.comp_def, prod_map_val] at h
  rw [h]
  refine sum_congr rfl fun p _ => ?_
  have hprod : algebraMap ℚ K (1 / (p.parts.map (denom Q)).prod) =
      (p.parts.map fun i => algebraMap ℚ K (1 / denom Q i)).prod := by
    simp [Nat.cast_multiset_prod, ← Multiset.prod_map_inv, map_multiset_prod, Multiset.map_map]
  rw [Multiset.prod_map_mul, mul_left_comm, Algebra.smul_def (R := ℚ), hprod]

/-- **The exponential formula for exponential structures** (Stanley, *Enumerative Combinatorics*,
vol. 2, Corollary 5.5.5). Let `f 0 = 0`. Suppose that every element `π` of `Q n` has the weight
`w n π = ∏ f i`, where the product is over the parts `i` of the partition `p` of `n` for which the
elements below `π` form the product of the `Q i`. If `h n` is the sum of the weights of the elements
of `Q n`, then `∑ h(n) Xⁿ / (n! M(n))` is the exponential of `∑ f(n) Xⁿ / (n! M(n))`. -/
theorem denomEGF_sum_eq_exp (hQ : IsExponentialStructure Q) (f : ℕ → K) (hf : f 0 = 0)
    (w : ∀ n, Q n → K)
    (hw : ∀ n (π : Q n), ∃ p : n.Partition, Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) ∧
      w n π = (p.parts.map f).prod) :
    denomEGF Q (fun n => ∑ π, w n π) = (exp K).subst (denomEGF Q f) := by
  rw [← egf_one]
  exact hQ.denomEGF_sum_eq_subst f 1 hf w (by simpa using hw)

omit [∀ n, Fintype (Q n)] in
/-- The numbers of elements of the members of an exponential structure satisfy
`∑ #(Q n) Xⁿ / (n! M(n)) = exp (∑_{n ≥ 1} Xⁿ / (n! M(n)))`. -/
theorem denomEGF_natCard_eq_exp (hQ : IsExponentialStructure Q) :
    denomEGF Q (fun n => (Nat.card (Q n) : K)) =
      (exp K).subst (denomEGF Q fun n => if n = 0 then 0 else 1) := by
  have := hQ.finite
  have (n : ℕ) := Fintype.ofFinite (Q n)
  rw [← hQ.denomEGF_sum_eq_exp _ (by simp) (fun _ _ => 1) fun n π => ?_]
  · simp
  · obtain ⟨p, hp⟩ := hQ.exists_nonempty_orderIso_Iic π
    refine ⟨p, hp, (Multiset.prod_eq_one fun x hx => ?_).symm⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
    simp [(p.parts_pos hi).ne']

end IsExponentialStructure

end TauCeti
