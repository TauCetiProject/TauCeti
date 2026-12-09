/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination

/-!
# A scale-invariant root bound for monic polynomials

Let `p = Xᵈ + a_{d-1} X^{d-1} + ⋯ + a₀` be a monic polynomial over a normed field whose
coefficients satisfy `‖aᵢ‖ ≤ c^(d - i)`. Then every root `z` of `p` satisfies `‖z‖ ≤ 2 c`
(`Polynomial.IsRoot.norm_le_two_mul`). Unlike Cauchy's bound `‖z‖ < 1 + maxᵢ ‖aᵢ‖`
(`Polynomial.IsRoot.norm_lt_cauchyBound`), this bound is homogeneous: replacing the roots `z` by
`t z` multiplies `aᵢ` by `t^(d - i)`, and the bound by `‖t‖`. It is a form of Fujiwara's bound
`‖z‖ ≤ 2 maxᵢ ‖aᵢ‖^(1 / (d - i))`, stated without fractional powers.

If `‖z‖ > 2 c`, then `‖aᵢ zⁱ‖ ≤ 2^-(d - i) ‖z‖ᵈ`, and these weights sum to less than one, which
contradicts `zᵈ = -∑_{i < d} aᵢ zⁱ`.

Cauchy's bound, read off a bound `B` on the coefficients, gives `‖z‖ < B + 1`
(`Polynomial.IsRoot.norm_lt_add_one`). For the multiset `s` of roots of `∏_{a ∈ s} (X - a)`,
whose coefficients are `± s.esymm k` (`Multiset.norm_coeff_prod_X_sub_C`), it bounds the elements
of `s` by its elementary symmetric functions (`Multiset.norm_lt_add_one_of_norm_esymm_le`).

The converse bound of the coefficients by the roots is
`‖s.esymm k‖ ≤ (card s).choose k * M ^ k` for a multiset `s` of elements of norm at most `M`
(`Multiset.norm_esymm_le`), and likewise the power sums satisfy
`‖∑_{a ∈ s} aᵏ‖ ≤ card s * M ^ k` (`Multiset.norm_sum_map_pow_le`). Without a uniform bound `M`,
the triangle inequality gives `‖s.esymm k‖ ≤ (s.map norm).esymm k`
(`Multiset.norm_esymm_le_esymm_map_norm`).

## References

* M. Fujiwara, *Über die obere Schranke des absoluten Betrages der Wurzeln einer algebraischen
  Gleichung*, Tôhoku Math. J. 10 (1916), 167–171.
-/

public section

namespace Polynomial

variable {K : Type*} [NormedField K]

/-- **A Fujiwara-type root bound.** If the coefficients of a monic polynomial `p` of degree `d`
satisfy `‖p.coeff i‖ ≤ c ^ (d - i)` for every `i < d`, then every root `z` of `p` satisfies
`‖z‖ ≤ 2 * c`. -/
theorem IsRoot.norm_le_two_mul {p : K[X]} (hp : p.Monic) {c : ℝ}
    (hc : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ c ^ (p.natDegree - i)) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ 2 * c := by
  set d := p.natDegree
  by_contra! hlt
  -- `c ≥ 0` because the coefficient of `X^(d - 1)` has norm at most `c` (a root forces `d > 0`).
  have hd : 0 < d := by
    by_contra! h
    have hp1 : p = 1 := hp.natDegree_eq_zero.1 (Nat.le_zero.1 h)
    simp [hp1] at hz
  have hc₀ : 0 ≤ c := by
    simpa [Nat.sub_sub_self hd] using (norm_nonneg _).trans (hc (d - 1) (by omega))
  have hz₀ : 0 < ‖z‖ := by linarith
  -- From `zᵈ = -∑_{i < d} aᵢ zⁱ` and `c < ‖z‖ / 2`, `‖z‖ᵈ ≤ ‖z‖ᵈ ∑_{i < d} 2^-(d - i)`.
  have heq : z ^ d = -∑ i ∈ Finset.range d, p.coeff i * z ^ i := by
    have h := hz
    rw [IsRoot.def, eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at h
    linear_combination h
  have hle : ‖z‖ ^ d ≤ ‖z‖ ^ d * ∑ i ∈ Finset.range d, (2 : ℝ)⁻¹ ^ (d - i) := by
    calc ‖z‖ ^ d = ‖∑ i ∈ Finset.range d, p.coeff i * z ^ i‖ := by rw [← norm_pow, heq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range d, ‖z‖ ^ d * 2⁻¹ ^ (d - i) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow]
        calc ‖p.coeff i‖ * ‖z‖ ^ i ≤ c ^ (d - i) * ‖z‖ ^ i := by gcongr; exact hc i hi
          _ ≤ (2⁻¹ * ‖z‖) ^ (d - i) * ‖z‖ ^ i := by gcongr; linarith
          _ = ‖z‖ ^ d * 2⁻¹ ^ (d - i) := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le, mul_comm]
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- The weights `2^-(d - i)` sum to `1 - 2^-d < 1`.
  have hw : ∑ i ∈ Finset.range d, (2 : ℝ)⁻¹ ^ (d - i) < 1 := by
    rw [← Finset.sum_range_reflect]
    have h : ∀ j ∈ Finset.range d, (2 : ℝ)⁻¹ ^ (d - (d - 1 - j)) = 2⁻¹ * 2⁻¹ ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show d - (d - 1 - j) = j + 1 by omega, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < 2⁻¹ ^ d := by positivity
    linarith [show (2 : ℝ)⁻¹ * ((2⁻¹ ^ d - 1) / (2⁻¹ - 1)) = 1 - 2⁻¹ ^ d by field_simp; ring]
  have := mul_lt_mul_of_pos_left hw (pow_pos hz₀ d)
  linarith

/-- **Cauchy's bound.** If the coefficients below the top of a monic polynomial `p` have norm at
most `B`, every root `z` of `p` satisfies `‖z‖ < B + 1`. -/
theorem IsRoot.norm_lt_add_one {K : Type*} [NormedDivisionRing K] {p : K[X]} (hp : p.Monic) {B : ℝ}
    (hB : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ B) {z : K} (hz : p.IsRoot z) : ‖z‖ < B + 1 := by
  -- a root forces positive degree, so `B ≥ ‖p.coeff 0‖ ≥ 0`
  have hd : 0 < p.natDegree := by
    by_contra! h
    have hp1 : p = 1 := hp.natDegree_eq_zero.1 (Nat.le_zero.1 h)
    simp [hp1] at hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 hd)
  have hb : cauchyBound p ≤ B.toNNReal + 1 := by
    rw [cauchyBound, hp.leadingCoeff, nnNorm_one, div_one]
    gcongr
    exact Finset.sup_le fun i hi ↦ (Real.le_toNNReal_iff_coe_le hB0).2
      (hB i (Finset.mem_range.1 hi))
  have hlt : ‖z‖ < B.toNNReal + 1 := by
    exact_mod_cast (hz.norm_lt_cauchyBound hp.ne_zero).trans_le hb
  rwa [Real.coe_toNNReal _ hB0] at hlt

end Polynomial

/-- The coefficients below the top of `∏_{a ∈ s} (X - a)` are, up to sign, the elementary symmetric
functions of `s`: the coefficient of degree `i ≤ card s` has the norm of `e_(card s - i)(s)`. -/
theorem Multiset.norm_coeff_prod_X_sub_C {K : Type*} [NormedField K] {s : Multiset K} {i : ℕ}
    (hi : i ≤ Multiset.card s) :
    ‖(s.map fun a ↦ Polynomial.X - Polynomial.C a).prod.coeff i‖ =
      ‖s.esymm (Multiset.card s - i)‖ := by
  rw [Multiset.prod_X_sub_C_coeff s hi, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **Cauchy's bound for a multiset.** If the elementary symmetric functions of positive degree of
a multiset `s` have norm at most `B`, every element of `s` has norm less than `B + 1`: it is a root
of the monic polynomial `∏_{a ∈ s} (X - a)`. -/
theorem Multiset.norm_lt_add_one_of_norm_esymm_le {K : Type*} [NormedField K] {s : Multiset K}
    {B : ℝ} (hB : ∀ j ∈ Finset.Icc 1 (Multiset.card s), ‖s.esymm j‖ ≤ B) {a : K} (ha : a ∈ s) :
    ‖a‖ < B + 1 := by
  refine Polynomial.IsRoot.norm_lt_add_one
    (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a)
    (fun i hi ↦ ?_) (Polynomial.isRoot_of_mem_roots
      (by rwa [Polynomial.roots_multiset_prod_X_sub_C]))
  rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hi
  rw [Multiset.norm_coeff_prod_X_sub_C hi.le]
  exact hB _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

/-- **The triangle inequality for elementary symmetric functions.** The norm of `s.esymm k` is at
most the elementary symmetric function `esymm k` of the norms of the elements of `s`. -/
theorem Multiset.norm_esymm_le_esymm_map_norm {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] (s : Multiset R) (k : ℕ) : ‖s.esymm k‖ ≤ (s.map norm).esymm k := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  exact Multiset.sum_map_le_sum_map _ _ fun t _ ↦
    Multiset.le_prod_of_submultiplicative_of_nonneg norm norm_nonneg norm_one.le norm_mul_le t

/-- **Elementary symmetric functions are bounded by the elements.** If every element of a
multiset `s` has norm at most `M`, then `‖s.esymm k‖ ≤ (card s).choose k * M ^ k`. Since the
coefficients of `∏_{a ∈ s} (X - a)` are `± s.esymm k`, this bounds the coefficients of a monic
polynomial by its roots, converse to `Polynomial.IsRoot.norm_le_two_mul`. The argument is the
one inside the proof of Mathlib's `Polynomial.coeff_le_of_roots_le`. -/
theorem Multiset.norm_esymm_le {K : Type*} [NormedField K] {s : Multiset K} {M : ℝ}
    (hM : ∀ a ∈ s, ‖a‖ ≤ M) (k : ℕ) :
    ‖s.esymm k‖ ≤ (Multiset.card s).choose k * M ^ k := by
  rw [Multiset.esymm]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (M ^ k) fun r hr ↦ ?_).trans_eq ?_
  · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hr
    rw [Multiset.mem_powersetCard] at ht
    rw [Function.comp_apply, Multiset.norm_prod, ← ht.2]
    calc (t.map norm).prod ≤ (t.map fun _ ↦ M).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun a _ ↦ norm_nonneg a) fun a ha ↦
            hM a (Multiset.mem_of_le ht.1 ha)
      _ = M ^ Multiset.card t := by rw [Multiset.map_const', Multiset.prod_replicate]
  · rw [Multiset.card_map, Multiset.card_powersetCard, nsmul_eq_mul]

/-- **Power sums are bounded by the elements.** If every element of a multiset `s` has norm at most
`M`, then the power sum `∑_{a ∈ s} aᵏ` has norm at most `card s * M ^ k`. This is the power-sum
analogue of `Multiset.norm_esymm_le`. -/
theorem Multiset.norm_sum_map_pow_le {α : Type*} [SeminormedRing α] [NormOneClass α]
    {s : Multiset α} {M : ℝ} (hM : ∀ a ∈ s, ‖a‖ ≤ M) (k : ℕ) :
    ‖(s.map (· ^ k)).sum‖ ≤ Multiset.card s * M ^ k := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (M ^ k) fun r hr ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hr
  exact (norm_pow_le a k).trans (pow_le_pow_left₀ (norm_nonneg a) (hM a ha) k)
