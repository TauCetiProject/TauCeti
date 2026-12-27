/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Data.Nat.Totient.DivisorPhi
public import TauCeti.NumberTheory.Markoff.TraceOrder
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import TauCeti.NumberTheory.Markoff.Conic

/-!
# The number of rotation orbits on a Markoff surface over a finite field

Let `K` be a finite field with `q` elements and odd characteristic `p`, and let `c ≠ 0`. The
rotation `markoffHurwitzRotation c i` about the `i`-th coordinate permutes the nonzero points of
the level-zero surface `x₀² + x₁² + x₂² = c x₀ x₁ x₂`
(`TauCeti.markoffHurwitzNonzeroRotation`). We count the orbits of the cyclic group it generates:
with `Φ(n) = ∑_{d ∣ n} φ(d) / d` (`Nat.divisorPhi`), there are

`(q - 1) / 2 · Φ(q - 1) + (q + 1) / 2 · Φ(q + 1) - 3 q / 2 + ε`

of them, where `ε = (q - 1) / 4 + 3 q / p` when `q ≡ 1 (mod 4)` and `ε = -(q + 1) / 4` when
`q ≡ 3 (mod 4)`. For the trace-coordinate surface `x² + y² + z² = x y z` over `𝔽_p` this is Chen's
count `c_p = (p - 1) / 2 · Φ(p - 1) + (p + 1) / 2 · Φ(p + 1) + (-5 p + 11) / 4` for `p ≡ 1 (mod 4)`,
with last term `(-7 p - 1) / 4` for `p ≡ 3 (mod 4)`. For example `c₃ = 0`, `c₅ = 8` and `c₇ = 5`.

The rotation preserves each conic slice `x i = a`, and on the slice every point has period
`traceOrder (c a)` (`TauCeti.minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic`), so
the slice contributes its size divided by that order
(`TauCeti.natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_eq_sum`). Write `t = c a`.

* If `t² ≠ 4` and `X² - t X + 1` has a root in `K`, the slice has `q - 1` points (for `t ≠ 0`), and
  the roots `λ, λ⁻¹` lie in the cyclic group of `(q - 1)`-st roots of unity, with `traceOrder t`
  their order. Each `λ ≠ ±1` there arises from exactly one such trace, and from exactly two
  elements, so the sum of `1 / traceOrder t` over these traces is half the sum of the inverse
  orders over the cyclic group, minus the contributions `1` and `1 / 2` of `±1`.
* If `t² ≠ 4` and there is no root in `K`, the slice has `q + 1` points (for `t ≠ 0`), and the roots
  lie in the cyclic group of `(q + 1)`-st roots of unity of an algebraic closure, since Frobenius
  inverts them. The same pairing applies.
* The sum of the inverse orders over a cyclic group of order `n` is `Φ(n)`
  (`IsCyclic.sum_inv_orderOf`).
* The slice `a = 0` has `2 (q - 1)` points and period `4` when `-1` is a square, and is empty
  otherwise; the parabolic slices `t = ±2` have `2 q` points and periods `p` and `2 p` when `-1` is
  a square, and are empty otherwise.

## Main results

* `TauCeti.natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_eq_sum`: the number of
  rotation orbits is the sum over the slices of their sizes divided by their trace orders.
* `TauCeti.natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation`: the closed formula over
  a finite field of odd characteristic.
* `TauCeti.natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_zmod`: Chen's count
  `c_p` for the trace-coordinate surface over `𝔽_p`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, Definition 5.3.4 and Proposition 5.3.5.
* J. Bourgain, A. Gamburd and P. Sarnak, *Markoff surfaces and strong approximation: 1*,
  arXiv:1607.01530, §2.
-/

public section

namespace TauCeti

open Finset Function MulAction

/-! ### Counting the orbits slice by slice -/

section Slices

variable {K : Type*} [Field K] [Fintype K]

/-- **Rotation orbits counted by slices.** Over a finite field with `4 ≠ 0`, the number of orbits
of the rotation about coordinate `i` on the nonzero points of the level-zero surface is the sum,
over the slices `x i = a`, of the slice size divided by `traceOrder (c * a)`: every point of the
slice has exactly that period. -/
theorem natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_eq_sum (h4 : (4 : K) ≠ 0)
    (c : K) (i : Fin 3) :
    (Nat.card (orbitRel.Quotient (Subgroup.zpowers (markoffHurwitzNonzeroRotation c 0 i))
        ↥(markoffHurwitzSet 3 c 0 \ {0})) : ℚ) =
      ∑ a : K, ((markoffHurwitzConic c 0 i a).ncard : ℚ) / traceOrder (c * a) := by
  classical
  rw [natCast_natCard_orbitRelQuotient_zpowers_eq_sum_inv]
  -- Every point of the slice `x i = a` has period `traceOrder (c * a)`.
  have hper (x : ↥(markoffHurwitzSet 3 c 0 \ {0})) :
      minimalPeriod (markoffHurwitzNonzeroRotation c 0 i • ·) x =
        traceOrder (c * (x : Fin 3 → K) i) := by
    have hfun : (markoffHurwitzNonzeroRotation c 0 i • · : _ → _) =
        markoffHurwitzNonzeroRotation c 0 i := funext fun _ ↦ Equiv.Perm.smul_def _ _
    rw [hfun, minimalPeriod_markoffHurwitzNonzeroRotation]
    exact minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic
      (mem_markoffHurwitzConic_iff.2
        ⟨x.property.1, Set.mem_singleton_iff.not.1 x.property.2, rfl⟩) (.inr h4)
  rw [sum_congr rfl fun x _ ↦ by rw [hper x],
    ← sum_fiberwise univ (fun x : ↥(markoffHurwitzSet 3 c 0 \ {0}) ↦ (x : Fin 3 → K) i)]
  refine sum_congr rfl fun a _ ↦ ?_
  -- The points of the nonzero surface with `x i = a` are the points of the slice.
  have hcard : #{x : ↥(markoffHurwitzSet 3 c 0 \ {0}) | (x : Fin 3 → K) i = a} =
      (markoffHurwitzConic c 0 i a).ncard := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (· ∈ markoffHurwitzSet 3 c 0 \ {0}) (fun x : Fin 3 → K ↦ x i = a)).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [and_assoc]))
  rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul,
    div_eq_mul_inv, hcard]

end Slices

/-! ### Pairing traces with eigenvalues -/

section Eigenvalues

variable {K : Type*} [Field K]

/-- In a field `L` with `2 ≠ 0` containing `n` distinct `n`-th roots of unity, `n` even, the inverse
orders of the `n`-th roots of unity other than `±1` sum to `Φ(n) - 3 / 2`: all of them sum to
`Φ(n)`, and `1`, `-1` have orders `1`, `2`. -/
private theorem sum_inv_orderOf_rootsOfUnity_ne_one_ne_neg_one {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity L n] (hn : Even n)
    [Fintype (rootsOfUnity n L)] [DecidableEq L] :
    ∑ u ∈ ({u | ¬(((u : Lˣ) : L) = 1 ∨ ((u : Lˣ) : L) = -1)} : Finset (rootsOfUnity n L)),
      (orderOf u : ℚ)⁻¹ = Nat.divisorPhi n - 3 / 2 := by
  have hneg : (-1 : L) ^ n = 1 := hn.neg_one_pow
  have hne : (-1 : L) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  set m := rootsOfUnity.mkOfPowEq (-1 : L) hneg
  have hm : ((m : Lˣ) : L) = -1 := rootsOfUnity.coe_mkOfPowEq hneg
  have hval {u w : rootsOfUnity n L} : u = w ↔ ((u : Lˣ) : L) = ((w : Lˣ) : L) :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (Units.ext h)⟩
  have hpm : ({u | ((u : Lˣ) : L) = 1 ∨ ((u : Lˣ) : L) = -1} : Finset (rootsOfUnity n L)) =
      {1, m} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hval, hm]
    rfl
  have h1m : (1 : rootsOfUnity n L) ≠ m := fun h ↦ hne (by rw [← hm, ← h]; simp)
  have hpm_sum : ∑ u ∈ ({u | ((u : Lˣ) : L) = 1 ∨ ((u : Lˣ) : L) = -1} :
      Finset (rootsOfUnity n L)), (orderOf u : ℚ)⁻¹ = 3 / 2 := by
    rw [hpm, sum_pair h1m, orderOf_one, ← Subgroup.orderOf_coe, ← orderOf_units, hm,
      orderOf_eq_prime (p := 2) (by norm_num) hne]
    norm_num
  have htot := IsCyclic.sum_inv_orderOf (α := rootsOfUnity n L)
  rw [← Nat.card_eq_fintype_card, HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    ← sum_filter_not_add_sum_filter univ
      (fun u : rootsOfUnity n L ↦ ((u : Lˣ) : L) = 1 ∨ ((u : Lˣ) : L) = -1), hpm_sum] at htot
  linarith

/-- If `t² ≠ 4` and the roots of `X² - t X + 1` in an algebraic closure are `n`-th roots of unity,
exactly two `n`-th roots of unity `u` (the two roots) satisfy `u + u⁻¹ = t`, and each has order
`traceOrder t`. -/
private theorem card_filter_add_inv_eq_and_orderOf {L : Type*} [Field L] [Algebra K L]
    [IsAlgClosed L] {n : ℕ} [NeZero n] {t : K} (h4 : t ^ 2 ≠ 4)
    (hroots : ∀ μ : L, μ ^ 2 - algebraMap K L t * μ + 1 = 0 → μ ^ n = 1)
    [Fintype (rootsOfUnity n L)] [DecidableEq L] :
    #({u | ((u : Lˣ) : L) + ((u : Lˣ) : L)⁻¹ = algebraMap K L t} : Finset (rootsOfUnity n L)) =
        2 ∧
      ∀ u : rootsOfUnity n L, ((u : Lˣ) : L) + ((u : Lˣ) : L)⁻¹ = algebraMap K L t →
        orderOf u = traceOrder t := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  swap
  · rw [← Subgroup.orderOf_coe, ← orderOf_units,
      traceOrder_eq_orderOf (sq_sub_mul_add_one_eq_zero_iff.2 ⟨Units.ne_zero _, hu.symm⟩) h4]
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : L) * Polynomial.X ^ 2 + Polynomial.C (-algebraMap K L t) * Polynomial.X +
      Polynomial.C 1) (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  replace hμ : μ ^ 2 - algebraMap K L t * μ + 1 = 0 := by simpa [sub_eq_add_neg] using hμ
  obtain ⟨hμ0, hμt⟩ := sq_sub_mul_add_one_eq_zero_iff.1 hμ
  have hμn := hroots μ hμ
  have hμn' : μ⁻¹ ^ n = 1 := by rw [inv_pow, hμn, inv_one]
  -- The two roots are distinct, as `t² - 4 = (μ - μ⁻¹)²`.
  have hμμ : μ ≠ μ⁻¹ := by
    intro h
    have he := sq_sub_four_eq_sub_inv_sq hμ
    rw [← h, sub_self, zero_pow two_ne_zero, sub_eq_zero] at he
    exact h4 ((algebraMap K L).injective (by rw [map_pow, map_ofNat]; exact he))
  have hval {u w : rootsOfUnity n L} : u = w ↔ ((u : Lˣ) : L) = ((w : Lˣ) : L) :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (Units.ext h)⟩
  have hpair : ({u | ((u : Lˣ) : L) + ((u : Lˣ) : L)⁻¹ = algebraMap K L t} :
      Finset (rootsOfUnity n L)) =
      {rootsOfUnity.mkOfPowEq μ hμn, rootsOfUnity.mkOfPowEq μ⁻¹ hμn'} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hμt,
      add_inv_eq_add_inv_iff hμ0 (Units.ne_zero _), hval, rootsOfUnity.coe_mkOfPowEq]
  rw [hpair, card_pair fun h ↦ hμμ (by simpa [rootsOfUnity.coe_mkOfPowEq] using hval.1 h)]

/-- Let `T` be a set of traces `t` with `t² ≠ 4` whose eigenvalues are `n`-th roots of unity in an
algebraic closure, every `n`-th root of unity `u ≠ ±1` having trace `u + u⁻¹` in `T`. Then the
inverse trace orders over `T` sum to `(Φ(n) - 3 / 2) / 2`: each such `u` has order the trace order
of its trace, and each trace in `T` arises from exactly the two eigenvalues `u`, `u⁻¹`. -/
private theorem sum_inv_traceOrder_eq (h2 : (2 : K) ≠ 0) {n : ℕ} [NeZero (n : K)] (hn : Even n)
    (T : Finset K)
    (hT : ∀ t ∈ T, t ^ 2 ≠ 4 ∧ ∀ μ : AlgebraicClosure K,
      μ ^ 2 - algebraMap K (AlgebraicClosure K) t * μ + 1 = 0 → μ ^ n = 1)
    (hH : ∀ u : AlgebraicClosure K, u ^ n = 1 → u ≠ 1 → u ≠ -1 →
      ∃ t ∈ T, algebraMap K (AlgebraicClosure K) t = u + u⁻¹) :
    ∑ t ∈ T, (traceOrder t : ℚ)⁻¹ = (Nat.divisorPhi n - 3 / 2) / 2 := by
  classical
  set L := AlgebraicClosure K
  have : NeZero n := .of_neZero_natCast K
  let := Fintype.ofFinite (rootsOfUnity n L)
  have h2L : (2 : L) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K L)).2 h2
    rwa [map_ofNat] at h
  -- The roots of unity other than `±1` are partitioned by their traces in `T`.
  let fib : K → Finset (rootsOfUnity n L) :=
    fun t ↦ {u | ((u : Lˣ) : L) + ((u : Lˣ) : L)⁻¹ = algebraMap K L t}
  have hunion : ({u | ¬(((u : Lˣ) : L) = 1 ∨ ((u : Lˣ) : L) = -1)} :
      Finset (rootsOfUnity n L)) = T.biUnion fib := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, fib, not_or]
    refine ⟨fun h ↦ (hH _ (by simpa using congrArg Units.val ((mem_rootsOfUnity n _).1 u.property))
      h.1 h.2).imp fun t ht ↦ ⟨ht.1, ht.2.symm⟩, ?_⟩
    rintro ⟨t, ht, hu⟩
    refine ⟨fun h ↦ (hT t ht).1 ?_, fun h ↦ (hT t ht).1 ?_⟩ <;> rw [h] at hu
    · rw [(algebraMap K L).injective (hu.symm.trans (by rw [map_ofNat]; norm_num :
        (1 : L) + 1⁻¹ = algebraMap K L 2))]
      norm_num
    · rw [(algebraMap K L).injective (hu.symm.trans (by rw [map_neg, map_ofNat]; norm_num :
        (-1 : L) + (-1)⁻¹ = algebraMap K L (-2)))]
      norm_num
  have hdisj : (T : Set K).PairwiseDisjoint fib := fun t _ t' _ htt' ↦
    disjoint_left.2 fun u hu hu' ↦ htt' <|
      (algebraMap K L).injective ((mem_filter.1 hu).2.symm.trans (mem_filter.1 hu').2)
  -- Each trace in `T` has exactly two eigenvalues, both of order its trace order.
  have hfib (t : K) (ht : t ∈ T) :
      ∑ u ∈ fib t, (orderOf u : ℚ)⁻¹ = 2 * (traceOrder t : ℚ)⁻¹ := by
    obtain ⟨hcard, hord⟩ := card_filter_add_inv_eq_and_orderOf (hT t ht).1 (hT t ht).2
    rw [sum_congr rfl fun u hu ↦ by rw [hord u (mem_filter.1 hu).2], sum_const, nsmul_eq_mul,
      hcard]
    norm_num
  have key : ∑ t ∈ T, 2 * (traceOrder t : ℚ)⁻¹ = Nat.divisorPhi n - 3 / 2 := by
    rw [← sum_congr rfl hfib, ← sum_biUnion hdisj, ← hunion,
      sum_inv_orderOf_rootsOfUnity_ne_one_ne_neg_one h2L hn]
  rw [← mul_sum] at key
  linarith

variable [Fintype K] [DecidableEq K]

/-- The traces `t` with `t² ≠ 4` for which `X² - t X + 1` has a root in `K`: their inverse trace
orders sum to `(Φ(q - 1) - 3 / 2) / 2`. -/
private theorem sum_inv_traceOrder_split (hK : ringChar K ≠ 2) :
    ∑ t : K with t ^ 2 ≠ 4 ∧ ∃ μ : K, μ ^ 2 - t * μ + 1 = 0, (traceOrder t : ℚ)⁻¹ =
      (Nat.divisorPhi (Fintype.card K - 1) - 3 / 2) / 2 := by
  set L := AlgebraicClosure K
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hq := Fintype.card_pos (α := K)
  have : NeZero ((Fintype.card K - 1 : ℕ) : K) :=
    ⟨by rw [Nat.cast_sub hq, Nat.cast_card_eq_zero]; simp⟩
  refine sum_inv_traceOrder_eq h2
    (Nat.Odd.sub_odd (Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hK)) odd_one) _
    (fun t ht ↦ ?_) fun u hu hu1 hu2 ↦ ?_
  · -- The eigenvalues lie in `K`, so they are `(q - 1)`-st roots of unity.
    obtain ⟨h4, ν, hν⟩ := (mem_filter.1 ht).2
    refine ⟨h4, fun μ hμ ↦ ?_⟩
    obtain ⟨hν0, rfl⟩ := sq_sub_mul_add_one_eq_zero_iff.1 hν
    obtain ⟨hμ0, hμt⟩ := sq_sub_mul_add_one_eq_zero_iff.1 hμ
    have hpow (w : K) (hw : w ≠ 0) : algebraMap K L w ^ (Fintype.card K - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one w hw, map_one]
    rw [map_add, map_inv₀] at hμt
    rcases (add_inv_eq_add_inv_iff ((map_ne_zero _).2 hν0) hμ0).1 hμt.symm with rfl | rfl
    · exact hpow ν hν0
    · rw [← map_inv₀]
      exact hpow ν⁻¹ (inv_ne_zero hν0)
  · -- A `(q - 1)`-st root of unity lies in `K`, and its trace is a split trace.
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)] at hu
      exact zero_ne_one hu
    obtain ⟨w, rfl⟩ := (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap u).1 (by
      rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card K from hq), pow_succ, hu, one_mul])
    have hw0 : w ≠ 0 := by rintro rfl; simp at hu0
    have hw : w ^ 2 - (w + w⁻¹) * w + 1 = 0 := sq_sub_mul_add_one_eq_zero_iff.2 ⟨hw0, rfl⟩
    refine ⟨w + w⁻¹, mem_filter.2 ⟨mem_univ _, ?_, w, hw⟩, by rw [map_add, map_inv₀]⟩
    rw [Ne, ← sub_eq_zero, sq_sub_four_eq_sub_inv_sq hw, sq_eq_zero_iff, sub_eq_zero]
    intro h
    rcases mul_self_eq_one_iff.1 (by rw [← mul_inv_cancel₀ hw0, ← h] : w * w = 1) with
      rfl | rfl
    · exact hu1 (map_one _)
    · exact hu2 (by simp)

/-- The traces `t` with `t² ≠ 4` for which `X² - t X + 1` has no root in `K`: their inverse trace
orders sum to `(Φ(q + 1) - 3 / 2) / 2`. -/
private theorem sum_inv_traceOrder_nonsplit (hK : ringChar K ≠ 2) :
    ∑ t : K with t ^ 2 ≠ 4 ∧ ¬∃ μ : K, μ ^ 2 - t * μ + 1 = 0, (traceOrder t : ℚ)⁻¹ =
      (Nat.divisorPhi (Fintype.card K + 1) - 3 / 2) / 2 := by
  set L := AlgebraicClosure K
  set F := FiniteField.frobeniusAlgHom K L
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have : NeZero ((Fintype.card K + 1 : ℕ) : K) :=
    ⟨by rw [Nat.cast_succ, Nat.cast_card_eq_zero]; simp⟩
  refine sum_inv_traceOrder_eq h2 (Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hK)).add_one _
    (fun t ht ↦ ?_) fun u hu hu1 hu2 ↦ ?_
  · -- Frobenius inverts the eigenvalues, so they are `(q + 1)`-st roots of unity.
    obtain ⟨h4, hno⟩ := (mem_filter.1 ht).2
    refine ⟨h4, fun μ hμ ↦ ?_⟩
    have hns : μ ∉ Set.range (algebraMap K L) := by
      rintro ⟨ν, rfl⟩
      exact hno ⟨ν, (algebraMap K L).injective (by simpa using hμ)⟩
    have hF := (FiniteField.frobeniusAlgHom_eq_inv_and_sq_ne_four_of_notMem_range_algebraMap
      hμ hns).1
    rw [FiniteField.frobeniusAlgHom_apply] at hF
    rw [pow_succ, hF, inv_mul_cancel₀ (sq_sub_mul_add_one_eq_zero_iff.1 hμ).1]
  · -- The trace of a `(q + 1)`-st root of unity is fixed by Frobenius, so it lies in `K`.
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hFu : F u = u⁻¹ := by
      rw [FiniteField.frobeniusAlgHom_apply]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hu])
    obtain ⟨t, ht⟩ :=
      (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := K) (u + u⁻¹)).1 (by
        rw [← FiniteField.frobeniusAlgHom_apply, map_add, map_inv₀, hFu, inv_inv, add_comm])
    have hu : u ^ 2 - algebraMap K L t * u + 1 = 0 :=
      sq_sub_mul_add_one_eq_zero_iff.2 ⟨hu0, ht⟩
    -- `u = u⁻¹` would force `u = ±1`.
    have huu : u ≠ u⁻¹ := by
      intro h
      rcases mul_self_eq_one_iff.1 (by rw [← mul_inv_cancel₀ hu0, ← h] : u * u = 1) with h | h
      exacts [hu1 h, hu2 h]
    refine ⟨t, mem_filter.2 ⟨mem_univ _, fun h4 ↦ huu ?_, ?_⟩, ht⟩
    · have he := sq_sub_four_eq_sub_inv_sq hu
      rw [← map_pow, h4, map_ofNat, sub_self, eq_comm, sq_eq_zero_iff, sub_eq_zero] at he
      exact he
    · -- A root in `K` would put `u` in `K`, where Frobenius fixes it.
      rintro ⟨ν, hν⟩
      obtain ⟨hν0, rfl⟩ := sq_sub_mul_add_one_eq_zero_iff.1 hν
      rw [map_add, map_inv₀] at ht
      have hmem : u ∈ Set.range (algebraMap K L) := by
        rcases (add_inv_eq_add_inv_iff ((map_ne_zero _).2 hν0) hu0).1 ht.symm with rfl | rfl
        exacts [⟨ν, rfl⟩, ⟨ν⁻¹, map_inv₀ _ _⟩]
      rw [← FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
        ← FiniteField.frobeniusAlgHom_apply, hFu] at hmem
      exact huu hmem.symm

end Eigenvalues

/-! ### The closed formula -/

section Count

variable {K : Type*} [Field K]

section Fintype

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- The slice `x i = 0` of the level-zero surface over `𝔽_q`, `q` odd, has `2 (q - 1)` points when
`q ≡ 1 (mod 4)` and none when `q ≡ 3 (mod 4)`. -/
private theorem natCast_ncard_markoffHurwitzConic_zero (hK : ringChar K ≠ 2) (c : K) (i : Fin 3) :
    ((markoffHurwitzConic c 0 i 0).ncard : ℚ) =
      if Fintype.card K % 4 = 3 then 0 else 2 * ((Fintype.card K : ℚ) - 1) := by
  rw [ncard_markoffHurwitzConic_of_zero_or_sq_eq_four hK (.inl rfl), Nat.card_eq_fintype_card]
  split_ifs <;> simp_all [Nat.cast_sub Fintype.card_pos]

omit [DecidableEq K] in
/-- The trace `0` is split, `X² + 1` having a root, exactly when `q ≢ 3 (mod 4)`. -/
private theorem exists_root_zero_iff :
    (∃ μ : K, μ ^ 2 - 0 * μ + 1 = 0) ↔ Fintype.card K % 4 ≠ 3 := by
  rw [← FiniteField.isSquare_neg_one_iff, isSquare_iff_exists_sq]
  refine exists_congr fun μ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination -h

/-- The split slices: `q - 1` points over each split trace `t ≠ 0`, and `2 (q - 1)` points of
period `4` over `t = 0` when it is split. -/
private theorem sum_ncard_div_traceOrder_split (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0)
    (i : Fin 3) :
    ∑ t : K with t ^ 2 ≠ 4 ∧ ∃ μ : K, μ ^ 2 - t * μ + 1 = 0,
      ((markoffHurwitzConic c 0 i (c⁻¹ * t)).ncard : ℚ) / traceOrder t =
      ((Fintype.card K : ℚ) - 1) * ((Nat.divisorPhi (Fintype.card K - 1) - 3 / 2) / 2) +
        if Fintype.card K % 4 = 3 then 0 else ((Fintype.card K : ℚ) - 1) / 4 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_ringChar_ne_two hK
  rw [← sum_inv_traceOrder_split hK, mul_sum]
  trans ∑ t : K with t ^ 2 ≠ 4 ∧ ∃ μ : K, μ ^ 2 - t * μ + 1 = 0,
    (((Fintype.card K : ℚ) - 1) * (traceOrder t : ℚ)⁻¹ +
      if t = 0 then ((Fintype.card K : ℚ) - 1) / 4 else 0)
  · refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht4, μ, hμ⟩ := (mem_filter.1 ht).2
    by_cases ht0 : t = 0
    · subst ht0
      rw [mul_zero, natCast_ncard_markoffHurwitzConic_zero hK,
        traceOrder_zero (Ring.two_ne_zero hK),
        ite_eq_left rfl, ite_eq_right (exists_root_zero_iff.1 ⟨μ, hμ⟩)]
      push_cast
      ring
    · rw [ncard_markoffHurwitzConic_of_root (μ := μ) (by rwa [mul_inv_cancel_left₀ hc])
        (by rwa [mul_inv_cancel_left₀ hc]) (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hc) ht0)) i,
        ite_eq_right ht0, Nat.card_eq_fintype_card, Nat.cast_sub Fintype.card_pos]
      push_cast
      ring
  · rw [sum_add_distrib, sum_ite_eq']
    have h0 : (0 : K) ∈ ({t | t ^ 2 ≠ 4 ∧ ∃ μ : K, μ ^ 2 - t * μ + 1 = 0} : Finset K) ↔
        Fintype.card K % 4 ≠ 3 := by
      rw [mem_filter, ← exists_root_zero_iff]
      simp [h4.symm]
    by_cases h : Fintype.card K % 4 = 3
    · rw [ite_eq_right (fun h' ↦ h0.1 h' h), ite_eq_left h]
    · rw [ite_eq_left (h0.2 h), ite_eq_right h]

/-- The nonsplit slices: `q + 1` points over each nonsplit trace `t ≠ 0`, and no points over
`t = 0` when it is nonsplit. -/
private theorem sum_ncard_div_traceOrder_nonsplit (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0)
    (i : Fin 3) :
    ∑ t : K with t ^ 2 ≠ 4 ∧ ¬∃ μ : K, μ ^ 2 - t * μ + 1 = 0,
      ((markoffHurwitzConic c 0 i (c⁻¹ * t)).ncard : ℚ) / traceOrder t =
      ((Fintype.card K : ℚ) + 1) * ((Nat.divisorPhi (Fintype.card K + 1) - 3 / 2) / 2) -
        if Fintype.card K % 4 = 3 then ((Fintype.card K : ℚ) + 1) / 4 else 0 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_ringChar_ne_two hK
  rw [← sum_inv_traceOrder_nonsplit hK, mul_sum]
  trans ∑ t : K with t ^ 2 ≠ 4 ∧ ¬∃ μ : K, μ ^ 2 - t * μ + 1 = 0,
    (((Fintype.card K : ℚ) + 1) * (traceOrder t : ℚ)⁻¹ -
      if t = 0 then ((Fintype.card K : ℚ) + 1) / 4 else 0)
  · refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht4, hno⟩ := (mem_filter.1 ht).2
    by_cases ht0 : t = 0
    · subst ht0
      rw [mul_zero, natCast_ncard_markoffHurwitzConic_zero hK,
        traceOrder_zero (Ring.two_ne_zero hK),
        ite_eq_left rfl, ite_eq_left (not_not.1 (mt exists_root_zero_iff.2 hno))]
      push_cast
      ring
    · rw [ncard_markoffHurwitzConic_of_not_exists_root (by rwa [mul_inv_cancel_left₀ hc])
        (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hc) ht0)) i, ite_eq_right ht0,
        Nat.card_eq_fintype_card]
      push_cast
      ring
  · rw [sum_sub_distrib, sum_ite_eq']
    have h0 : (0 : K) ∈ ({t | t ^ 2 ≠ 4 ∧ ¬∃ μ : K, μ ^ 2 - t * μ + 1 = 0} : Finset K) ↔
        Fintype.card K % 4 = 3 := by
      rw [mem_filter, exists_root_zero_iff]
      simp [h4.symm]
    by_cases h : Fintype.card K % 4 = 3
    · rw [ite_eq_left (h0.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt h0.1 h), ite_eq_right h]

/-- The parabolic slices `t = ±2`: when `q ≡ 1 (mod 4)` each has `2 q` points, of periods `p` and
`2 p`, giving `3 q / p` orbits; when `q ≡ 3 (mod 4)` both are empty. -/
private theorem sum_ncard_div_traceOrder_parabolic (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0)
    (i : Fin 3) :
    ∑ t : K with t ^ 2 = 4, ((markoffHurwitzConic c 0 i (c⁻¹ * t)).ncard : ℚ) / traceOrder t =
      if Fintype.card K % 4 = 3 then 0 else 3 * (Fintype.card K : ℚ) / ringChar K := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_ringChar_ne_two hK
  have hp := CharP.prime_ringChar K
  have hpar : ({t | t ^ 2 = 4} : Finset K) = {2, -2} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [show (4 : K) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  have hparab (t : K) (ht : t ^ 2 = 4) : ((markoffHurwitzConic c 0 i (c⁻¹ * t)).ncard : ℚ) =
      if Fintype.card K % 4 = 3 then 0 else 2 * (Fintype.card K : ℚ) := by
    have ht0 : c⁻¹ * t ≠ 0 :=
      mul_ne_zero (inv_ne_zero hc) fun h ↦ h4 (by rw [← ht, h]; ring)
    rw [ncard_markoffHurwitzConic_of_zero_or_sq_eq_four hK
      (.inr (by rwa [mul_inv_cancel_left₀ hc])), ite_eq_right ht0, Nat.card_eq_fintype_card]
    split_ifs <;> simp
  rw [hpar, sum_pair fun h ↦ h4 (by linear_combination h), hparab 2 (by norm_num),
    hparab (-2) (by norm_num), traceOrder_two, traceOrder_neg_two,
    Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hK))]
  have hp0 : (ringChar K : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  split_ifs
  · simp
  · push_cast
    field_simp
    ring

end Fintype

/-- **The number of rotation orbits on a Markoff surface.** Over a finite field `K` with `q`
elements and odd characteristic `p`, with `c ≠ 0`, the rotation about coordinate `i` has

`(q - 1) / 2 · Φ(q - 1) + (q + 1) / 2 · Φ(q + 1) - 3 q / 2 + ε`

orbits on the nonzero points of the level-zero surface `x₀² + x₁² + x₂² = c x₀ x₁ x₂`, where
`Φ = Nat.divisorPhi`, `ε = -(q + 1) / 4` when `q ≡ 3 (mod 4)` and `ε = (q - 1) / 4 + 3 q / p`
otherwise. -/
theorem natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation [Finite K]
    (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (i : Fin 3) :
    (Nat.card (orbitRel.Quotient (Subgroup.zpowers (markoffHurwitzNonzeroRotation c 0 i))
        ↥(markoffHurwitzSet 3 c 0 \ {0})) : ℚ) =
      ((Nat.card K : ℚ) - 1) / 2 * Nat.divisorPhi (Nat.card K - 1) +
        ((Nat.card K : ℚ) + 1) / 2 * Nat.divisorPhi (Nat.card K + 1) - 3 * Nat.card K / 2 +
        if Nat.card K % 4 = 3 then -((Nat.card K : ℚ) + 1) / 4
        else ((Nat.card K : ℚ) - 1) / 4 + 3 * Nat.card K / ringChar K := by
  let := Fintype.ofFinite K
  let := Classical.decEq K
  -- Sum the slice contributions over the traces `t = c a`.
  rw [Nat.card_eq_fintype_card (α := K),
    natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_eq_sum
      (four_ne_zero_of_ringChar_ne_two hK),
    Fintype.sum_bijective (c * ·) (mulLeft_bijective₀ c hc) _
      (fun t ↦ ((markoffHurwitzConic c 0 i (c⁻¹ * t)).ncard : ℚ) / traceOrder t)
      fun a ↦ by simp only [inv_mul_cancel_left₀ hc]]
  -- Split the traces into the parabolic ones, the split ones and the nonsplit ones.
  rw [← sum_filter_add_sum_filter_not univ (fun t : K ↦ t ^ 2 = 4),
    ← sum_filter_add_sum_filter_not (univ.filter fun t : K ↦ ¬t ^ 2 = 4)
      (fun t ↦ ∃ μ : K, μ ^ 2 - t * μ + 1 = 0), filter_filter, filter_filter,
    sum_ncard_div_traceOrder_parabolic hK hc, sum_ncard_div_traceOrder_split hK hc,
    sum_ncard_div_traceOrder_nonsplit hK hc]
  split_ifs <;> ring

/-- **Chen's count of rotation orbits.** For an odd prime `p`, the rotation `(x, y, z) ↦
(x, z, x z - y)` about a coordinate has `c_p` orbits on the nonzero points of the
trace-coordinate surface `x² + y² + z² = x y z` over `𝔽_p`, where

`c_p = (p - 1) / 2 · Φ(p - 1) + (p + 1) / 2 · Φ(p + 1) + (-5 p + 11) / 4`

if `p ≡ 1 (mod 4)`, the last term being `(-7 p - 1) / 4` if `p ≡ 3 (mod 4)`, and
`Φ = Nat.divisorPhi`. -/
theorem natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation_zmod {p : ℕ}
    [Fact p.Prime] (hp : p ≠ 2) (i : Fin 3) :
    (Nat.card (orbitRel.Quotient (Subgroup.zpowers (markoffHurwitzNonzeroRotation (1 : ZMod p) 0 i))
        ↥(markoffHurwitzSet 3 (1 : ZMod p) 0 \ {0})) : ℚ) =
      ((p : ℚ) - 1) / 2 * Nat.divisorPhi (p - 1) + ((p : ℚ) + 1) / 2 * Nat.divisorPhi (p + 1) +
        if p % 4 = 3 then (-7 * (p : ℚ) - 1) / 4 else (-5 * (p : ℚ) + 11) / 4 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [natCast_natCard_orbitRelQuotient_markoffHurwitzNonzeroRotation
    (by rwa [ZMod.ringChar_zmod_n]) one_ne_zero i, Nat.card_zmod, ZMod.ringChar_zmod_n]
  split_ifs
  · ring
  · field_simp
    ring

end Count

end TauCeti
