/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Narrow cones and the counting argument of Vojta's method

Let `E` be a real inner product space of finite dimension `n` and `c > 0`. A *narrow cone* is a
set any two vectors `x`, `y` of which satisfy `(1 - 1 / c) ‖x‖ ‖y‖ ≤ ⟪x, y⟫`. The space `E` is a
union of at most `(1 + √(8 c)) ^ n` narrow cones: put `η = (2 c)^(-1/2)` and take an `η`-net of
the unit sphere with at most `(1 + 2 / η) ^ n = (1 + √(8 c)) ^ n` points; two unit vectors within
`η` of the same point of the net are at distance at most `2 η`, so their inner product is at least
`1 - 2 η ^ 2 = 1 - 1 / c`.

This covering is the first step of the counting argument in the quantitative Vojta method of
Bombieri and Rémond. There `E` is `Γ ⊗ ℝ` for a subgroup `Γ` of finite rank of the points of an
abelian variety, with the Néron–Tate inner product, and the points to be counted are the points
of large height of a subvariety lying in `Γ`. Two inequalities constrain them inside one narrow
cone:

* a *gap principle* (Mumford's inequality): for each point `P`, fewer than `N` other points `Q`
  of the cone satisfy `|P| ≤ |Q| ≤ (1 + 1 / c) |P|`;
* *Vojta's inequality*: there is no chain of `r + 1` points of the cone whose norms grow at each
  step by a factor at least `c`.

Choose `M` with `c ≤ (1 + 1 / c) ^ M`. Ordering the points of a cone by norm, the gap principle
makes the norm grow by a factor `1 + 1 / c` within every `N` steps, hence by a factor `c` within
every `M N` steps; so a cone with more than `r M N` points contains a chain forbidden by Vojta's
inequality. Summing over the cones bounds the number of points by
`(1 + √(8 c)) ^ n · r M N`.

The points are counted as indices of a family of vectors, not as vectors: distinct points of `Γ`
differing by a torsion point have the same image in `E`. This is why the growth chains here are
extracted from bounds on gap sets of indices, rather than from the greedy cover of a set of
distinct reals in `Finset.card_le_mul_of_not_exists_chain`.

## Main results

* `TauCeti.exists_fin_chain_mul_le_of_card_filter_lt`: in a finite set with a nonnegative weight
  `a` whose gap sets `{j ≠ i | a i ≤ a j ≤ q a i}` have fewer than `N` elements, a point `x` with
  at least `k M N + 1` points of weight at least `a x` starts a chain of length `k + 1` along
  which the weight grows by a factor at least `c ≤ q ^ M`.
* `TauCeti.exists_finset_card_le_forall_mul_norm_le_inner`: the covering of `E` by at most
  `(1 + √(8 c)) ^ n` narrow cones, given as a colouring of `E` by the points of a finite set.
* `TauCeti.card_le_of_card_filter_lt_of_not_exists_chain`: the counting bound
  `(1 + √(8 c)) ^ n · r M N` for a finite family of vectors satisfying the gap principle and
  admitting no Vojta chain.

## References

* E. Bombieri, *The Mordell conjecture revisited*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 17
  (1990), 615–640.
* G. Rémond, *Décompte dans une conjecture de Lang*, Invent. Math. 142 (2000), 513–545.
* Z. Gao, T. Ge, L. Kühne, *The uniform Mordell–Lang conjecture*, Appendix A.5, Step 1.
* V. Dimitrov, Z. Gao, P. Habegger, *Uniformity in Mordell–Lang for curves*, Ann. of Math. 194
  (2021), proof of Proposition 8.1.
-/

public section

open Finset Metric Module
open scoped InnerProductSpace NNReal

namespace TauCeti

section Chain

variable {I : Type*} [DecidableEq I] {s : Finset I} {a : I → ℝ} {q : ℝ} {N : ℕ}

/-- One step of the gap argument: if fewer than `N` points `j ≠ i` of `s` have
`a i ≤ a j ≤ q a i`, and at least `N + 1` points of `s` have weight at least `a x`, then some
`y ∈ s` has `q a x < a y` and loses at most `N` of those points. -/
private theorem exists_mul_lt_of_card_filter_lt
    (hgap : ∀ i ∈ s, #{j ∈ s | j ≠ i ∧ a i ≤ a j ∧ a j ≤ q * a i} < N) {x : I} (hx : x ∈ s)
    (hN : N + 1 ≤ #{j ∈ s | a x ≤ a j}) :
    ∃ y ∈ s, q * a x < a y ∧ #{j ∈ s | a x ≤ a j} ≤ #{j ∈ s | a y ≤ a j} + N := by
  set U := {j ∈ s | a x ≤ a j}
  -- The points of `U` of weight at most `q a x` are `x` and points of its gap set.
  have hB : #{j ∈ U | a j ≤ q * a x} ≤ N := by
    refine (card_le_card fun j hj ↦ ?_).trans
      ((card_insert_le x {j ∈ s | j ≠ x ∧ a x ≤ a j ∧ a j ≤ q * a x}).trans (hgap x hx))
    simp only [U, mem_filter] at hj
    by_cases hjx : j = x
    · simp [hjx]
    · simp [hjx, hj]
  have hsplit := card_filter_add_card_filter_not (s := U) (fun j ↦ a j ≤ q * a x)
  -- The remaining points of `U` have weight more than `q a x`; take one of least weight.
  obtain ⟨y, hy, hymin⟩ := exists_min_image {j ∈ U | ¬a j ≤ q * a x} a
    (card_pos.1 (by omega))
  simp only [U, mem_filter, not_le] at hy
  refine ⟨y, hy.1.1, hy.2, ?_⟩
  have hsub : {j ∈ U | ¬a j ≤ q * a x} ⊆ {j ∈ s | a y ≤ a j} := fun j hj ↦
    mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hj).1).1, hymin j hj⟩
  have := card_le_card hsub
  omega

/-- Iterating `exists_mul_lt_of_card_filter_lt`: `t` steps multiply the weight by `q ^ t` and
lose at most `t N` points. -/
private theorem exists_pow_mul_le_of_card_filter_lt (hq : 0 ≤ q)
    (hgap : ∀ i ∈ s, #{j ∈ s | j ≠ i ∧ a i ≤ a j ∧ a j ≤ q * a i} < N) :
    ∀ (t : ℕ) (x : I), x ∈ s → t * N + 1 ≤ #{j ∈ s | a x ≤ a j} →
      ∃ y ∈ s, q ^ t * a x ≤ a y ∧ #{j ∈ s | a x ≤ a j} ≤ #{j ∈ s | a y ≤ a j} + t * N
  | 0, x, hx, _ => ⟨x, hx, by simp⟩
  | t + 1, x, hx, h => by
    have ht : (t + 1) * N = t * N + N := by ring
    obtain ⟨y, hy, hxy, hU⟩ := exists_mul_lt_of_card_filter_lt hgap hx (by omega)
    obtain ⟨z, hz, hyz, hU'⟩ :=
      exists_pow_mul_le_of_card_filter_lt hq hgap t y hy (by omega)
    refine ⟨z, hz, ?_, by omega⟩
    calc q ^ (t + 1) * a x = q ^ t * (q * a x) := by ring
      _ ≤ q ^ t * a y := mul_le_mul_of_nonneg_left hxy.le (pow_nonneg hq t)
      _ ≤ a z := hyz

/-- **Growth chains from a gap principle.** Let `a` be a nonnegative weight on a finite set `s`,
and `q ≥ 0`, `c` with `c ≤ q ^ M`. Suppose that for every `i ∈ s` fewer than `N` points `j ≠ i`
of `s` satisfy `a i ≤ a j ≤ q a i`. If at least `k M N + 1` points of `s` have weight at least
`a x`, for some `x ∈ s`, then there are points `x = v 0, v 1, …, v k` of `s` with
`c a (v l) ≤ a (v (l + 1))` for every `l < k`. -/
theorem exists_fin_chain_mul_le_of_card_filter_lt {c : ℝ} {M : ℕ} (hq : 0 ≤ q)
    (hcM : c ≤ q ^ M) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hgap : ∀ i ∈ s, #{j ∈ s | j ≠ i ∧ a i ≤ a j ∧ a j ≤ q * a i} < N) :
    ∀ (k : ℕ) {x : I}, x ∈ s → k * M * N + 1 ≤ #{j ∈ s | a x ≤ a j} →
      ∃ v : Fin (k + 1) → I, v 0 = x ∧ (∀ l, v l ∈ s) ∧
        ∀ l : Fin k, c * a (v l.castSucc) ≤ a (v l.succ)
  | 0, x, hx, _ => ⟨fun _ ↦ x, rfl, fun _ ↦ hx, fun l ↦ l.elim0⟩
  | k + 1, x, hx, h => by
    have hk : (k + 1) * M * N = k * M * N + M * N := by ring
    obtain ⟨y, hy, hxy, hU⟩ := exists_pow_mul_le_of_card_filter_lt hq hgap M x hx (by omega)
    obtain ⟨v, hv0, hvs, hv⟩ :=
      exists_fin_chain_mul_le_of_card_filter_lt hq hcM ha hgap k hy (by omega)
    refine ⟨Fin.cons x v, rfl, Fin.cases hx hvs, Fin.cases ?_ fun l ↦ ?_⟩
    · simpa [hv0] using (mul_le_mul_of_nonneg_right hcM (ha x hx)).trans hxy
    · simpa [← Fin.succ_castSucc] using hv l

end Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Covering by narrow cones.** For `c > 0`, a real inner product space `E` of finite dimension
`n` is covered by at most `(1 + √(8 c)) ^ n` narrow cones: there are a finite set `W` with at
most that many points and a map `κ`, sending every nonzero vector into `W`, such that any two
vectors `x`, `y` with `κ x = κ y` satisfy `(1 - 1 / c) ‖x‖ ‖y‖ ≤ ⟪x, y⟫`. -/
theorem exists_finset_card_le_forall_mul_norm_le_inner [FiniteDimensional ℝ E] {c : ℝ}
    (hc : 0 < c) :
    ∃ W : Finset E, (#W : ℝ) ≤ (1 + √(8 * c)) ^ finrank ℝ E ∧ ∃ κ : E → E,
      (∀ x ≠ 0, κ x ∈ W) ∧ ∀ x y, κ x = κ y → (1 - c⁻¹) * (‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := by
  classical
  have hsqrt : 0 < √(2 * c) := Real.sqrt_pos.2 (by positivity)
  let η : ℝ≥0 := ⟨(√(2 * c))⁻¹, by positivity⟩
  have hη : (η : ℝ) = (√(2 * c))⁻¹ := rfl
  have hη0 : η ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hη]
    exact (inv_pos.2 hsqrt).ne'
  obtain ⟨W, -, hW, hcard⟩ := exists_finset_isCover_sphere (E := E) hη0
  -- Every nonzero vector points in a direction within `η` of a point of `W`.
  have hex (x : E) (hx : x ≠ 0) : ∃ w ∈ W, dist (‖x‖⁻¹ • x) w ≤ η := by
    have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      simp [norm_smul, norm_ne_zero_iff.2 hx]
    simpa using hW.subset_iUnion_closedBall hmem
  refine ⟨W, ?_, fun x ↦ if hx : x = 0 then 0 else (hex x hx).choose,
    fun x hx ↦ by simpa [hx] using (hex x hx).choose_spec.1, fun x y hxy ↦ ?_⟩
  · have h8 : 2 / (η : ℝ) = √(8 * c) := by
      rw [hη, div_inv_eq_mul, show (8 : ℝ) * c = 2 ^ 2 * (2 * c) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]
    rwa [h8] at hcard
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  simp only [hx, hy, ↓reduceDIte] at hxy
  -- The directions `u` and `v` of `x` and `y` lie within `η` of a common point `w` of `W`, so
  -- `‖u - v‖ ≤ 2 η` and `⟪u, v⟫ = 1 - ‖u - v‖ ^ 2 / 2 ≥ 1 - 2 η ^ 2 = 1 - 1 / c`.
  set w := (hex y hy).choose
  set u := ‖x‖⁻¹ • x
  set v := ‖y‖⁻¹ • y
  have hxw : dist u w ≤ η := hxy ▸ (hex x hx).choose_spec.2
  have hyw : dist v w ≤ η := (hex y hy).choose_spec.2
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have huv : ‖u - v‖ ≤ 2 * η := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right u v w]
  have h := norm_sub_sq_real u v
  rw [show ‖u‖ = 1 by simp [u, norm_smul, hnx.ne'], show ‖v‖ = 1 by simp [v, norm_smul, hny.ne'],
    real_inner_smul_left, real_inner_smul_right] at h
  have hη2 : 2 * (η : ℝ) ^ 2 = c⁻¹ := by
    rw [hη, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hle : 1 - c⁻¹ ≤ ‖x‖⁻¹ * (‖y‖⁻¹ * ⟪x, y⟫_ℝ) := by
    nlinarith [mul_le_mul huv huv (norm_nonneg _) ((norm_nonneg _).trans huv)]
  calc (1 - c⁻¹) * (‖x‖ * ‖y‖) ≤ ‖x‖⁻¹ * (‖y‖⁻¹ * ⟪x, y⟫_ℝ) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ⟪x, y⟫_ℝ := by field_simp

/-- **The counting argument of Vojta's method.** Let `f` be a family of vectors of a real inner
product space of finite dimension `n`, indexed by a finite set `s`, and let `c ≥ 0` and `M` with
`c ≤ (1 + 1 / c) ^ M`. Suppose

* (gap principle) for every `i ∈ s` fewer than `N` indices `j ≠ i` of `s` satisfy
  `(1 - 1 / c) ‖f i‖ ‖f j‖ ≤ ⟪f i, f j⟫` and `‖f i‖ ≤ ‖f j‖ ≤ (1 + 1 / c) ‖f i‖`;
* (Vojta's inequality) there are no indices `v 0, …, v r` in `s` whose vectors pairwise satisfy
  `(1 - 1 / c) ‖f (v k)‖ ‖f (v l)‖ ≤ ⟪f (v k), f (v l)⟫` and with
  `c ‖f (v k)‖ ≤ ‖f (v (k + 1))‖` for every `k < r`.

Then `s` has at most `(1 + √(8 c)) ^ n · r M N` elements. -/
theorem card_le_of_card_filter_lt_of_not_exists_chain [FiniteDimensional ℝ E] {I : Type*}
    [DecidableEq I] (f : I → E) (s : Finset I) {c : ℝ} (hc : 0 ≤ c) {r M N : ℕ}
    (hM : c ≤ (1 + c⁻¹) ^ M)
    (hgap : ∀ i ∈ s, #{j ∈ s | j ≠ i ∧ (1 - c⁻¹) * (‖f i‖ * ‖f j‖) ≤ ⟪f i, f j⟫_ℝ ∧
      ‖f i‖ ≤ ‖f j‖ ∧ ‖f j‖ ≤ (1 + c⁻¹) * ‖f i‖} < N)
    (hchain : ¬∃ v : Fin (r + 1) → I, (∀ k, v k ∈ s) ∧
      (∀ k l, (1 - c⁻¹) * (‖f (v k)‖ * ‖f (v l)‖) ≤ ⟪f (v k), f (v l)⟫_ℝ) ∧
      ∀ k : Fin r, c * ‖f (v k.castSucc)‖ ≤ ‖f (v k.succ)‖) :
    (#s : ℝ) ≤ (1 + √(8 * c)) ^ finrank ℝ E * (r * M * N) := by
  classical
  -- A constant sequence at `i` is a forbidden chain when `f i = 0`, and for every `i` when
  -- `c = 0`.
  have hconst (i : I) (hi : i ∈ s) (h : f i = 0 ∨ c = 0) : False := by
    refine hchain ⟨fun _ ↦ i, fun _ ↦ hi, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      rcases h with h | h <;> simp [h, ← sq]
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun i hi ↦ hconst i hi (.inr rfl)
    simp only [card_empty, CharP.cast_eq_zero]
    positivity
  obtain ⟨W, hW, κ, hκW, hκ⟩ := exists_finset_card_le_forall_mul_norm_le_inner (E := E) hc
  -- Each narrow cone contains at most `r M N` points of `s`, by the growth-chain lemma.
  have hfib (w : E) (_ : w ∈ W) : #{i ∈ s | κ (f i) = w} ≤ r * M * N := by
    set t := {i ∈ s | κ (f i) = w}
    by_contra! ht
    obtain ⟨x, hx, hmin⟩ := exists_min_image t (‖f ·‖) (card_pos.1 (by omega))
    have hU : #{j ∈ t | ‖f x‖ ≤ ‖f j‖} = #t := congrArg card (filter_true_of_mem hmin)
    have hgapt (i : I) (hi : i ∈ t) :
        #{j ∈ t | j ≠ i ∧ ‖f i‖ ≤ ‖f j‖ ∧ ‖f j‖ ≤ (1 + c⁻¹) * ‖f i‖} < N := by
      refine (card_le_card fun j hj ↦ ?_).trans_lt (hgap i (mem_filter.1 hi).1)
      simp only [t, mem_filter] at hi hj ⊢
      exact ⟨hj.1.1, hj.2.1, hκ _ _ (hi.2.trans hj.1.2.symm), hj.2.2⟩
    obtain ⟨v, -, hvt, hv⟩ := exists_fin_chain_mul_le_of_card_filter_lt (a := (‖f ·‖))
      (by positivity) hM (fun _ _ ↦ norm_nonneg _) hgapt r hx (by omega)
    exact hchain ⟨v, fun k ↦ (mem_filter.1 (hvt k)).1, fun k l ↦ hκ _ _
      ((mem_filter.1 (hvt k)).2.trans (mem_filter.1 (hvt l)).2.symm), hv⟩
  have hcard := card_le_mul_card_image_of_maps_to
    (fun i hi ↦ hκW _ fun h ↦ hconst i hi (.inl h)) _ hfib
  calc (#s : ℝ) ≤ (r * M * N : ℕ) * #W := by exact_mod_cast hcard
    _ ≤ (1 + √(8 * c)) ^ finrank ℝ E * (r * M * N) := by
      rw [mul_comm]
      push_cast
      gcongr

end TauCeti
