/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The sign of a torus tiling

For `n₁, n₂ ≥ 1` the Leibniz expansion of the twisted Kasteleyn determinant `det K_{ab}`
(`det_twistedKasteleyn_eq_sum`) is a sum over the torus tilings `M` of their weights times the
sign `torusTilingSign n₁ n₂ a b M`: the sign of the permutation
`u ↦ torusColumn u (torusChoice M u)` of the fundamental domain times the twist signs of the
edges of `M` crossing the two seams. This file computes that sign from the height change
`(h₁, h₂)` of `M`:
`torusTilingSign n₁ n₂ a b M = (−1)^{h₁ h₂ + (n₂ + 1 + b) h₁ + (n₁ + 1 + a) h₂}`
(`IsTorusTiling.torusTilingSign_eq`). Since the sign depends on `M` only through `(h₁, h₂)` and
the parities of `n₁`, `n₂`, `a`, `b`, suitable signed combinations of the four determinants
`det K_{ab}` count every torus tiling with the same sign.

The twist signs are the easy part: the edges of `M` at the white faces of the fundamental domain
cross the horizontal seam `h₁` times and the vertical seam `h₂` times
(`IsTorusTiling.prod_torusTwist_torusChoice`).

The permutation is `u ↦ u + δ(u)` with `δ(u) ∈ {0, −e₂, e₁}` the offset of the black face across
the edge of `M` at `W(u)`. Its lift to `ℤ²` moves a point of a lozenge of type 1 or 2 one step
along the diagonal `x − y` and one step up or down in `x + y`, so its orbits there are monotone
staircases. Two staircases cannot cross: on a common diagonal their values of `x + y` have the
same parity and change by `±1` per step, so they could only meet. Hence:

* all staircases are parallel, for otherwise two of them would drift apart in `x + y` at a
  positive rate and so cross in the other direction of time;
* the displacement `D` of a staircase over one period of its cycle on the torus is primitive in
  `L = n₁ℤ × n₂ℤ`, for if `D = q v` with `v ∈ L` and `q ≥ 2`, translating by `v` would carry the
  staircase strictly above itself after `q` translations;
* so all the cycles through white faces with a lozenge of type 1 or 2 have one common
  displacement `(m₁ n₁, m₂ n₂)` with `m₁, m₂` not both even, and one common length.

Summing the displacements over the fundamental domain, the `c` such cycles satisfy
`c (m₁, m₂) = (h₂, −h₁)`, and their lengths add up to the number `n₂ h₁ + n₁ h₂` of lozenges of
types 1 and 2 (`IsTorusTiling.card_filter_torusChoice_eq_zero`,
`IsTorusTiling.card_filter_torusChoice_eq_one`). So the permutation has sign
`(−1)^{n₂ h₁ + n₁ h₂ + c}`, and `c ≡ h₁ h₂ + h₁ + h₂` modulo `2` because `(m₁, m₂)` is not
divisible by `2`. When `n₁ = 1` or `n₂ = 1` such a cycle may have length `1` on the torus; then
every cycle does and the permutation is the identity, and the same count applies.

## Main statements

* `TauCeti.IsTorusTiling.torusTilingSign_eq`: **the sign of a torus tiling** of height change
  `(h₁, h₂)` in `det K_{ab}` is `(−1)^{h₁ h₂ + (n₂ + 1 + b) h₁ + (n₁ + 1 + a) h₂}`.
* `TauCeti.IsTorusTiling.prod_torusTwist_torusChoice`: its twist signs multiply to
  `(−1)^{b h₁ + a h₂}`.
* `TauCeti.IsTorusTiling.card_filter_torusChoice_eq_zero`,
  `TauCeti.IsTorusTiling.card_filter_torusChoice_eq_one`: `n₂ h₁` white faces of the fundamental
  domain carry a lozenge of type 1 and `n₁ h₂` one of type 2.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Lemma 5.
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Propositions 3.7–3.8 and the proof of Theorem 3.10.
-/

public section

namespace TauCeti

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-! ### The staircase lift of a direction choice -/

section Staircase

variable (f : Fin n₁ × Fin n₂ → Fin 3)

/-- The lift to `ℤ²` of the permutation `u ↦ torusColumn u (f u)`: the point `p` moves by the
offset `δ_k` of the direction `k = f (p mod L)`. -/
private def staircase (p : ℤ × ℤ) : ℤ × ℤ :=
  p + acrossOffset (f (torusIndex n₁ n₂ p))

private theorem torusIndex_staircase (p : ℤ × ℤ) :
    torusIndex n₁ n₂ (staircase f p) =
      torusColumn (torusIndex n₁ n₂ p) (f (torusIndex n₁ n₂ p)) := by
  rw [staircase, map_add, torusColumn_def]

private theorem torusIndex_staircase_iterate (p : ℤ × ℤ) (n : ℕ) :
    torusIndex n₁ n₂ ((staircase f)^[n] p) =
      (fun u => torusColumn u (f u))^[n] (torusIndex n₁ n₂ p) :=
  Function.Semiconj.iterate_right (f := torusIndex n₁ n₂)
    (fun p => torusIndex_staircase f p) n p

private theorem staircase_add {v : ℤ × ℤ} (hv : torusIndex n₁ n₂ v = 0) (p : ℤ × ℤ) :
    staircase f (p + v) = staircase f p + v := by
  simp only [staircase, map_add, hv, add_zero]
  abel

private theorem staircase_iterate_add {v : ℤ × ℤ} (hv : torusIndex n₁ n₂ v = 0) (n : ℕ)
    (p : ℤ × ℤ) : (staircase f)^[n] (p + v) = (staircase f)^[n] p + v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, staircase_add f hv]

private theorem staircase_eq_self_iff (p : ℤ × ℤ) :
    staircase f p = p ↔ f (torusIndex n₁ n₂ p) = 2 := by
  rw [staircase, add_eq_left]
  generalize f (torusIndex n₁ n₂ p) = k
  fin_cases k <;> simp [Prod.ext_iff]

/-- A moving point of the lift goes one step along the diagonal `x − y` and one step up or down
in `x + y`. -/
private theorem staircase_step {p : ℤ × ℤ} (hp : staircase f p ≠ p) :
    (staircase f p).1 - (staircase f p).2 = p.1 - p.2 + 1 ∧
      ((staircase f p).1 + (staircase f p).2 = p.1 + p.2 + 1 ∨
        (staircase f p).1 + (staircase f p).2 = p.1 + p.2 - 1) := by
  rw [Ne, staircase_eq_self_iff] at hp
  simp only [staircase, Prod.fst_add, Prod.snd_add]
  generalize f (torusIndex n₁ n₂ p) = k at hp ⊢
  fin_cases k <;> simp at hp ⊢ <;> omega

/-- Along `n` steps the lift moves by the sum of the offsets of the directions met. -/
private theorem staircase_iterate_sub (n : ℕ) (p : ℤ × ℤ) :
    (staircase f)^[n] p - p = ∑ i ∈ Finset.range n,
      acrossOffset (f ((fun u => torusColumn u (f u))^[i] (torusIndex n₁ n₂ p))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply',
      ← torusIndex_staircase_iterate, staircase]
    abel

variable {f}

private theorem staircase_injective (hf : Function.Bijective fun u => torusColumn u (f u)) :
    Function.Injective (staircase f) := by
  intro p q hpq
  have h := congrArg (torusIndex n₁ n₂) hpq
  rw [torusIndex_staircase, torusIndex_staircase] at h
  have hi : torusIndex n₁ n₂ p = torusIndex n₁ n₂ q := hf.1 h
  simp only [staircase, hi] at hpq
  exact add_right_cancel hpq

private theorem staircase_iterate_ne_self (hF : Function.Injective (staircase f)) {p : ℤ × ℤ}
    (hp : staircase f p ≠ p) (n : ℕ) :
    staircase f ((staircase f)^[n] p) ≠ (staircase f)^[n] p := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (hF h)

private theorem staircase_add_ne_self {p v : ℤ × ℤ} (hv : torusIndex n₁ n₂ v = 0)
    (hp : staircase f p ≠ p) : staircase f (p + v) ≠ p + v := by
  rw [staircase_add f hv]
  exact fun h => hp (add_right_cancel h)

private theorem staircase_iterate_fst_sub_snd (hF : Function.Injective (staircase f))
    {p : ℤ × ℤ} (hp : staircase f p ≠ p) (n : ℕ) :
    ((staircase f)^[n] p).1 - ((staircase f)^[n] p).2 = p.1 - p.2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', (staircase_step f (staircase_iterate_ne_self hF hp n)).1,
      ih]
    push_cast
    ring

/-- **Staircases do not cross.** Two moving points on the same diagonal keep the order of their
values of `x + y`: these values have the same parity and change by `±1` in each step, so they can
only meet, which injectivity forbids. -/
private theorem staircase_lt_of_lt (hF : Function.Injective (staircase f)) {p q : ℤ × ℤ}
    (hp : staircase f p ≠ p) (hq : staircase f q ≠ q) (ht : p.1 - p.2 = q.1 - q.2)
    (hs : p.1 + p.2 < q.1 + q.2) :
    (staircase f p).1 + (staircase f p).2 < (staircase f q).1 + (staircase f q).2 := by
  obtain ⟨htp, hsp⟩ := staircase_step f hp
  obtain ⟨htq, hsq⟩ := staircase_step f hq
  rcases (show (staircase f p).1 + (staircase f p).2 ≤ (staircase f q).1 + (staircase f q).2 by
    omega).lt_or_eq with h | h
  · exact h
  · have hpq : p = q := hF (Prod.ext (by omega) (by omega))
    subst hpq
    omega

private theorem staircase_iterate_lt_of_lt (hF : Function.Injective (staircase f)) (n : ℕ) :
    ∀ {p q : ℤ × ℤ}, staircase f p ≠ p → staircase f q ≠ q → p.1 - p.2 = q.1 - q.2 →
      p.1 + p.2 < q.1 + q.2 →
      ((staircase f)^[n] p).1 + ((staircase f)^[n] p).2 <
        ((staircase f)^[n] q).1 + ((staircase f)^[n] q).2 := by
  induction n with
  | zero => exact fun _ _ _ hs => hs
  | succ n ih =>
    intro p q hp hq ht hs
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨htp, -⟩ := staircase_step f hp
    obtain ⟨htq, -⟩ := staircase_step f hq
    exact ih (fun h => hp (hF h)) (fun h => hq (hF h)) (by omega)
      (staircase_lt_of_lt hF hp hq ht hs)

/-- Conversely, two moving points on one diagonal whose images after `n` steps are ordered by
`x + y` are ordered the same way. -/
private theorem staircase_lt_of_iterate_lt (hF : Function.Injective (staircase f)) (n : ℕ)
    {p q : ℤ × ℤ} (hp : staircase f p ≠ p) (hq : staircase f q ≠ q)
    (ht : p.1 - p.2 = q.1 - q.2)
    (hs : ((staircase f)^[n] p).1 + ((staircase f)^[n] p).2 <
      ((staircase f)^[n] q).1 + ((staircase f)^[n] q).2) : p.1 + p.2 < q.1 + q.2 := by
  rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with h | h | h
  · exact h
  · obtain rfl : p = q := Prod.ext (by omega) (by omega)
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (lt_asymm (staircase_iterate_lt_of_lt hF n hq hp ht.symm h))

/-- The order of two staircases, in either direction: for `ε = ±1`, if `ε (x + y)` is smaller at
`p` than at `q`, it stays smaller along the staircases. -/
private theorem staircase_iterate_mul_lt_of_mul_lt (hF : Function.Injective (staircase f))
    (n : ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {p q : ℤ × ℤ} (hp : staircase f p ≠ p)
    (hq : staircase f q ≠ q) (ht : p.1 - p.2 = q.1 - q.2) (hs : ε * (p.1 + p.2) < ε * (q.1 + q.2)) :
    ε * (((staircase f)^[n] p).1 + ((staircase f)^[n] p).2) <
      ε * (((staircase f)^[n] q).1 + ((staircase f)^[n] q).2) := by
  rcases hε with rfl | rfl
  · have := staircase_iterate_lt_of_lt hF n hp hq ht (by linarith)
    linarith
  · have := staircase_iterate_lt_of_lt hF n hq hp ht.symm (by linarith)
    linarith

private theorem staircase_iterate_mul {p D : ℤ × ℤ} {ℓ : ℕ} (hD : torusIndex n₁ n₂ D = 0)
    (hpD : (staircase f)^[ℓ] p = p + D) (k : ℕ) :
    (staircase f)^[k * ℓ] p = p + k • D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hpD, staircase_iterate_add f hD, ih,
      succ_nsmul]
    abel

/-- The coordinates of `k • D` in `ℤ × ℤ`; stated separately because `simp` would otherwise
rewrite `k • D` itself into a product in the ring `ℤ × ℤ` first. -/
private theorem nsmul_fst' (k : ℕ) (D : ℤ × ℤ) : (k • D).1 = k * D.1 := by
  rw [Prod.smul_fst, nsmul_eq_mul]

/-- See `nsmul_fst'`. -/
private theorem nsmul_snd' (k : ℕ) (D : ℤ × ℤ) : (k • D).2 = k * D.2 := by
  rw [Prod.smul_snd, nsmul_eq_mul]

private theorem staircase_iterate_sub_mul {p D : ℤ × ℤ} {ℓ : ℕ} (hD : torusIndex n₁ n₂ D = 0)
    (hpD : (staircase f)^[ℓ] p = p + D) (k : ℕ) :
    (staircase f)^[k * ℓ] (p - k • D) = p := by
  have hk : torusIndex n₁ n₂ (-(k • D)) = 0 := by rw [map_neg, map_nsmul, hD, smul_zero, neg_zero]
  rw [sub_eq_add_neg, staircase_iterate_add f hk, staircase_iterate_mul hD hpD]
  abel

/-- The displacement `D` of a moving point over `ℓ` steps satisfies `D.1 − D.2 = ℓ`. -/
private theorem fst_sub_snd_of_iterate (hF : Function.Injective (staircase f)) {p D : ℤ × ℤ}
    {ℓ : ℕ} (hp : staircase f p ≠ p) (hpD : (staircase f)^[ℓ] p = p + D) :
    D.1 - D.2 = ℓ := by
  have := staircase_iterate_fst_sub_snd hF hp ℓ
  rw [hpD, Prod.fst_add, Prod.snd_add] at this
  linarith

/-- The core of `staircase_smul_eq_smul`: two moving points on the same diagonal, the first below
the second. -/
private theorem staircase_smul_eq_smul_of_lt (hF : Function.Injective (staircase f))
    {p q D D' : ℤ × ℤ} {ℓ ℓ' : ℕ} (hp : staircase f p ≠ p) (hq : staircase f q ≠ q)
    (hD : torusIndex n₁ n₂ D = 0) (hD' : torusIndex n₁ n₂ D' = 0)
    (hpD : (staircase f)^[ℓ] p = p + D) (hqD : (staircase f)^[ℓ'] q = q + D')
    (ht : p.1 - p.2 = q.1 - q.2) (hs : p.1 + p.2 < q.1 + q.2) : ℓ' • D = ℓ • D' := by
  have tD := fst_sub_snd_of_iterate hF hp hpD
  have tD' := fst_sub_snd_of_iterate hF hq hqD
  set N := (q.1 + q.2 - (p.1 + p.2)).toNat
  have hN' : (N : ℤ) = q.1 + q.2 - (p.1 + p.2) := Int.toNat_of_nonneg (by omega)
  have hcomm : N * ℓ * ℓ' = N * ℓ' * ℓ := by ring
  -- Forward: after `N ℓ ℓ'` steps `p` and `q` have moved by `N ℓ' D` and `N ℓ D'`.
  have hfwd := staircase_iterate_lt_of_lt hF (N * ℓ' * ℓ) hp hq ht hs
  rw [staircase_iterate_mul hD hpD, ← hcomm, staircase_iterate_mul hD' hqD] at hfwd
  -- Backward: the points `N ℓ ℓ'` steps before `p` and `q` are in the same order.
  have hP : staircase f (p - (N * ℓ') • D) ≠ p - (N * ℓ') • D := by
    rw [sub_eq_add_neg]
    exact staircase_add_ne_self (by rw [map_neg, map_nsmul, hD, smul_zero, neg_zero]) hp
  have hQ : staircase f (q - (N * ℓ) • D') ≠ q - (N * ℓ) • D' := by
    rw [sub_eq_add_neg]
    exact staircase_add_ne_self (by rw [map_neg, map_nsmul, hD', smul_zero, neg_zero]) hq
  have hbwd : (p - (N * ℓ') • D).1 + (p - (N * ℓ') • D).2 <
      (q - (N * ℓ) • D').1 + (q - (N * ℓ) • D').2 := by
    have htPQ : (p - (N * ℓ') • D).1 - (p - (N * ℓ') • D).2 =
        (q - (N * ℓ) • D').1 - (q - (N * ℓ) • D').2 := by
      simp only [Prod.fst_sub, Prod.snd_sub, nsmul_fst', nsmul_snd']
      push_cast
      linear_combination ht - (N : ℤ) * ℓ' * tD + (N : ℤ) * ℓ * tD'
    refine staircase_lt_of_iterate_lt hF (N * ℓ' * ℓ) hP hQ htPQ ?_
    rw [staircase_iterate_sub_mul hD hpD, ← hcomm, staircase_iterate_sub_mul hD' hqD]
    exact hs
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, nsmul_fst',
    nsmul_snd'] at hfwd hbwd
  push_cast at hfwd hbwd
  -- `e` is the drift of `x + y` between the two staircases over `ℓ ℓ'` steps.
  set e : ℤ := ℓ * (D'.1 + D'.2) - ℓ' * (D.1 + D.2)
  have he0 : e = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  have h2 : ∀ x y : ℤ, 2 * x = 2 * y → x = y := fun x y h => by omega
  refine Prod.ext ?_ ?_ <;> simp only [nsmul_fst', nsmul_snd'] <;>
    refine h2 _ _ ?_
  · linear_combination (ℓ' : ℤ) * tD - (ℓ : ℤ) * tD' - he0
  · linear_combination -(ℓ' : ℤ) * tD + (ℓ : ℤ) * tD' - he0

/-- **Staircases are parallel.** If two moving points return to themselves up to the
translations `D` and `D'` of `L` after `ℓ` and `ℓ'` steps, then `ℓ' D = ℓ D'`: otherwise the two
staircases, which cannot cross, would drift apart in `x + y` at a positive rate in one direction
of time and so cross in the other. -/
private theorem staircase_smul_eq_smul (hF : Function.Injective (staircase f))
    {p q D D' : ℤ × ℤ} {ℓ ℓ' : ℕ} (hp : staircase f p ≠ p) (hq : staircase f q ≠ q)
    (hD : torusIndex n₁ n₂ D = 0) (hD' : torusIndex n₁ n₂ D' = 0)
    (hpD : (staircase f)^[ℓ] p = p + D) (hqD : (staircase f)^[ℓ'] q = q + D') :
    ℓ' • D = ℓ • D' := by
  -- First the case of two points on the same diagonal.
  have key : ∀ {p q D D' : ℤ × ℤ} {ℓ ℓ' : ℕ}, staircase f p ≠ p → staircase f q ≠ q →
      torusIndex n₁ n₂ D = 0 → torusIndex n₁ n₂ D' = 0 →
      (staircase f)^[ℓ] p = p + D → (staircase f)^[ℓ'] q = q + D' →
      p.1 - p.2 = q.1 - q.2 → ℓ' • D = ℓ • D' := by
    intro p q D D' ℓ ℓ' hp hq hD hD' hpD hqD ht
    rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hs | hs | hs
    · exact staircase_smul_eq_smul_of_lt hF hp hq hD hD' hpD hqD ht hs
    · obtain rfl : p = q := Prod.ext (by omega) (by omega)
      have h1 := staircase_iterate_mul hD hpD ℓ'
      have h2 := staircase_iterate_mul hD' hqD ℓ
      rw [mul_comm, h1] at h2
      exact add_left_cancel h2
    · exact (staircase_smul_eq_smul_of_lt hF hq hp hD' hD hqD hpD ht.symm hs).symm
  -- Move the point on the lower diagonal forward along its staircase.
  have shift : ∀ {p D : ℤ × ℤ} {ℓ : ℕ} (j : ℕ), staircase f p ≠ p →
      torusIndex n₁ n₂ D = 0 → (staircase f)^[ℓ] p = p + D →
      staircase f ((staircase f)^[j] p) ≠ (staircase f)^[j] p ∧
        (staircase f)^[ℓ] ((staircase f)^[j] p) = (staircase f)^[j] p + D :=
    fun j hp hD hpD => ⟨staircase_iterate_ne_self hF hp j, by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hpD,
        staircase_iterate_add f hD]⟩
  have tp := staircase_iterate_fst_sub_snd hF hp
  have tq := staircase_iterate_fst_sub_snd hF hq
  rcases le_total (p.1 - p.2) (q.1 - q.2) with h | h
  · obtain ⟨hp', hpD'⟩ := shift (q.1 - q.2 - (p.1 - p.2)).toNat hp hD hpD
    exact key hp' hq hD hD' hpD' hqD (by rw [tp]; omega)
  · obtain ⟨hq', hqD'⟩ := shift (p.1 - p.2 - (q.1 - q.2)).toNat hq hD' hqD
    exact key hp hq' hD hD' hpD hqD' (by rw [tq]; omega)

/-- Walking along a staircase `m` steps at a time, against its translates by the multiples of
`v ∈ L`, which lies `m` diagonals further on: for `ε = ±1`, if `ε (x + y)` is smaller at `F^[m] p`
than at `p + v`, then it is smaller at `F^[(j + 1) m] p` than at `p + (j + 1) v` for every `j`. -/
private theorem staircase_chain (hF : Function.Injective (staircase f)) {p v : ℤ × ℤ} {m : ℕ}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hp : staircase f p ≠ p) (hv : torusIndex n₁ n₂ v = 0)
    (hm : (m : ℤ) = v.1 - v.2)
    (h : ε * (((staircase f)^[m] p).1 + ((staircase f)^[m] p).2) < ε * ((p + v).1 + (p + v).2))
    (j : ℕ) :
    ε * (((staircase f)^[(j + 1) * m] p).1 + ((staircase f)^[(j + 1) * m] p).2) <
      ε * ((p + (j + 1) • v).1 + (p + (j + 1) • v).2) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hvt : torusIndex n₁ n₂ ((j + 1) • v) = 0 := by rw [map_nsmul, hv, smul_zero]
    have ht : ((staircase f)^[(j + 1) * m] p).1 - ((staircase f)^[(j + 1) * m] p).2 =
        (p + (j + 1) • v).1 - (p + (j + 1) • v).2 := by
      rw [staircase_iterate_fst_sub_snd hF hp]
      simp only [Prod.fst_add, Prod.snd_add, nsmul_fst', nsmul_snd']
      push_cast
      rw [hm]
      ring
    have hlt := staircase_iterate_mul_lt_of_mul_lt hF m hε (staircase_iterate_ne_self hF hp _)
      (staircase_add_ne_self hvt hp) ht ih
    rw [← Function.iterate_add_apply, staircase_iterate_add f hvt] at hlt
    rw [show (j + 1 + 1) * m = m + (j + 1) * m by ring]
    simp only [Prod.fst_add, Prod.snd_add, nsmul_fst', nsmul_snd'] at hlt h ⊢
    push_cast at hlt ⊢
    rcases hε with rfl | rfl <;> linarith

/-- **The displacement of a staircase is primitive in `L`.** If a moving point returns to its
class modulo `L` after `ℓ > 0` steps and not before, its displacement `D` is not `q v` for
`v ∈ L` and `q ≥ 2`: otherwise the staircase and its translate by `v` would be distinct
staircases, `v` steps apart, and translating by `v` again and again would carry the first above
the second and back onto itself. -/
private theorem staircase_nsmul_ne (hF : Function.Injective (staircase f)) {p D : ℤ × ℤ}
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hp : staircase f p ≠ p) (hpD : (staircase f)^[ℓ] p = p + D)
    (hmin : ∀ m, 0 < m → m < ℓ → torusIndex n₁ n₂ ((staircase f)^[m] p) ≠ torusIndex n₁ n₂ p)
    {q : ℕ} (hq : 2 ≤ q) {v : ℤ × ℤ} (hv : torusIndex n₁ n₂ v = 0) : q • v ≠ D := by
  rintro rfl
  have tD := fst_sub_snd_of_iterate hF hp hpD
  simp only [nsmul_fst', nsmul_snd'] at tD
  set m := (v.1 - v.2).toNat
  have hm' : (m : ℤ) = v.1 - v.2 := Int.toNat_of_nonneg (by nlinarith)
  have hqm : q * m = ℓ := by
    have : ((q * m : ℕ) : ℤ) = ℓ := by push_cast; rw [hm']; linarith
    exact_mod_cast this
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hqm; omega
  have hmℓ : m < ℓ := by rw [← hqm]; nlinarith
  have hne : (staircase f)^[m] p ≠ p + v := by
    intro h
    refine hmin m hm0 hmℓ ?_
    rw [h, map_add, hv, add_zero]
  have ht1 : ((staircase f)^[m] p).1 - ((staircase f)^[m] p).2 = (p + v).1 - (p + v).2 := by
    rw [staircase_iterate_fst_sub_snd hF hp, hm', Prod.fst_add, Prod.snd_add]
    ring
  -- The staircase of `p` lies strictly on one side of its translate by `v`, hence of its
  -- translate by `q v = D`, which is itself.
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ε * (((staircase f)^[m] p).1 + ((staircase f)^[m] p).2) < ε * ((p + v).1 + (p + v).2) := by
    rcases lt_or_gt_of_ne (show ((staircase f)^[m] p).1 + ((staircase f)^[m] p).2 ≠
        (p + v).1 + (p + v).2 from fun h => hne (Prod.ext (by omega) (by omega))) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have := staircase_chain hF hε hp hv hm' h (q - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q), hqm, hpD] at this
  exact lt_irrefl _ this

/-- Two primitive elements `D, D'` of `L` with `ℓ' D = ℓ D'` for `ℓ, ℓ' > 0` are equal. -/
private theorem eq_of_nsmul_eq_nsmul {D D' : ℤ × ℤ} {ℓ ℓ' : ℕ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hD : torusIndex n₁ n₂ D = 0) (hD' : torusIndex n₁ n₂ D' = 0) (h : ℓ' • D = ℓ • D')
    (hpD : ∀ q : ℕ, 2 ≤ q → ∀ v, torusIndex n₁ n₂ v = 0 → q • v ≠ D)
    (hpD' : ∀ q : ℕ, 2 ≤ q → ∀ v, torusIndex n₁ n₂ v = 0 → q • v ≠ D') : D = D' := by
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime ℓ ℓ'
  have hg : 0 < Nat.gcd ℓ ℓ' := Nat.gcd_pos_of_pos_left _ hℓ
  generalize Nat.gcd ℓ ℓ' = g at ha hb hg
  subst ha hb
  have hg' : (g : ℤ) ≠ 0 := by positivity
  -- Cancelling the common factor, `b D = a D'`.
  have hb1 : (b : ℤ) * D.1 = a * D'.1 := by
    have h1 := congrArg Prod.fst h
    simp only [nsmul_fst'] at h1
    push_cast at h1
    exact mul_right_cancel₀ hg' (by linear_combination h1)
  have hb2 : (b : ℤ) * D.2 = a * D'.2 := by
    have h1 := congrArg Prod.snd h
    simp only [nsmul_snd'] at h1
    push_cast at h1
    exact mul_right_cancel₀ hg' (by linear_combination h1)
  -- Bezout: `D = a w` and `D' = b w` for `w = x D + y D' ∈ L`.
  have hbez : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
  set w : ℤ × ℤ := Nat.gcdA a b • D + Nat.gcdB a b • D'
  have hw : torusIndex n₁ n₂ w = 0 := by
    rw [map_add, map_zsmul, map_zsmul, hD, hD', smul_zero, smul_zero, add_zero]
  have haw : a • w = D := by
    refine Prod.ext ?_ ?_ <;>
      simp only [w, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
    · linear_combination D.1 * hbez - Nat.gcdB a b * hb1
    · linear_combination D.2 * hbez - Nat.gcdB a b * hb2
  have hbw : b • w = D' := by
    refine Prod.ext ?_ ?_ <;>
      simp only [w, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
    · linear_combination D'.1 * hbez + Nat.gcdA a b * hb1
    · linear_combination D'.2 * hbez + Nat.gcdA a b * hb2
  have ha1 : a = 1 := by
    have : a ≠ 0 := by rintro rfl; simp at hℓ
    by_contra ha1
    exact hpD a (by omega) w hw haw
  have hb1' : b = 1 := by
    have : b ≠ 0 := by rintro rfl; simp at hℓ'
    by_contra hb1'
    exact hpD' b (by omega) w hw hbw
  rw [← haw, ← hbw, ha1, hb1']

end Staircase

/-! ### The cycles of the torus permutation -/

section Cycles

open Finset

variable {f : Fin n₁ × Fin n₂ → Fin 3} (hf : Function.Bijective fun u => torusColumn u (f u))

private theorem ofBijective_pow_apply (n : ℕ) (u : Fin n₁ × Fin n₂) :
    (Equiv.ofBijective _ hf ^ n) u = (fun u => torusColumn u (f u))^[n] u := by
  rw [Equiv.Perm.coe_pow]
  rfl

/-- The length of the cycle of `u` under `u ↦ torusColumn u (f u)`: the order of its cycle
factor, `1` for a fixed point. -/
private noncomputable def torusPeriod (u : Fin n₁ × Fin n₂) : ℕ :=
  orderOf (Equiv.Perm.cycleOf (Equiv.ofBijective _ hf) u)

private theorem torusPeriod_pos (u : Fin n₁ × Fin n₂) : 0 < torusPeriod hf u :=
  orderOf_pos _

private theorem pow_torusPeriod_apply (u : Fin n₁ × Fin n₂) :
    (Equiv.ofBijective _ hf ^ torusPeriod hf u) u = u := by
  rw [torusPeriod, ← Equiv.Perm.cycleOf_pow_apply_self, pow_orderOf_eq_one,
    Equiv.Perm.one_apply]

private theorem torusPeriod_eq_one {u : Fin n₁ × Fin n₂} (hu : Equiv.ofBijective _ hf u = u) :
    torusPeriod hf u = 1 := by
  rw [torusPeriod, (Equiv.Perm.cycleOf_eq_one_iff _).2 hu, orderOf_one]

private theorem torusPeriod_dvd {u : Fin n₁ × Fin n₂} {m : ℕ}
    (hm : (Equiv.ofBijective _ hf ^ m) u = u) : torusPeriod hf u ∣ m := by
  by_cases hu : Equiv.ofBijective _ hf u = u
  · rw [torusPeriod_eq_one hf hu]
    exact one_dvd m
  · refine orderOf_dvd_of_pow_eq_one ?_
    rwa [(Equiv.Perm.isCycle_cycleOf _ hu).pow_eq_one_iff'
      (by rwa [Equiv.Perm.cycleOf_apply_self]), Equiv.Perm.cycleOf_pow_apply_self]

/-- The displacement in `ℤ²` of the staircase through the representative of `u` over one period
of `u`; it lies in `L`. -/
private noncomputable def torusDisp (u : Fin n₁ × Fin n₂) : ℤ × ℤ :=
  (staircase f)^[torusPeriod hf u] (torusPoint u) - torusPoint u

private theorem staircase_iterate_torusPeriod (u : Fin n₁ × Fin n₂) :
    (staircase f)^[torusPeriod hf u] (torusPoint u) = torusPoint u + torusDisp hf u := by
  rw [torusDisp]
  abel

private theorem torusIndex_torusDisp (u : Fin n₁ × Fin n₂) :
    torusIndex n₁ n₂ (torusDisp hf u) = 0 := by
  rw [torusDisp, map_sub, torusIndex_staircase_iterate, torusIndex_torusPoint,
    ← ofBijective_pow_apply hf, pow_torusPeriod_apply, sub_self]

private theorem staircase_torusPoint_ne {u : Fin n₁ × Fin n₂} (hu : f u ≠ 2) :
    staircase f (torusPoint u) ≠ torusPoint u := by
  rwa [Ne, staircase_eq_self_iff, torusIndex_torusPoint]

private theorem nsmul_ne_torusDisp {u : Fin n₁ × Fin n₂} (hu : f u ≠ 2) {q : ℕ} (hq : 2 ≤ q)
    {v : ℤ × ℤ} (hv : torusIndex n₁ n₂ v = 0) : q • v ≠ torusDisp hf u :=
  staircase_nsmul_ne (staircase_injective hf) (torusPeriod_pos hf u) (staircase_torusPoint_ne hu)
    (staircase_iterate_torusPeriod hf u) (fun m hm0 hmℓ h => by
      rw [torusIndex_staircase_iterate, torusIndex_torusPoint, ← ofBijective_pow_apply hf] at h
      exact absurd (Nat.le_of_dvd hm0 (torusPeriod_dvd hf h)) (not_le.2 hmℓ)) hq hv

/-- **All staircases have the same displacement.** -/
private theorem torusDisp_eq {u u' : Fin n₁ × Fin n₂} (hu : f u ≠ 2) (hu' : f u' ≠ 2) :
    torusDisp hf u = torusDisp hf u' :=
  eq_of_nsmul_eq_nsmul (torusPeriod_pos hf u) (torusPeriod_pos hf u')
    (torusIndex_torusDisp hf u) (torusIndex_torusDisp hf u')
    (staircase_smul_eq_smul (staircase_injective hf) (staircase_torusPoint_ne hu)
      (staircase_torusPoint_ne hu') (torusIndex_torusDisp hf u) (torusIndex_torusDisp hf u')
      (staircase_iterate_torusPeriod hf u) (staircase_iterate_torusPeriod hf u'))
    (fun _ hq _ hv => nsmul_ne_torusDisp hf hu hq hv)
    (fun _ hq _ hv => nsmul_ne_torusDisp hf hu' hq hv)

/-- **All cycles through white faces with a lozenge of type 1 or 2 have the same length.** -/
private theorem torusPeriod_eq {u u' : Fin n₁ × Fin n₂} (hu : f u ≠ 2) (hu' : f u' ≠ 2) :
    torusPeriod hf u = torusPeriod hf u' := by
  have h1 := fst_sub_snd_of_iterate (staircase_injective hf) (staircase_torusPoint_ne hu)
    (staircase_iterate_torusPeriod hf u)
  have h2 := fst_sub_snd_of_iterate (staircase_injective hf) (staircase_torusPoint_ne hu')
    (staircase_iterate_torusPeriod hf u')
  rw [torusDisp_eq hf hu hu'] at h1
  exact_mod_cast h1.symm.trans h2

omit [NeZero n₁] [NeZero n₂] in
/-- The sum of the offsets of the chosen directions counts the choices `1` and `0`. -/
private theorem sum_acrossOffset (f : Fin n₁ × Fin n₂ → Fin 3) :
    ∑ u, acrossOffset (f u) =
      (((univ.filter fun u => f u = 1).card : ℤ), -((univ.filter fun u => f u = 0).card : ℤ)) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, natCast_card_filter,
    ← sum_neg_distrib] <;> refine sum_congr rfl fun u _ => ?_ <;>
    generalize f u = k <;> fin_cases k <;> simp

include hf in
/-- Summed over the fundamental domain, the displacements along `n` steps are `n` times the sum
of the offsets: the `i`-th steps of all points are the offsets of all points, permuted. -/
private theorem sum_staircase_iterate_sub (n : ℕ) :
    ∑ u : Fin n₁ × Fin n₂, ((staircase f)^[n] (torusPoint u) - torusPoint u) =
      n • ∑ u, acrossOffset (f u) := by
  calc ∑ u : Fin n₁ × Fin n₂, ((staircase f)^[n] (torusPoint u) - torusPoint u)
      = ∑ i ∈ range n, ∑ u, acrossOffset (f ((Equiv.ofBijective _ hf ^ i) u)) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [staircase_iterate_sub, torusIndex_torusPoint]
        simp only [ofBijective_pow_apply hf]
    _ = n • ∑ u, acrossOffset (f u) := by
        simp only [Equiv.sum_comp (Equiv.ofBijective _ hf ^ _) fun u => acrossOffset (f u),
          sum_const, card_range]

/-- Over one common period, every white face with a lozenge of type 1 or 2 moves by the common
displacement and every other one stays put, so `#{f ≠ 2} • D = ℓ • Σ_u δ(f u)`. -/
private theorem card_nsmul_torusDisp {u₀ : Fin n₁ × Fin n₂} (hu₀ : f u₀ ≠ 2) :
    (univ.filter fun u => f u ≠ 2).card • torusDisp hf u₀ =
      torusPeriod hf u₀ • ∑ u, acrossOffset (f u) := by
  rw [← sum_staircase_iterate_sub hf, ← sum_const, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [torusPeriod_eq hf hu₀ hu, torusDisp_eq hf hu₀ hu, torusDisp]
  · rw [Function.iterate_fixed ((staircase_eq_self_iff f _).2 (by
      rw [torusIndex_torusPoint]; exact not_not.1 hu)), sub_self]

/-- If the cycles through white faces with a lozenge of type 1 or 2 have length `ℓ ≥ 2`, then the
nontrivial cycles of the permutation are exactly these, all of length `ℓ`. -/
private theorem cycleType_eq_replicate {u₀ : Fin n₁ × Fin n₂} (hu₀ : f u₀ ≠ 2)
    (hℓ : 2 ≤ torusPeriod hf u₀) :
    Equiv.Perm.supportFinset (Equiv.ofBijective _ hf) = univ.filter (fun u => f u ≠ 2) ∧
      Equiv.Perm.cycleType (Equiv.ofBijective _ hf) = Multiset.replicate
        (Multiset.card (Equiv.Perm.cycleType (Equiv.ofBijective _ hf))) (torusPeriod hf u₀) := by
  refine ⟨?_, Multiset.eq_replicate.2 ⟨rfl, fun n hn => ?_⟩⟩
  · ext u
    rw [Equiv.Perm.mem_supportFinset_iff, mem_filter, and_iff_right (mem_univ u)]
    refine ⟨fun h hu => h ?_, fun hu h => ?_⟩
    · simp [hu]
    · have := torusPeriod_eq_one hf h
      rw [torusPeriod_eq hf hu hu₀] at this
      omega
  · rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hn
    obtain ⟨σc, hσc, rfl⟩ := hn
    have hσc' : σc ∈ Equiv.Perm.cycleFactorsFinset (Equiv.ofBijective _ hf) := hσc
    obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hσc'
    obtain ⟨x, hx, -⟩ := id hcyc
    have hxs : x ∈ σc.supportFinset := Equiv.Perm.mem_supportFinset_iff.2 hx
    have hσx : Equiv.ofBijective _ hf x ≠ x := hagree x hxs ▸ hx
    have hfx : f x ≠ 2 := fun h2 => hσx (by simp [h2])
    rw [Function.comp_apply, ← hcyc.orderOf, Equiv.Perm.cycle_is_cycleOf hxs hσc',
      ← torusPeriod_eq hf hfx hu₀, torusPeriod]

/-- **The cycle count.** With `ℓ` the common length of the cycles through white faces with a
lozenge of type 1 or 2, there are `c` such cycles, `c ℓ = #{f ≠ 2}`, and the permutation has sign
`(−1)^{#{f ≠ 2} + c}`. When `ℓ = 1` these cycles are fixed points and the permutation is the
identity. -/
private theorem exists_mul_torusPeriod_eq {u₀ : Fin n₁ × Fin n₂} (hu₀ : f u₀ ≠ 2) :
    ∃ c : ℕ, c * torusPeriod hf u₀ = (univ.filter fun u => f u ≠ 2).card ∧
      ((Equiv.Perm.sign (Equiv.ofBijective _ hf) : ℤ) : ℝ) =
        (-1) ^ ((univ.filter fun u => f u ≠ 2).card + c) := by
  rcases (show 1 = torusPeriod hf u₀ ∨ 2 ≤ torusPeriod hf u₀ by
    have := torusPeriod_pos hf u₀; omega) with hℓ1 | hℓ2
  · have h1 : Equiv.ofBijective _ hf = 1 := Equiv.ext fun u => by
      by_cases hu : f u = 2
      · simp [hu]
      · have := pow_torusPeriod_apply hf u
        rwa [torusPeriod_eq hf hu hu₀, ← hℓ1, pow_one] at this
    refine ⟨(univ.filter fun u => f u ≠ 2).card, by rw [← hℓ1, mul_one], ?_⟩
    rw [h1, Equiv.Perm.sign_one, ← two_mul, pow_mul]
    simp
  · obtain ⟨hsupp, hrep⟩ := cycleType_eq_replicate hf hu₀ hℓ2
    have hsumct := Equiv.Perm.sum_cycleType (Equiv.ofBijective _ hf)
    rw [hsupp] at hsumct
    refine ⟨Multiset.card (Equiv.Perm.cycleType (Equiv.ofBijective _ hf)), ?_, ?_⟩
    · rw [← hsumct, hrep, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
    · rw [Equiv.Perm.sign_of_cycleType, hsumct]
      push_cast
      rfl

/-- **The count of a direction choice.** There is an integer `c` and a pair `(m₁, m₂)`, not both
even, with `c m₁ n₁ = #{f = 1}`, `c m₂ n₂ = −#{f = 0}`, such that the permutation
`u ↦ torusColumn u (f u)` has sign `(−1)^{#{f = 0} + #{f = 1} + c}`: the nontrivial staircases
form `c` cycles of a common displacement `(m₁ n₁, m₂ n₂)`, primitive in `L`. -/
private theorem exists_sign_eq : ∃ (c : ℕ) (m₁ m₂ : ℤ), ¬(Even m₁ ∧ Even m₂) ∧
    (c : ℤ) * (m₁ * n₁) = (univ.filter fun u => f u = 1).card ∧
    (c : ℤ) * (m₂ * n₂) = -((univ.filter fun u => f u = 0).card : ℤ) ∧
    ((Equiv.Perm.sign (Equiv.ofBijective _ hf) : ℤ) : ℝ) =
      (-1) ^ ((univ.filter fun u => f u = 0).card + (univ.filter fun u => f u = 1).card + c) := by
  have hS : (univ.filter fun u => f u ≠ 2).card =
      (univ.filter fun u => f u = 0).card + (univ.filter fun u => f u = 1).card := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    generalize f u = k
    fin_cases k <;> rfl
  by_cases hex : ∃ u₀, f u₀ ≠ 2
  swap
  · -- Every lozenge has type 3: the permutation is the identity.
    simp only [not_exists, not_not] at hex
    have h1 : Equiv.ofBijective _ hf = 1 := Equiv.ext fun u => by simp [hex u]
    have hA : ∀ k : Fin 3, k ≠ 2 → (univ.filter fun u => f u = k).card = 0 := fun k hk =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun u _ => by rw [hex u]; exact hk.symm)
    refine ⟨0, 1, 0, by simp, by simp [hA 1 (by decide)], by simp [hA 0 (by decide)], ?_⟩
    rw [h1, Equiv.Perm.sign_one, hA 0 (by decide), hA 1 (by decide)]
    simp
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨m₁, m₂, hD⟩ := torusIndex_eq_zero_iff.1 (torusIndex_torusDisp hf u₀)
  have hprim : ¬(Even m₁ ∧ Even m₂) := by
    rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine nsmul_ne_torusDisp hf hu₀ le_rfl (torusIndex_mul_mul k₁ k₂) ?_
    rw [hD, hk₁, hk₂]
    refine Prod.ext ?_ ?_ <;> simp only [nsmul_fst', nsmul_snd'] <;> push_cast <;> ring
  obtain ⟨c, hcℓ, hsign⟩ := exists_mul_torusPeriod_eq hf hu₀
  have hsum := card_nsmul_torusDisp hf hu₀
  rw [sum_acrossOffset, ← hcℓ, hD] at hsum
  have hℓ0 : (torusPeriod hf u₀ : ℤ) ≠ 0 := by have := torusPeriod_pos hf u₀; positivity
  refine ⟨c, m₁, m₂, hprim, mul_left_cancel₀ hℓ0 ?_, mul_left_cancel₀ hℓ0 ?_, by rw [hsign, hS]⟩
  · have h1 := congrArg Prod.fst hsum
    simp only [nsmul_fst'] at h1
    push_cast at h1
    linear_combination h1
  · have h1 := congrArg Prod.snd hsum
    simp only [nsmul_snd'] at h1
    push_cast at h1
    linear_combination h1

end Cycles

/-! ### Torus tilings -/

section TorusTiling

open Finset

variable {M : Set TriEdge}

omit [NeZero n₁] [NeZero n₂] in
private theorem IsTiling.torusChoice_eq_zero_iff (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) : torusChoice n₁ n₂ M u = 0 ↔ (⟨torusPoint u, 0⟩ : TriEdge) ∈ M := by
  rw [eq_comm, ← h.edge_mem_iff_eq_torusChoice u]
  simp

omit [NeZero n₁] [NeZero n₂] in
private theorem IsTiling.torusChoice_eq_one_iff (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) :
    torusChoice n₁ n₂ M u = 1 ↔ (⟨torusPoint u + (1, 0), 1⟩ : TriEdge) ∈ M := by
  rw [eq_comm, ← h.edge_mem_iff_eq_torusChoice u]
  simp

omit [NeZero n₁] [NeZero n₂] in
/-- Counting white faces of the fundamental domain is counting points of
`[0, n₁) × [0, n₂)`. -/
private theorem card_filter_val_eq (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (univ.filter fun u : Fin n₁ × Fin n₂ => P ((u.1 : ℕ), (u.2 : ℕ))).card =
      ((range n₁ ×ˢ range n₂).filter P).card := by
  refine card_bij (fun u _ => ((u.1 : ℕ), (u.2 : ℕ))) (fun u hu => ?_) (fun u _ u' _ h => ?_)
    (fun p hp => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hu
    simp [hu]
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · simp only [mem_filter, mem_product, mem_range] at hp
    exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), by simpa using hp.2, rfl⟩

omit [NeZero n₁] [NeZero n₂] in
/-- **Type-1 lozenges of a torus tiling**: `n₂ h₁` white faces of the fundamental domain pick
direction `0`. -/
theorem IsTorusTiling.card_filter_torusChoice_eq_zero (h : IsTorusTiling n₁ n₂ M) :
    (univ.filter fun u => torusChoice n₁ n₂ M u = 0).card = n₂ * (heightChange n₁ n₂ M).1 := by
  classical
  rw [← h.card_filter_type_one 0 0, ← card_filter_val_eq]
  congr 1
  refine filter_congr fun u _ => ?_
  rw [h.isTiling.torusChoice_eq_zero_iff, torusPoint_def, zero_add, zero_add]

omit [NeZero n₁] [NeZero n₂] in
/-- **Type-2 lozenges of a torus tiling**: `n₁ h₂` white faces of the fundamental domain pick
direction `1`. -/
theorem IsTorusTiling.card_filter_torusChoice_eq_one (h : IsTorusTiling n₁ n₂ M) :
    (univ.filter fun u => torusChoice n₁ n₂ M u = 1).card = n₁ * (heightChange n₁ n₂ M).2 := by
  classical
  rw [← h.card_filter_type_two 1 0, ← card_filter_val_eq]
  congr 1
  refine filter_congr fun u _ => ?_
  rw [h.isTiling.torusChoice_eq_one_iff, torusPoint_def, zero_add, add_comm (1 : ℤ),
    Prod.mk_add_mk, add_zero]

omit [NeZero n₁] in
/-- The type-1 lozenges of the first row, which cross the horizontal seam, are `h₁` many. -/
private theorem IsTorusTiling.card_filter_torusChoice_eq_zero_and
    (h : IsTorusTiling n₁ n₂ M) :
    (univ.filter fun u : Fin n₁ × Fin n₂ =>
      torusChoice n₁ n₂ M u = 0 ∧ (u.2 : ℕ) = 0).card = (heightChange n₁ n₂ M).1 := by
  classical
  simp only [heightChange_def]
  refine card_bij (fun (u : Fin n₁ × Fin n₂) _ => (u.1 : ℕ)) (fun u hu => ?_)
    (fun u hu u' hu' h' => ?_) (fun x hx => ?_)
  · simp only [mem_filter, mem_univ, true_and, h.isTiling.torusChoice_eq_zero_iff,
      torusPoint_def] at hu
    simpa [hu.2] using hu.1
  · simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact Prod.ext (Fin.ext h') (Fin.ext (hu.2.trans hu'.2.symm))
  · simp only [mem_filter, mem_range] at hx
    refine ⟨(⟨x, hx.1⟩, ⟨0, Nat.pos_of_neZero n₂⟩), ?_, rfl⟩
    simpa [h.isTiling.torusChoice_eq_zero_iff, torusPoint_def] using hx.2

omit [NeZero n₂] in
/-- The type-2 lozenges of the last column, which cross the vertical seam, are `h₂` many. -/
private theorem IsTorusTiling.card_filter_torusChoice_eq_one_and
    (h : IsTorusTiling n₁ n₂ M) :
    (univ.filter fun u : Fin n₁ × Fin n₂ =>
      torusChoice n₁ n₂ M u = 1 ∧ (u.1 : ℕ) + 1 = n₁).card = (heightChange n₁ n₂ M).2 := by
  classical
  rw [← h.card_filter_range_eq_heightChange_snd n₁ 0]
  refine card_bij (fun (u : Fin n₁ × Fin n₂) _ => (u.2 : ℕ)) (fun u hu => ?_)
    (fun u hu u' hu' h' => ?_) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and, h.isTiling.torusChoice_eq_one_iff,
      torusPoint_def] at hu
    have h1 : ((u.1 : ℕ) : ℤ) + 1 = n₁ := by exact_mod_cast hu.2
    simpa [h1] using hu.1
  · simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h')
  · simp only [mem_filter, mem_range] at hy
    have hn : n₁ - 1 + 1 = n₁ := Nat.sub_add_cancel (Nat.pos_of_neZero n₁)
    refine ⟨(⟨n₁ - 1, by omega⟩, ⟨y, hy.1⟩), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, h.isTiling.torusChoice_eq_one_iff,
      torusPoint_def, Prod.mk_add_mk, add_zero, hn, and_true]
    have h1 : (((n₁ - 1 : ℕ) : ℤ) + 1) = n₁ := by exact_mod_cast hn
    simpa [h1] using hy.2

/-- **The twist signs of a torus tiling.** The edges of `M` at the white faces of the fundamental
domain cross the horizontal seam `h₁` times and the vertical seam `h₂` times, so their twist signs
in `K_{ab}` multiply to `(−1)^{b h₁ + a h₂}`. -/
theorem IsTorusTiling.prod_torusTwist_torusChoice (h : IsTorusTiling n₁ n₂ M) (a b : Fin 2) :
    ∏ u, torusTwist a b u (torusChoice n₁ n₂ M u) =
      (-1) ^ ((b : ℕ) * (heightChange n₁ n₂ M).1 + (a : ℕ) * (heightChange n₁ n₂ M).2) := by
  classical
  have key : ∀ (u : Fin n₁ × Fin n₂) (k : Fin 3), torusTwist a b u k =
      (-1) ^ ((if k = 0 ∧ (u.2 : ℕ) = 0 then (b : ℕ) else 0) +
        if k = 1 ∧ (u.1 : ℕ) + 1 = n₁ then (a : ℕ) else 0) := by
    intro u k
    rw [torusTwist_def]
    split_ifs <;> simp_all
  simp only [key]
  rw [prod_pow_eq_pow_sum, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, h.card_filter_torusChoice_eq_zero_and,
    h.card_filter_torusChoice_eq_one_and, mul_comm _ (b : ℕ), mul_comm _ (a : ℕ)]

/-- The parity of the number `c` of nontrivial cycles: if `c (m₁, m₂) = (h₂, −h₁)` with `m₁, m₂`
not both even, then `c ≡ h₁ h₂ + h₁ + h₂` modulo `2`. -/
private theorem even_add_iff_of_mul {c h₁ h₂ : ℕ} {m₁ m₂ : ℤ} (hprim : ¬(Even m₁ ∧ Even m₂))
    (e₁ : (c : ℤ) * m₁ = h₂) (e₂ : (c : ℤ) * m₂ = -h₁) (x : ℕ) :
    Even (x + c) ↔ Even (x + (h₁ * h₂ + h₁ + h₂)) := by
  have E₁ : Even h₁ ↔ Even c ∨ Even m₂ := by
    rw [← Int.even_natCast h₁, ← even_neg, ← e₂, Int.even_mul, Int.even_natCast]
  have E₂ : Even h₂ ↔ Even c ∨ Even m₁ := by
    rw [← Int.even_natCast h₂, ← e₁, Int.even_mul, Int.even_natCast]
  simp only [Nat.even_add, Nat.even_mul, E₁, E₂]
  tauto

/-- **The sign of a torus tiling.** The term of a torus tiling `M` of height change `(h₁, h₂)` in
the Leibniz expansion of `det K_{ab}` has sign `(−1)^{h₁ h₂ + (n₂ + 1 + b) h₁ + (n₁ + 1 + a) h₂}`;
in particular the all-type-3 tiling has sign `+1`. -/
theorem IsTorusTiling.torusTilingSign_eq (h : IsTorusTiling n₁ n₂ M) (a b : Fin 2) :
    torusTilingSign n₁ n₂ a b M =
      (-1) ^ ((heightChange n₁ n₂ M).1 * (heightChange n₁ n₂ M).2 +
        (n₂ + 1 + (b : ℕ)) * (heightChange n₁ n₂ M).1 +
          (n₁ + 1 + (a : ℕ)) * (heightChange n₁ n₂ M).2) := by
  classical
  obtain ⟨c, m₁, m₂, hprim, h1, h2, hsign⟩ := exists_sign_eq h.bijective_torusColumn_torusChoice
  rw [h.card_filter_torusChoice_eq_one] at h1 hsign
  rw [h.card_filter_torusChoice_eq_zero] at h2 hsign
  rw [torusTilingSign_of_bijective a b h.bijective_torusColumn_torusChoice, hsign,
    h.prod_torusTwist_torusChoice, ← pow_add]
  have hn₁ : (n₁ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n₁
  have hn₂ : (n₂ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n₂
  push_cast at h1 h2
  generalize (heightChange n₁ n₂ M).1 = h₁ at h1 h2 ⊢
  generalize (heightChange n₁ n₂ M).2 = h₂ at h1 h2 ⊢
  have e₁ : (c : ℤ) * m₁ = h₂ := mul_right_cancel₀ hn₁ (by linear_combination h1)
  have e₂ : (c : ℤ) * m₂ = -h₁ := mul_right_cancel₀ hn₂ (by linear_combination h2)
  rw [show n₂ * h₁ + n₁ * h₂ + c + ((b : ℕ) * h₁ + (a : ℕ) * h₂) =
      n₂ * h₁ + n₁ * h₂ + ((b : ℕ) * h₁ + (a : ℕ) * h₂) + c by ring,
    neg_one_pow_congr (even_add_iff_of_mul hprim e₁ e₂ _)]
  congr 1
  ring

end TorusTiling

end TauCeti
