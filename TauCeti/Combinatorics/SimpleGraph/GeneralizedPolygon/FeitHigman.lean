/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Niven
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.DistanceRegular

/-!
# The Feit–Higman theorem

A finite generalized `m`-gon of order `(s, t)` with `s, t > 1` has `m ∈ {2, 3, 4, 6, 8}`. Moreover
`st` is a square when `m = 6`, and `2st` is a square when `m = 8`.

The proof computes eigenvalue multiplicities and uses that they are integers. Let `d ≥ 2`. The point
graph of a generalized `2d`-gon of order `(s, t)` is distance-regular of diameter `d` with
`b_0 = s (t + 1)`, `b_i = st` and `c_i = 1` for `0 < i < d`, and `c_d = t + 1`. A generalized
`d`-gon of order `(t, t)` is itself distance-regular of diameter `d`, with the same intersection
numbers for `s = 1`. So one computation covers both parities of `m`.

* Put `q = √(st)`, and let `sin (dα) = 0` with `sin α ≠ 0`. The intersection matrix has the
  eigenvector `w_i = q⁻ⁱ (cos iα + B sin iα)` for the eigenvalue `θ = s - 1 + 2 q cos α`, for a
  suitable constant `B`. Biggs's formula then gives the multiplicity of `θ`
  (`SimpleGraph.IsDistanceRegular.count_adjSpectrum_of_intersectionB_eq_of_intersectionC_eq`):
  `2 n s t (t + 1) sin² α / (d (1 + st - 2 q cos α) (s + t + 2 q cos α))`.
* The multiplicities for `α` and `π - α` are nonzero integers. Adding and subtracting the two
  equations shows that `sin² α` is rational, and that `q cos α` is rational when `s > 1`.
* For `α = π / d` this makes `cos (2π / d)` rational, so `d ∈ {2, 3, 4, 6}` by Niven's theorem.
* For odd `m` one has `s = t`, and the computation applies to the polygon itself, with `d = m`. This
  leaves `m = 3`.
* For `m = 2d` it applies to the point graph. The rationality of `q cos (π / d)` makes `st`, `2st`
  or `3st` a square for `d = 3, 4, 6`. For `d = 6` that of `q cos (π / 3)` also makes `st` a square,
  which is a contradiction.

## Main results

* `SimpleGraph.IsDistanceRegular.count_adjSpectrum_of_intersectionB_eq_of_intersectionC_eq`: the
  multiplicities of the eigenvalues `s - 1 + 2 √(st) cos α` for the intersection numbers above.
* `SimpleGraph.IsGeneralizedPolygon.mem_of_isRegularOfDegree`: a regular generalized `m`-gon of
  degree at least `3` has `m ∈ {2, 3, 4, 6}`.
* `SimpleGraph.IsGeneralizedPolygon.feit_higman`: the **Feit–Higman theorem**.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 12.9.2, p. 182.
* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Theorem 6.5.1, p. 201.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 5.6.8, p. 87.
-/

public section

open Finset Matrix Real TauCeti

namespace SimpleGraph

/-! ### Multiplicities -/

/-- The denominator of the multiplicity formula, written as a sum of squares. -/
private lemma mul_denominator_eq {s t : ℕ} {q : ℝ} (hq : q ^ 2 = s * t) (α : ℝ) :
    (s : ℝ) * ((1 + s * t - 2 * q * cos α) * (s + t + 2 * q * cos α)) =
      (s * (t + 1) * sin α) ^ 2 + (q * (s - 1) + s * (t - 1) * cos α) ^ 2 := by
  linear_combination (-4 * s * cos α ^ 2 - (s - 1) ^ 2) * hq -
    (s * (t + 1)) ^ 2 * sin_sq_add_cos_sq α

namespace IsDistanceRegular

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section IntersectionNumbers

variable (hG : G.IsDistanceRegular) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hd : 2 ≤ G.diam)
  (hb0 : G.intersectionB 0 = s * (t + 1))
  (hb : ∀ i, 0 < i → i < G.diam → G.intersectionB i = s * t)
  (hc : ∀ i, 0 < i → i < G.diam → G.intersectionC i = 1)
  (hcd : G.intersectionC G.diam = t + 1)
include hG hb0 hb hc hcd

include hs in
/-- An eigenvector of the intersection matrix: `T w = θ w` for `θ = s - 1 + 2 q cos α` and
`w_i = q⁻ⁱ (cos iα + B sin iα)`, where `q² = st`, `sin (dα) = 0` and
`s (t + 1) B sin α = q (s - 1) + s (t - 1) cos α`. -/
private lemma intersectionMatrix_mulVec_eq_smul {q α B : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = s * t)
    (hα : sin (G.diam * α) = 0)
    (hB : s * (t + 1) * (B * sin α) = q * (s - 1) + s * (t - 1) * cos α) :
    G.intersectionMatrix ℝ *ᵥ
        (fun i : Fin (G.diam + 1) ↦ q⁻¹ ^ (i : ℕ) * (cos (i * α) + B * sin (i * α))) =
      (s - 1 + 2 * q * cos α) •
        fun i : Fin (G.diam + 1) ↦ q⁻¹ ^ (i : ℕ) * (cos (i * α) + B * sin (i * α)) := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have hqr : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0
  have habc {i : ℕ} (hi : i ≤ G.diam) : (G.intersectionA i : ℝ) + G.intersectionB i +
      G.intersectionC i = s * (t + 1) := by
    exact_mod_cast hb0 ▸ hG.intersectionA_add_intersectionB_add_intersectionC hi
  have hbd := intersectionB_eq_zero hG.ediam_ne_top le_rfl
  have h := jacobiMatrix_mulVec_eq_smul_sub_single (fun k ↦ (G.intersectionB k : ℝ))
    (fun k ↦ (G.intersectionA k : ℝ)) (fun k ↦ (G.intersectionC k : ℝ))
    (w := fun i ↦ q⁻¹ ^ i * (cos (i * α) + B * sin (i * α)))
    (x := s - 1 + 2 * q * cos α) (n := G.diam) ?_ fun m hm ↦ ?_
  · rw [intersectionMatrix_eq_jacobiMatrix, h, hbd]
    simp
  · -- the row of `0`
    have ha := habc G.diam.zero_le
    rw [hb0, hG.connected.preconnected.intersectionC_zero] at ha
    simp only [hb0]
    push_cast at ha ⊢
    simp only [pow_zero, zero_mul, cos_zero, sin_zero, pow_one, one_mul]
    linear_combination -q⁻¹ * hB - ha - (s - 1 + 2 * q * cos α) * hqr + 2 * cos α * q⁻¹ * hq
  · have hm1 : m + 1 ≤ G.diam := hm
    have ha := habc hm1
    have e0 : (m : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
    have e2 : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    simp only [e0, e2, cos_add, sin_add, cos_sub, sin_sub, pow_succ]
    generalize q⁻¹ ^ m = p
    rcases hm1.lt_or_eq with hm' | hm'
    · -- the row of `0 < m + 1 < d`: `v_(m+2) + v_m = 2 cos α v_(m+1)`
      rw [hb _ m.succ_pos hm', hc _ m.succ_pos hm'] at ha ⊢
      generalize ((m + 1 : ℕ) : ℝ) * α = x
      have hr : s * t * q⁻¹ ^ 2 = 1 := by rw [← hq, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      push_cast at ha ⊢
      linear_combination 2 * cos α * p * (cos x + B * sin x) * hqr
        - p * (cos x * cos α - sin x * sin α + B * (sin x * cos α + cos x * sin α)) * hr
        - p * q⁻¹ * (cos x + B * sin x) * ha
    · -- the row of `m + 1 = d`, where `sin (dα) = 0`
      rw [hm', hbd, hcd] at ha ⊢
      rw [hα]
      push_cast at ha ⊢
      refine mul_left_cancel₀ hs' ?_
      linear_combination p * cos (G.diam * α) * (q⁻¹ * (-s * ha + q * hB + (s - 1) * hq) +
        s * (t + 1) * (cos α - B * sin α) * hqr)

include hs ht hd in
/-- The sphere sizes `k_i = s (t + 1) (st)ⁱ⁻¹` for `0 < i < d` and `k_d = s (st)ᵈ⁻¹`, scaled by
`(st)⁻ⁱ`. -/
private lemma sphereCount_mul_inv_pow {i : ℕ} (hi : 0 < i) (hid : i ≤ G.diam) :
    (G.sphereCount i : ℝ) * ((s * t : ℝ)⁻¹) ^ i =
      if i < G.diam then (t + 1 : ℝ) / t else 1 / t := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [ite_eq_left (by omega), hG.sphereCount_one, hb0]
    push_cast
    field_simp
  | succ i hi ih =>
    specialize ih (by omega)
    rw [ite_eq_left (by omega)] at ih
    have h : (G.sphereCount (i + 1) : ℝ) * G.intersectionC (i + 1) = G.sphereCount i * (s * t) := by
      exact_mod_cast hb i hi (by omega) ▸ hG.sphereCount_succ_mul_intersectionC i
    have h' : (G.sphereCount (i + 1) : ℝ) * ((s * t : ℝ)⁻¹) ^ (i + 1) *
        G.intersectionC (i + 1) = (t + 1) / t := by
      rw [← ih, pow_succ, mul_right_comm, h]
      field_simp
    split_ifs with hid'
    · rwa [hc _ i.succ_pos hid', Nat.cast_one, mul_one] at h'
    · rw [show i + 1 = G.diam by omega] at h' ⊢
      rw [hcd, ← eq_div_iff (by positivity)] at h'
      rw [h']
      push_cast
      field_simp

include hs ht hd in
/-- The sum `∑_i k_i w_i²` for `w_i = q⁻ⁱ (cos iα + B sin iα)`. -/
private lemma sum_sphereCount_mul_sq {q α : ℝ} (B : ℝ) (hq : q ^ 2 = s * t)
    (hα : sin (G.diam * α) = 0) (hα' : sin α ≠ 0) :
    ∑ i : Fin (G.diam + 1), (G.sphereCount i : ℝ) *
        (q⁻¹ ^ (i : ℕ) * (cos (i * α) + B * sin (i * α))) ^ 2 =
      (t + 1) / t * (G.diam * (1 + B ^ 2) / 2) := by
  have hk {i : ℕ} (hi : 0 < i) (hid : i ≤ G.diam) (x : ℝ) :
      (G.sphereCount i : ℝ) * (q⁻¹ ^ i * x) ^ 2 =
        (if i < G.diam then (t + 1 : ℝ) / t else 1 / t) * x ^ 2 := by
    rw [← hG.sphereCount_mul_inv_pow hs ht hd hb0 hb hc hcd hi hid, ← hq]
    ring
  have hterm (i : ℕ) (hi : i ∈ range G.diam) : (G.sphereCount i : ℝ) *
      (q⁻¹ ^ i * (cos (i * α) + B * sin (i * α))) ^ 2 =
        (t + 1) / t * (cos (i * α) + B * sin (i * α)) ^ 2 - if i = 0 then 1 / (t : ℝ) else 0 := by
    rcases i.eq_zero_or_pos with rfl | h0
    · simp only [hG.sphereCount_zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_mul, cos_zero,
        sin_zero, mul_zero, add_zero, pow_zero, one_pow, mul_one]
      field_simp
      ring
    · rw [hk h0 (mem_range.1 hi).le, ite_eq_left (mem_range.1 hi), ite_eq_right h0.ne', sub_zero]
  have hcos : cos (G.diam * α) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (G.diam * α)
    rwa [hα, zero_pow two_ne_zero, zero_add] at this
  have hsum := sum_range_sq_mul_cos_add_mul_sin hα' 1 B hα
  simp only [one_mul, one_pow] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (G.sphereCount i : ℝ) *
      (q⁻¹ ^ i * (cos (i * α) + B * sin (i * α))) ^ 2), sum_range_succ, sum_congr rfl hterm,
    sum_sub_distrib, ← mul_sum, hsum, sum_ite_eq',
    ite_eq_left (mem_range.2 (by omega)), hk (by omega) le_rfl, ite_eq_right (lt_irrefl _), hα,
    mul_zero, add_zero, hcos]
  ring

/-- **The eigenvalue multiplicities of a generalized polygon.** Let `G` be a distance-regular graph
of diameter `d` with `b_0 = s (t + 1)`, `b_i = st` and `c_i = 1` for `0 < i < d`, and
`c_d = t + 1`, such as the point graph of a generalized `2d`-gon of order `(s, t)`, or, with
`s = 1`, a generalized `d`-gon of order `(t, t)`. If `sin (dα) = 0` and `sin α ≠ 0`, then
`s - 1 + 2 √(st) cos α` is an adjacency eigenvalue of `G` with the multiplicity given here. -/
theorem count_adjSpectrum_of_intersectionB_eq_of_intersectionC_eq [DecidableEq V] {α : ℝ}
    (hα : sin (G.diam * α) = 0) (hα' : sin α ≠ 0) :
    (G.adjSpectrum.count (s - 1 + 2 * √(s * t) * cos α) : ℝ) =
      2 * Fintype.card V * (s * t * (t + 1)) * sin α ^ 2 /
        (G.diam * ((1 + s * t - 2 * √(s * t) * cos α) * (s + t + 2 * √(s * t) * cos α))) := by
  -- `c_d ≠ 0` and `sin (dα) = 0 ≠ sin α` force `d ≥ 2`, and then `b_1 = st` is positive
  have hd : 2 ≤ G.diam := by
    by_contra! hd
    obtain hd | hd : G.diam = 0 ∨ G.diam = 1 := by omega
    · rw [hd, hG.connected.preconnected.intersectionC_zero] at hcd
      omega
    · exact hα' (by simpa [hd] using hα)
  have hst : 0 < s * t := hb 1 one_pos hd ▸ intersectionB_pos hd
  have hs : 0 < s := Nat.pos_of_mul_pos_right hst
  have ht : 0 < t := Nat.pos_of_mul_pos_left hst
  have hq : √(s * t : ℝ) ^ 2 = s * t := sq_sqrt (by positivity)
  have hq0 : √(s * t : ℝ) ≠ 0 := by positivity
  set q := √(s * t : ℝ)
  have hN := mul_denominator_eq hq α
  set P := (1 + s * t - 2 * q * cos α) * (s + t + 2 * q * cos α)
  set B := (q * (s - 1) + s * (t - 1) * cos α) / (s * (t + 1) * sin α) with hB
  have hB' : s * (t + 1) * (B * sin α) = q * (s - 1) + s * (t - 1) * cos α := by
    rw [hB]; field_simp
  have hP : 1 + B ^ 2 = P / (s * (t + 1) ^ 2 * sin α ^ 2) := by
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hs.ne' : (s : ℝ) ≠ 0) ?_
    rw [hN, ← hB']
    ring
  rw [hG.count_adjSpectrum (hG.intersectionMatrix_mulVec_eq_smul hs hb0 hb hc hcd hq0 hq hα hB')
    (by simp), hG.sum_sphereCount_mul_sq hs ht hd hb0 hb hc hcd B hq hα hα', hP]
  have hP0 : P ≠ 0 := by
    refine right_ne_zero_of_mul (a := (s : ℝ)) (hN ▸ ?_)
    positivity
  have : (G.diam : ℝ) ≠ 0 := by positivity
  field_simp

include hs hd in
/-- If `sin (dα) = 0` and `sin α ≠ 0`, then `(1 + st - 2 √(st) cos α) (s + t + 2 √(st) cos α)` is a
rational multiple of `sin² α`, because the multiplicity of `s - 1 + 2 √(st) cos α` is an integer. -/
private lemma exists_rat_denominator_eq (ht : 0 < t) {α : ℝ} (hα : sin (G.diam * α) = 0)
    (hα' : sin α ≠ 0) :
    ∃ r : ℚ, (1 + s * t - 2 * √(s * t) * cos α) * (s + t + 2 * √(s * t) * cos α) =
      r * sin α ^ 2 := by
  classical
  have := hG.connected.nonempty
  have h := hG.count_adjSpectrum_of_intersectionB_eq_of_intersectionC_eq hb0 hb hc hcd hα hα'
  have hN := mul_denominator_eq (sq_sqrt (by positivity : (0 : ℝ) ≤ s * t)) α
  set P := (1 + s * t - 2 * √(s * t) * cos α) * (s + t + 2 * √(s * t) * cos α)
  have hP : P ≠ 0 := by
    refine right_ne_zero_of_mul (a := (s : ℝ)) (hN ▸ ?_)
    positivity
  have hd0 : (G.diam : ℝ) ≠ 0 := by positivity
  set M := G.adjSpectrum.count (s - 1 + 2 * √(s * t) * cos α)
  have hM : (M : ℝ) ≠ 0 := by
    rw [h]
    positivity
  refine ⟨2 * Fintype.card V * (s * t * (t + 1)) / (G.diam * M), ?_⟩
  push_cast
  rw [eq_div_iff (mul_ne_zero hd0 hP)] at h
  field_simp
  linear_combination h

include hs hd in
/-- The multiplicities of `s - 1 ± 2 √(st) cos α` are integers, so `cos 2α` is rational, and so is
`√(st) cos α` when `s > 1`. -/
private lemma exists_rat_cos_two_mul_eq (ht : 1 < t) {α : ℝ} (hα : sin (G.diam * α) = 0)
    (hα' : sin α ≠ 0) :
    (∃ r : ℚ, cos (2 * α) = r) ∧ (1 < s → ∃ r : ℚ, √(s * t) * cos α = r) := by
  have hβ : sin (G.diam * (π - α)) = 0 := by
    rw [mul_sub, sin_nat_mul_pi_sub, hα, mul_zero, neg_zero]
  obtain ⟨r₁, h₁⟩ := hG.exists_rat_denominator_eq hs hd hb0 hb hc hcd (by omega) hα hα'
  obtain ⟨r₂, h₂⟩ := hG.exists_rat_denominator_eq hs hd hb0 hb hc hcd (by omega) hβ
    (by rwa [sin_pi_sub])
  rw [sin_pi_sub, cos_pi_sub] at h₂
  have hq : √(s * t : ℝ) ^ 2 = s * t := sq_sqrt (by positivity)
  have ht1 : (1 : ℝ) < t := by exact_mod_cast ht
  -- the sum of the two equations determines `sin² α`
  have hsum : sin α ^ 2 * (r₁ + r₂ - 8 * (s * t)) =
      2 * (s * (t - 1) ^ 2 + t * (s - 1) ^ 2) := by
    linear_combination -h₁ - h₂ - 8 * cos α ^ 2 * hq - 8 * (s * t) * sin_sq_add_cos_sq α
  have hpos : (0 : ℝ) < s * (t - 1) ^ 2 + t * (s - 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by positivity) (pow_pos (sub_pos.2 ht1) 2)) (by positivity)
  have hr : (r₁ + r₂ - 8 * (s * t) : ℝ) ≠ 0 :=
    right_ne_zero_of_mul (hsum ▸ (mul_pos two_pos hpos).ne')
  obtain ⟨σ, hσ⟩ : ∃ σ : ℚ, sin α ^ 2 = σ :=
    ⟨2 * (s * (t - 1) ^ 2 + t * (s - 1) ^ 2) / (r₁ + r₂ - 8 * (s * t)), by
      push_cast; exact (eq_div_iff hr).2 hsum⟩
  refine ⟨⟨1 - 2 * σ, ?_⟩, fun hs2 ↦ ⟨(r₁ - r₂) * σ / (4 * ((s - 1) * (t - 1))), ?_⟩⟩
  · push_cast
    rw [cos_two_mul, ← hσ]
    linear_combination 2 * sin_sq_add_cos_sq α
  · -- the difference of the two equations determines `√(st) cos α`
    have hs1 : (1 : ℝ) < s := by exact_mod_cast hs2
    push_cast
    rw [eq_div_iff (mul_pos four_pos (mul_pos (sub_pos.2 hs1) (sub_pos.2 ht1))).ne', ← hσ]
    linear_combination h₁ - h₂

include hs hd in
/-- By Niven's theorem, the diameter is `2`, `3`, `4` or `6`, since `cos (2π/d)` is rational. -/
private lemma diam_mem (ht : 1 < t) : G.diam ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  have hd0 : (G.diam : ℝ) ≠ 0 := by positivity
  have hd2 : (2 : ℝ) ≤ G.diam := by exact_mod_cast hd
  obtain ⟨r, hr⟩ := (hG.exists_rat_cos_two_mul_eq hs hd hb0 hb hc hcd ht (α := π / G.diam)
    (by rw [mul_div_cancel₀ _ hd0, sin_pi]) (sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self pi_pos (by linarith))).ne').1
  have h := niven_angle_div_pi_eq (r := 2 / G.diam)
    ⟨r, by rw [← hr]; push_cast; congr 1; ring⟩
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)⟩
  have hd0' : (G.diam : ℚ) ≠ 0 := by exact_mod_cast hd0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  simp only [mem_insert, mem_singleton]
  rcases h with h | h | h | h | h <;> field_simp at h <;> norm_cast at h <;> omega

end IntersectionNumbers

end IsDistanceRegular

/-! ### The Feit–Higman theorem -/

namespace IsGeneralizedPolygon

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}

/-- A regular generalized `m`-gon of degree at least `3`, that is, one of order `(s, s)` with
`s > 1`, has `m ∈ {2, 3, 4, 6}`. -/
theorem mem_of_isRegularOfDegree (hP : G.IsGeneralizedPolygon m) {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hk : 3 ≤ k) : m ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  have hd := hP.diam_eq
  have hm := hP.two_le
  rw [← hd]
  refine (hP.isDistanceRegular hG).diam_mem (s := 1) (t := k - 1) one_pos (by omega) ?_ ?_ ?_ ?_
    (by omega)
  · rw [hP.intersectionB_eq_ite hG, ite_eq_left rfl]
    omega
  · intro i h0 hi
    rw [hP.intersectionB_eq_ite hG, ite_eq_right h0.ne', ite_eq_left (hd ▸ hi), one_mul]
  · intro i h0 hi
    rw [hP.intersectionC_eq_ite hG (by omega), ite_eq_right h0.ne', ite_eq_left (hd ▸ hi)]
  · rw [hd, hP.intersectionC_eq_ite hG le_rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-- For a generalized `2d`-gon, `d ≥ 2`, of order `(s, t)` with `s, t > 1`, one has
`d ∈ {2, 3, 4, 6}`, and `n s t` is a square whenever `sin (dα) = 0`, `sin α ≠ 0` and
`4 cos² α = n` for a natural number `n`. -/
private lemma mem_and_isSquare (hP : G.IsGeneralizedPolygon m) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 < s) (ht : 1 < t) {d : ℕ} (hd : 2 ≤ d) (hm : m = 2 * d) :
    d ∈ ({2, 3, 4, 6} : Finset ℕ) ∧
      ∀ (α : ℝ) (n : ℕ), sin (d * α) = 0 → sin α ≠ 0 → 4 * cos α ^ 2 = n →
        IsSquare (n * (s * t)) := by
  have hdr := hP.isDistanceRegular_pointGraph_of_hasOrder hc false
  have hdiam : (G.pointGraph c false).diam = d := by rw [hP.diam_pointGraph]; omega
  have hb0 : (G.pointGraph c false).intersectionB 0 = s * (t + 1) := by
    rw [hP.intersectionB_pointGraph (by omega) hc, ite_eq_left rfl]
  have hb (i : ℕ) (h0 : 0 < i) (hi : i < (G.pointGraph c false).diam) :
      (G.pointGraph c false).intersectionB i = s * t := by
    rw [hP.intersectionB_pointGraph (by omega) hc, ite_eq_right h0.ne', ite_eq_left (by omega)]
  have hc' (i : ℕ) (h0 : 0 < i) (hi : i < (G.pointGraph c false).diam) :
      (G.pointGraph c false).intersectionC i = 1 := by
    rw [hP.intersectionC_pointGraph (by omega) hc (by omega), ite_eq_right h0.ne',
      ite_eq_left (by omega)]
  have hcd : (G.pointGraph c false).intersectionC (G.pointGraph c false).diam = t + 1 := by
    rw [hP.intersectionC_pointGraph (by omega) hc (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  subst hdiam
  refine ⟨hdr.diam_mem (by omega) hd hb0 hb hc' hcd ht, fun α n hα hα' hn ↦ ?_⟩
  obtain ⟨r, hr⟩ :=
    (hdr.exists_rat_cos_two_mul_eq (by omega) hd hb0 hb hc' hcd ht hα hα').2 hs
  refine Rat.isSquare_natCast_iff.1 ⟨2 * r, Rat.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← hr, ← hn]
  linear_combination -4 * cos α ^ 2 * sq_sqrt (by positivity : (0 : ℝ) ≤ s * t)

/-- **The Feit–Higman theorem.** A generalized `m`-gon of order `(s, t)` with `s, t > 1` has
`m ∈ {2, 3, 4, 6, 8}`; for `m = 6` the product `st` is a square, and for `m = 8` the number `2st`
is a square. -/
theorem feit_higman (hP : G.IsGeneralizedPolygon m) {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 1 < s) (ht : 1 < t) :
    m ∈ ({2, 3, 4, 6, 8} : Finset ℕ) ∧ (m = 6 → IsSquare (s * t)) ∧
      (m = 8 → IsSquare (2 * s * t)) := by
  rcases Nat.even_or_odd' m with ⟨d, rfl | rfl⟩
  · -- even `m`: the eigenvalue multiplicities of the point graph are integers
    obtain rfl | hd : d = 1 ∨ 2 ≤ d := by have := hP.two_le; omega
    · simp
    obtain ⟨hmem, hsq⟩ := hP.mem_and_isSquare hc hs ht hd rfl
    have h3 : (d = 3 ∨ d = 6) → IsSquare (s * t) := fun h ↦ by
      refine one_mul (s * t) ▸ hsq (π / 3) 1 ?_ (by simp) (by norm_num)
      obtain rfl | rfl := h
      · rw [Nat.cast_ofNat, mul_div_cancel₀ _ three_ne_zero, sin_pi]
      · rw [← sin_two_pi]
        push_cast
        ring_nf
    have h6 : d ≠ 6 := by
      rintro rfl
      have h := hsq (π / 6) 3 (by rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by simp), sin_pi])
        (by simp) (by rw [cos_pi_div_six, div_pow, sq_sqrt three_pos.le]; norm_num)
      -- both `3st` and `st` are squares, so `3` is a square
      have h' := (Rat.isSquare_natCast_iff.2 h).div (Rat.isSquare_natCast_iff.2 (h3 (.inr rfl)))
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity), Rat.isSquare_natCast_iff] at h'
      exact Nat.prime_three.prime.not_isSquare h'
    refine ⟨?_, fun h ↦ h3 (by omega), fun h ↦ ?_⟩
    · simp only [mem_insert, mem_singleton] at hmem ⊢
      omega
    · obtain rfl : d = 4 := by omega
      rw [mul_assoc]
      exact hsq (π / 4) 2 (by rw [Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero, sin_pi])
        (by simp) (by rw [cos_pi_div_four, div_pow, sq_sqrt two_pos.le]; norm_num)
  · -- odd `m`: then `s = t`, and `G` itself is distance-regular
    obtain rfl := hP.eq_of_hasOrder_of_odd hc (odd_two_mul_add_one d)
    have hmem := hP.mem_of_isRegularOfDegree hc.isRegularOfDegree (by omega)
    simp only [mem_insert, mem_singleton] at hmem ⊢
    omega

end IsGeneralizedPolygon

end SimpleGraph
