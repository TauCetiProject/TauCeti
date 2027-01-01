/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Dynamics.OrderedSimplex.Word

import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.On
import TauCeti.Analysis.Convex.Cone.HilbertProjectiveDist
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Uniform contraction of the accelerated branches

Let `n = d + 2`. A single accelerated branch `F_a` of the ordered simplex `Δ = Δ_n` need not
contract the norm of `ℝ^d`, but long compositions do: the word maps `F_u` satisfy
`‖F_u x - F_u y‖ ≤ 8 (d + 1)² ρ^m ‖x - y‖` on `Δ` with `ρ = (40 d + 39) / (40 d + 41) < 1`, for
every word `u` of length `m`, whatever the acceleration exponents of its letters. The same bound
holds for the derivative of `F_u` within `Δ`. So the images of `Δ` under words of length `m` shrink
exponentially. Hence the compositions `F_{a₁} ∘ ⋯ ∘ F_{a_m}`, in which every new map is applied
first, converge as `m → ∞`; the chronological ones `F_{a_m} ∘ ⋯ ∘ F_{a₁}` need not. Composition with
`F_u` is a contraction up to lower order terms on `C¹` functions, which is what the spectral gap of
the transfer operators of the branches rests on.

The bound comes from Hilbert's projective metric. The branches are the projective action of the
linear maps `γ_a`, and Birkhoff's theorem contracts the Hilbert metric of a cone under a linear map
whose image of the cone has finite diameter. The ordered cone itself does not work: for `n ≥ 4` its
images under the `γ_a` contain both boundary and interior points, which are at infinite Hilbert
distance. But every `γ_a` also preserves the larger cone of vectors `y`, with
`y₁ + ⋯ + y_{n-1} = y_n`, such that

* `4 (d + 1) yᵢ ≥ -y_n` for `i ≤ n - 1`, and
* `yᵢ ≤ (3 / 4) y_n` for `i ≤ n - 2`,

and maps it well inside itself, uniformly in `a`, so that one letter contracts its Hilbert metric
by the factor `ρ`. On the simplex `Δ`, whose lift lies well inside this larger cone, the Hilbert
metric is comparable with the norm.

## Main results

* `TauCeti.lipschitzOnWith_wordMap`: the word map `F_u` is Lipschitz on `Δ` with constant
  `8 (d + 1)² ρ^|u|`.
* `TauCeti.norm_fderivWithin_wordMap_le`: the derivative of `F_u` within `Δ` has norm at most
  `8 (d + 1)² ρ^|u|`.
* `TauCeti.eventual_contraction`: there are `D ≥ 1` and `0 < ρ < 1` with
  `‖D_Δ F_u (x)‖ ≤ D ρ^|u|` for all words `u` and evaluation points `x`.
* `TauCeti.norm_fderivWithin_wordDelay_le_sum`, `TauCeti.norm_fderivWithin_wordDelay_le`: the
  derivative of the delay `T_u` within `Δ` is bounded by a partial geometric sum and, uniformly in
  `u`, by a constant depending only on `d`.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Proposition 45 and Lemma 48, where eventual contraction is
  proved by bounding the derivatives of compositions of two accelerated branches case by case.
* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219--227.
-/

public section

open Set
open scoped NNReal ENNReal

namespace TauCeti

variable {d : ℕ}

/-! ### A larger invariant cone -/

/-- The cone of the vectors `y` of `coneSpan d` with `4 (d + 1) yᵢ + y_n ≥ 0` for `i ≤ n - 1` and
`4 yᵢ ≤ 3 y_n` for `i ≤ n - 2`. It contains the ordered cone. -/
private def wideCone (d : ℕ) : PointedCone ℝ (Fin (d + 2) → ℝ) :=
  PointedCone.ofSubmodule (coneSpan d) ⊓
    ((PointedCone.nonneg ℝ (Fin (d + 1) → ℝ)).comap (LinearMap.pi fun i =>
        (4 * (d + 1) : ℝ) • LinearMap.proj i.castSucc + LinearMap.proj (Fin.last (d + 1))) ⊓
      (PointedCone.nonneg ℝ (Fin d → ℝ)).comap (LinearMap.pi fun i =>
        (3 : ℝ) • LinearMap.proj (Fin.last (d + 1)) -
          (4 : ℝ) • LinearMap.proj i.castSucc.castSucc))

private theorem mem_wideCone_iff {y : Fin (d + 2) → ℝ} :
    y ∈ wideCone d ↔ y ∈ coneSpan d ∧
      (∀ i : Fin (d + 1), 0 ≤ 4 * (d + 1) * y i.castSucc + y (Fin.last (d + 1))) ∧
      ∀ i : Fin d, 0 ≤ 3 * y (Fin.last (d + 1)) - 4 * y i.castSucc.castSucc :=
  Iff.rfl

private theorem last_nonneg_of_mem_wideCone {y : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d) :
    0 ≤ y (Fin.last (d + 1)) := by
  obtain ⟨hs, hl, -⟩ := mem_wideCone_iff.1 hy
  have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hl i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mem_coneSpan_iff.1 hs] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  have : 0 ≤ (5 * ((d : ℝ) + 1)) * y (Fin.last (d + 1)) := by linarith
  exact nonneg_of_mul_nonneg_right this (by positivity)

private theorem last_pos_of_mem_wideCone {y : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d)
    (hy₀ : y ≠ 0) : 0 < y (Fin.last (d + 1)) := by
  refine (last_nonneg_of_mem_wideCone hy).lt_of_ne' fun h₀ => hy₀ ?_
  obtain ⟨hs, hl, -⟩ := mem_wideCone_iff.1 hy
  have hnn : ∀ i : Fin (d + 1), 0 ≤ y i.castSucc := fun i => by
    have := hl i
    rw [h₀, add_zero] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1
    ((mem_coneSpan_iff.1 hs).trans h₀)
  ext i
  induction i using Fin.lastCases with
  | last => exact h₀
  | cast i => exact hz i (Finset.mem_univ i)

private theorem salient_wideCone (d : ℕ) :
    (wideCone d : ConvexCone ℝ (Fin (d + 2) → ℝ)).Salient := by
  intro y hy hy₀ hy'
  have h₁ := last_pos_of_mem_wideCone hy hy₀
  have h₂ := last_nonneg_of_mem_wideCone hy'
  rw [Pi.neg_apply] at h₂
  linarith

/-- On the larger cone, any partial sum of the coordinates `y₁, …, y_{n-1}` is at least
`-y_n / 4`. -/
private theorem neg_last_div_four_le_sum {y : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d)
    (t : Finset (Fin (d + 1))) : -(y (Fin.last (d + 1)) / 4) ≤ ∑ k ∈ t, y k.castSucc := by
  have h := Finset.sum_nonneg fun k (_ : k ∈ t) => (mem_wideCone_iff.1 hy).2.1 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (t.card : ℝ) ≤ d + 1 := by
    have := t.card_le_univ
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h' := mul_le_mul_of_nonneg_right hcard (last_nonneg_of_mem_wideCone hy)
  have : 0 ≤ ((d : ℝ) + 1) * (4 * ∑ k ∈ t, y k.castSucc + y (Fin.last (d + 1))) := by linarith
  linarith [nonneg_of_mul_nonneg_right this (by positivity)]

/-- The defining functionals of the larger cone are at most `8 (d + 1) y_n` on it. -/
private theorem functional_le_of_mem_wideCone {y : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d) :
    (∀ i : Fin (d + 1),
      4 * (d + 1) * y i.castSucc + y (Fin.last (d + 1)) ≤ 8 * (d + 1) * y (Fin.last (d + 1))) ∧
    ∀ i : Fin d, 3 * y (Fin.last (d + 1)) - 4 * y i.castSucc.castSucc ≤
      8 * (d + 1) * y (Fin.last (d + 1)) := by
  have hn := last_nonneg_of_mem_wideCone hy
  have hdn : 0 ≤ d * y (Fin.last (d + 1)) := by positivity
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := neg_last_div_four_le_sum hy (Finset.univ.erase i)
    have hsum := Finset.add_sum_erase _ (fun k : Fin (d + 1) => y k.castSucc) (Finset.mem_univ i)
    rw [mem_coneSpan_iff.1 (mem_wideCone_iff.1 hy).1] at hsum
    have hi : y i.castSucc ≤ 5 / 4 * y (Fin.last (d + 1)) := by linarith
    have := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℝ) ≤ 4 * (d + 1))
    linarith
  · have h := neg_last_div_four_le_sum hy {i.castSucc}
    rw [Finset.sum_singleton] at h
    linarith

/-! ### One letter -/

/-- On the larger cone an accelerated move enlarges the last coordinate `y_n` to at least
`(5 / 4) y_n`, and to at least `2 y_n - y_j`. -/
private theorem last_le_accelMove_last (a : ℕ × Fin d) {y : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) :
    5 / 4 * y (Fin.last (d + 1)) ≤ accelMove a y (Fin.last (d + 1)) ∧
      2 * y (Fin.last (d + 1)) - y a.2.castSucc.castSucc ≤
        accelMove a y (Fin.last (d + 1)) := by
  obtain ⟨hs, -, hu⟩ := mem_wideCone_iff.1 hy
  have hn := last_nonneg_of_mem_wideCone hy
  have hj := hu a.2
  have hA : 0 ≤ (a.1 : ℝ) * (y (Fin.last (d + 1)) - y a.2.castSucc.castSucc) :=
    mul_nonneg a.1.cast_nonneg (by linarith)
  rw [accelMove_apply_last a hs]
  constructor <;> linarith

/-- An accelerated move maps the larger cone well inside itself: on the image each defining
functional is at least a fifth of the last coordinate. -/
private theorem last_div_five_le_functional_accelMove (a : ℕ × Fin d) {y : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) :
    (∀ i : Fin (d + 1), accelMove a y (Fin.last (d + 1)) / 5 ≤
      4 * (d + 1) * accelMove a y i.castSucc + accelMove a y (Fin.last (d + 1))) ∧
    ∀ i : Fin d, accelMove a y (Fin.last (d + 1)) / 5 ≤
      3 * accelMove a y (Fin.last (d + 1)) - 4 * accelMove a y i.castSucc.castSucc := by
  obtain ⟨hs, hl, hu⟩ := mem_wideCone_iff.1 hy
  have hn := last_nonneg_of_mem_wideCone hy
  obtain ⟨hq, hq'⟩ := last_le_accelMove_last a hy
  refine ⟨fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      -- the coordinate `y_n + A (y_n - y_j)` is nonnegative
      have hj := hu a.2
      have : 0 ≤ accelMove a y (Fin.last d).castSucc := by
        rw [accelMove_apply_penultimate a hs]
        exact add_nonneg hn (mul_nonneg a.1.cast_nonneg (by linarith))
      have : 0 ≤ 4 * ((d : ℝ) + 1) * accelMove a y (Fin.last d).castSucc := by positivity
      linarith
    | cast i =>
      rw [accelMove_apply_castSucc_castSucc]
      linarith [hl (a.2.castSucc.succAbove i)]
  · -- `y_i ≤ y_n - y_j + y_n / 4`, since the other coordinates sum to at least `-y_n / 4`
    rw [accelMove_apply_castSucc_castSucc]
    set k := a.2.castSucc.succAbove i
    have hkj : k ∈ Finset.univ.erase a.2.castSucc :=
      Finset.mem_erase.2 ⟨Fin.succAbove_ne _ _, Finset.mem_univ k⟩
    have h₁ := Finset.add_sum_erase _ (fun k : Fin (d + 1) => y k.castSucc)
      (Finset.mem_univ a.2.castSucc)
    have h₂ := Finset.add_sum_erase _ (fun k : Fin (d + 1) => y k.castSucc) hkj
    have h₃ := neg_last_div_four_le_sum hy ((Finset.univ.erase a.2.castSucc).erase k)
    have h₄ := neg_last_div_four_le_sum hy {a.2.castSucc}
    rw [Finset.sum_singleton] at h₄
    rw [mem_coneSpan_iff.1 hs] at h₁
    linarith

private theorem accelMove_mem_wideCone (a : ℕ × Fin d) {y : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) : accelMove a y ∈ wideCone d := by
  obtain ⟨h₁, h₂⟩ := last_div_five_le_functional_accelMove a hy
  have hn := last_nonneg_of_mem_wideCone hy
  have hq := (last_le_accelMove_last a hy).1
  have hq₀ : 0 ≤ accelMove a y (Fin.last (d + 1)) / 5 := by linarith
  exact mem_wideCone_iff.2
    ⟨accelMove_mem_coneSpan a y, fun i => hq₀.trans (h₁ i), fun i => hq₀.trans (h₂ i)⟩

private theorem accelMove_last_pos (a : ℕ × Fin d) {y : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d)
    (hy₀ : y ≠ 0) : 0 < accelMove a y (Fin.last (d + 1)) := by
  linarith [(last_le_accelMove_last a hy).1, last_pos_of_mem_wideCone hy hy₀]

/-- The images `z ≠ 0`, `z'` of two vectors of the larger cone under one accelerated move are
comparable in its order: `z' ≤ r • z` for `r = 40 (d + 1) z'_n / z_n`. -/
private theorem smul_accelMove_sub_accelMove_mem (a : ℕ × Fin d) {y y' : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) (hy' : y' ∈ wideCone d) (hy₀ : y ≠ 0) :
    (40 * (d + 1) * accelMove a y' (Fin.last (d + 1)) / accelMove a y (Fin.last (d + 1))) •
      accelMove a y - accelMove a y' ∈ wideCone d := by
  have hz := accelMove_last_pos a hy hy₀
  have hz' := last_nonneg_of_mem_wideCone (accelMove_mem_wideCone a hy')
  obtain ⟨hl, hu⟩ := last_div_five_le_functional_accelMove a hy
  obtain ⟨hl', hu'⟩ := functional_le_of_mem_wideCone (accelMove_mem_wideCone a hy')
  set z := accelMove a y
  set z' := accelMove a y'
  set r := 40 * ((d : ℝ) + 1) * z' (Fin.last (d + 1)) / z (Fin.last (d + 1)) with hr
  have hr₀ : 0 ≤ r := by positivity
  have hrz : r * (z (Fin.last (d + 1)) / 5) = 8 * (d + 1) * z' (Fin.last (d + 1)) := by
    rw [hr]
    field_simp
    ring
  refine mem_wideCone_iff.2 ⟨sub_mem ((coneSpan d).smul_mem r (accelMove_mem_coneSpan a y))
    (accelMove_mem_coneSpan a y'), fun i => ?_, fun i => ?_⟩
  · have := mul_le_mul_of_nonneg_left (hl i) hr₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hl' i]
  · have := mul_le_mul_of_nonneg_left (hu i) hr₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hu' i]

/-- The image of the nonzero vectors of the larger cone under an accelerated move has Hilbert
diameter at most `2 log (40 (d + 1))`. -/
private theorem hilbertProjectiveDist_accelMove_le_log (a : ℕ × Fin d) {y y' : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) (hy' : y' ∈ wideCone d) (hy₀ : y ≠ 0) (hy₀' : y' ≠ 0) :
    (wideCone d).hilbertProjectiveDist (accelMove a y) (accelMove a y') ≤
      ENNReal.ofReal (2 * Real.log (40 * (d + 1))) := by
  have hz := accelMove_last_pos a hy hy₀
  have hz' := accelMove_last_pos a hy' hy₀'
  have h := smul_accelMove_sub_accelMove_mem a hy hy' hy₀
  have h' := smul_accelMove_sub_accelMove_mem a hy' hy hy₀'
  set z := accelMove a y
  set z' := accelMove a y'
  set r := 40 * ((d : ℝ) + 1) * z' (Fin.last (d + 1)) / z (Fin.last (d + 1)) with hr
  set r' := 40 * ((d : ℝ) + 1) * z (Fin.last (d + 1)) / z' (Fin.last (d + 1)) with hr'
  have hr₀' : 0 < r' := by positivity
  have hrr : r * r' = (40 * ((d : ℝ) + 1)) ^ 2 := by
    rw [hr, hr']
    field_simp
  refine (PointedCone.hilbertProjectiveDist_le (inv_pos.2 hr₀') ?_ ?_ h).trans_eq ?_
  · rw [inv_le_iff_one_le_mul₀ hr₀', hrr]
    nlinarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  · convert (wideCone d).smul_mem (inv_nonneg.2 hr₀'.le) h' using 1
    rw [smul_sub, inv_smul_smul₀ hr₀'.ne']
  · rw [div_inv_eq_mul, hrr, Real.log_pow]
    norm_num

/-- Birkhoff's contraction factor `tanh (Δ / 4)` for the diameter `Δ = 2 log (40 (d + 1))`. -/
private theorem tanh_two_mul_log_div_four (d : ℕ) :
    Real.tanh (2 * Real.log (40 * (d + 1)) / 4) = (40 * d + 39) / (40 * d + 41) := by
  have hR : (0 : ℝ) < 40 * (d + 1) := by positivity
  have h : 2 * Real.log (40 * ((d : ℝ) + 1)) / 4 = Real.log (40 * (d + 1)) / 2 := by ring
  rw [h, Real.tanh_half, Real.exp_log hR]
  congr 1 <;> ring

/-- **One letter contracts** Hilbert's projective metric of nonzero vectors of the larger cone by
the factor `(40 d + 39) / (40 d + 41)`, whatever its acceleration exponent. -/
private theorem hilbertProjectiveDist_accelMove_le (a : ℕ × Fin d) {y y' : Fin (d + 2) → ℝ}
    (hy : y ∈ wideCone d) (hy' : y' ∈ wideCone d) (hy₀ : y ≠ 0) (hy₀' : y' ≠ 0) :
    (wideCone d).hilbertProjectiveDist (accelMove a y) (accelMove a y') ≤
      ENNReal.ofReal ((40 * d + 39) / (40 * d + 41)) *
        (wideCone d).hilbertProjectiveDist y y' := by
  rw [← tanh_two_mul_log_div_four]
  exact PointedCone.hilbertProjectiveDist_map_le (salient_wideCone d) (accelMove a)
    (fun _ h => accelMove_mem_wideCone a h)
    (fun _ h _ h' h₀ h₀' => hilbertProjectiveDist_accelMove_le_log a h h' h₀ h₀') hy hy' hy₀ hy₀'

/-- A word of length `m` contracts Hilbert's projective metric of nonzero vectors of the larger cone
by the factor
`((40 d + 39) / (40 d + 41)) ^ m`. -/
private theorem hilbertProjectiveDist_wordMove_le (u : List (ℕ × Fin d))
    {y y' : Fin (d + 2) → ℝ} (hy : y ∈ wideCone d) (hy' : y' ∈ wideCone d) (hy₀ : y ≠ 0)
    (hy₀' : y' ≠ 0) :
    (wideCone d).hilbertProjectiveDist (wordMove u y) (wordMove u y') ≤
      ENNReal.ofReal ((40 * d + 39) / (40 * d + 41)) ^ u.length *
        (wideCone d).hilbertProjectiveDist y y' := by
  induction u generalizing y y' with
  | nil => simp
  | cons a u ih =>
    have hne {z : Fin (d + 2) → ℝ} (hz : z ∈ wideCone d) (hz₀ : z ≠ 0) : accelMove a z ≠ 0 :=
      fun h => (accelMove_last_pos a hz hz₀).ne' (by rw [h, Pi.zero_apply])
    rw [wordMove_cons_apply, wordMove_cons_apply, List.length_cons, pow_succ, mul_assoc]
    exact (ih (accelMove_mem_wideCone a hy) (accelMove_mem_wideCone a hy') (hne hy hy₀)
      (hne hy' hy₀')).trans (by gcongr; exact hilbertProjectiveDist_accelMove_le a hy hy' hy₀ hy₀')

/-! ### Comparison of the Hilbert metric with the norm on the simplex -/

/-- On the lift of the ordered simplex the defining functionals of the larger cone are at least
`1`. -/
private theorem one_le_functional_simplexLift {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) :
    (∀ i : Fin (d + 1), 1 ≤ 4 * (d + 1) * simplexPoint x i + 1) ∧
      ∀ i : Fin d, 1 ≤ 3 - 4 * x i := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (mem_orderedSimplex_iff_simplexPoint.1 hx).1 i
    have : 0 ≤ 4 * ((d : ℝ) + 1) * simplexPoint x i := by positivity
    linarith
  · linarith [le_one_half_of_mem_orderedSimplex hx i]

private theorem simplexLift_mem_wideCone {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) :
    simplexLift x ∈ wideCone d := by
  obtain ⟨h₁, h₂⟩ := one_le_functional_simplexLift hx
  refine mem_wideCone_iff.2 ⟨orderedCone_subset_coneSpan d (simplexLift_mem_orderedCone hx),
    fun i => ?_, fun i => ?_⟩
  · rw [simplexLift_castSucc, simplexLift_last]
    linarith [h₁ i]
  · rw [simplexLift_castSucc, simplexLift_last, simplexPoint_castSucc]
    linarith [h₂ i]

/-- On the ordered simplex the distance is at most the Hilbert distance of the lifts. -/
private theorem edist_le_hilbertProjectiveDist {x x' : Fin d → ℝ} (hx : x ∈ orderedSimplex d)
    (hx' : x' ∈ orderedSimplex d) :
    edist x x' ≤ (wideCone d).hilbertProjectiveDist (simplexLift x) (simplexLift x') := by
  refine PointedCone.le_hilbertProjectiveDist_iff.2 fun a b ha hab h₁ h₂ => ?_
  have hb := ha.trans_le hab
  have ha₁ := last_nonneg_of_mem_wideCone h₁
  have hb₁ := last_nonneg_of_mem_wideCone h₂
  simp only [Pi.sub_apply, Pi.smul_apply, simplexLift_last, smul_eq_mul, mul_one,
    sub_nonneg] at ha₁ hb₁
  have hla := Real.log_le_sub_one_of_pos ha
  have hlb := Real.one_sub_inv_le_log_of_pos hb
  refine edist_pi_le_iff.2 fun i => ?_
  rw [edist_dist, Real.dist_eq, Real.log_div hb.ne' ha.ne']
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
  have hi₁ := (mem_wideCone_iff.1 h₁).2.1 i.castSucc
  have hi₂ := (mem_wideCone_iff.1 h₂).2.1 i.castSucc
  simp only [Pi.sub_apply, Pi.smul_apply, simplexLift_last, simplexLift_castSucc,
    simplexPoint_castSucc, smul_eq_mul, mul_one] at hi₁ hi₂
  -- with `N = 4 (d + 1)`, `a (N xᵢ + 1) ≤ N x'ᵢ + 1 ≤ b (N xᵢ + 1)` and both sides are at most `N`
  set N : ℝ := 4 * (d + 1)
  have hN : 4 ≤ N := by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  have hp {z : Fin d → ℝ} (hz : z ∈ orderedSimplex d) : N * z i + 1 ≤ N := by
    nlinarith [le_one_half_of_mem_orderedSimplex hz i, hN]
  have hu : N * (x i - x' i) ≤ N * (1 - a) := by
    nlinarith [mul_le_mul_of_nonneg_left (hp hx) (sub_nonneg.2 ha₁)]
  have hv : N * (x' i - x i) ≤ N * (1 - b⁻¹) := by
    have h : b⁻¹ * (N * x' i + 1) ≤ N * x i + 1 := by
      rw [inv_mul_le_iff₀ hb]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (hp hx') (sub_nonneg.2 (inv_le_one_of_one_le₀ hb₁))]
  have hN₀ : 0 < N := by linarith
  constructor
  · linarith [le_of_mul_le_mul_left hv hN₀, Real.log_nonpos ha.le ha₁]
  · linarith [le_of_mul_le_mul_left hu hN₀, Real.log_nonneg hb₁]

/-- For points `x`, `x'` of the ordered simplex, `(1 + t) • (w, 1)` dominates `(w', 1)` in the
order of the larger cone, for `t = 4 (d + 1)² dist x x'`. -/
private theorem smul_simplexLift_sub_simplexLift_mem {x x' : Fin d → ℝ}
    (hx : x ∈ orderedSimplex d) (hx' : x' ∈ orderedSimplex d) :
    (1 + 4 * (d + 1) ^ 2 * dist x x') • simplexLift x - simplexLift x' ∈ wideCone d := by
  obtain ⟨h₁, h₂⟩ := one_le_functional_simplexLift hx
  have hdist (i : Fin d) : |x i - x' i| ≤ dist x x' := dist_le_pi_dist x x' i
  have hdist₀ : 0 ≤ dist x x' := dist_nonneg
  have hd₀ : 0 ≤ d * dist x x' := by positivity
  have hpt (i : Fin (d + 1)) : simplexPoint x' i - simplexPoint x i ≤ (d + 1) * dist x x' := by
    induction i using Fin.lastCases with
    | last =>
      have : ∑ k, (x k - x' k) ≤ ∑ _k : Fin d, dist x x' :=
        Finset.sum_le_sum fun k _ => (abs_le.1 (hdist k)).2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at this
      rw [simplexPoint_last, simplexPoint_last]
      linarith
    | cast i =>
      rw [simplexPoint_castSucc, simplexPoint_castSucc]
      linarith [(abs_le.1 (hdist i)).1]
  set t := 4 * ((d : ℝ) + 1) ^ 2 * dist x x'
  have ht₀ : 0 ≤ t := by positivity
  refine mem_wideCone_iff.2 ⟨sub_mem ((coneSpan d).smul_mem _
    (mem_wideCone_iff.1 (simplexLift_mem_wideCone hx)).1)
    (mem_wideCone_iff.1 (simplexLift_mem_wideCone hx')).1, fun i => ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, simplexLift_last, simplexLift_castSucc, smul_eq_mul]
    have h₃ := mul_le_mul_of_nonneg_left (h₁ i) ht₀
    have h₄ := mul_le_mul_of_nonneg_left (hpt i) (by positivity : (0 : ℝ) ≤ 4 * (d + 1))
    linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, simplexLift_last, simplexLift_castSucc,
      simplexPoint_castSucc, smul_eq_mul]
    have h₃ := mul_le_mul_of_nonneg_left (h₂ i) ht₀
    have h₄ : 4 * dist x x' ≤ t := by
      have : 0 ≤ d * (d * dist x x') := by positivity
      linarith
    linarith [(abs_le.1 (hdist i)).2]

/-- On the ordered simplex the Hilbert distance of the lifts is at most `8 (d + 1)²` times the
distance. -/
private theorem hilbertProjectiveDist_simplexLift_le {x x' : Fin d → ℝ}
    (hx : x ∈ orderedSimplex d) (hx' : x' ∈ orderedSimplex d) :
    (wideCone d).hilbertProjectiveDist (simplexLift x) (simplexLift x') ≤
      ENNReal.ofReal (8 * (d + 1) ^ 2) * edist x x' := by
  have h := smul_simplexLift_sub_simplexLift_mem hx hx'
  have h' := smul_simplexLift_sub_simplexLift_mem hx' hx
  rw [dist_comm] at h'
  rw [edist_dist, ← ENNReal.ofReal_mul (by positivity)]
  set t := 4 * ((d : ℝ) + 1) ^ 2 * dist x x'
  have ht₀ : 0 ≤ t := by positivity
  have ht₁ : 0 < 1 + t := by linarith
  refine (PointedCone.hilbertProjectiveDist_le (inv_pos.2 ht₁)
    ((inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)) ?_ h).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · convert (wideCone d).smul_mem (inv_nonneg.2 ht₁.le) h' using 1
    rw [smul_sub, inv_smul_smul₀ ht₁.ne']
  · rw [div_inv_eq_mul, Real.log_mul ht₁.ne' ht₁.ne']
    linarith [Real.log_le_sub_one_of_pos ht₁]

/-! ### Uniform contraction -/

/-- The contraction ratio `(40 d + 39) / (40 d + 41)` of the word maps on the ordered simplex in
dimension `d`. -/
noncomputable def contractionRatio (d : ℕ) : ℝ := (40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)

/-- The contraction ratio of the word maps in dimension `d` as a rational expression. -/
theorem contractionRatio_def (d : ℕ) :
    contractionRatio d = (40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41) :=
  (rfl)

/-- The contraction ratio of the word maps is positive. -/
theorem contractionRatio_pos (d : ℕ) : 0 < contractionRatio d := by
  rw [contractionRatio_def]
  positivity

/-- The contraction ratio `(40 d + 39) / (40 d + 41)` of the word maps is less than one. -/
theorem contractionRatio_lt_one (d : ℕ) :
    contractionRatio d < 1 := by
  rw [contractionRatio_def, div_lt_one (by positivity)]
  linarith

/-- **Uniform contraction of words**: on the ordered simplex the word map `F_u` is Lipschitz with
constant `8 (d + 1)² ρ^|u|`, where `ρ = (40 d + 39) / (40 d + 41) < 1`. -/
theorem lipschitzOnWith_wordMap (u : List (ℕ × Fin d)) :
    LipschitzOnWith (8 * (d + 1) ^ 2 * (contractionRatio d).toNNReal ^ u.length) (wordMap u)
      (orderedSimplex d) := by
  have hratio : (contractionRatio d).toNNReal =
      (40 * (d : ℝ≥0) + 39) / (40 * (d : ℝ≥0) + 41) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (contractionRatio_pos d).le, contractionRatio_def]
    push_cast
    ring
  rw [hratio]
  intro x hx x' hx'
  have hC : ((8 * (d + 1) ^ 2 * ((40 * d + 39) / (40 * d + 41)) ^ u.length : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((40 * d + 39) / (40 * d + 41)) ^ u.length *
        ENNReal.ofReal (8 * (d + 1) ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    ring
  calc edist (wordMap u x) (wordMap u x')
      ≤ (wideCone d).hilbertProjectiveDist (simplexLift (wordMap u x))
          (simplexLift (wordMap u x')) :=
        edist_le_hilbertProjectiveDist (wordMap_mem_orderedSimplex u hx)
          (wordMap_mem_orderedSimplex u hx')
    _ = (wideCone d).hilbertProjectiveDist (wordMove u (simplexLift x))
          (wordMove u (simplexLift x')) := by
        rw [wordMove_simplexLift u hx, wordMove_simplexLift u hx',
          PointedCone.hilbertProjectiveDist_smul_left (Real.exp_pos _),
          PointedCone.hilbertProjectiveDist_smul_right (Real.exp_pos _)]
    _ ≤ ENNReal.ofReal ((40 * d + 39) / (40 * d + 41)) ^ u.length *
          (wideCone d).hilbertProjectiveDist (simplexLift x) (simplexLift x') :=
        hilbertProjectiveDist_wordMove_le u (simplexLift_mem_wideCone hx)
          (simplexLift_mem_wideCone hx') (simplexLift_ne_zero x) (simplexLift_ne_zero x')
    _ ≤ _ := by
        rw [hC, mul_assoc]
        gcongr
        exact hilbertProjectiveDist_simplexLift_le hx hx'

/-- The derivative of the word map `F_u` within the ordered simplex has norm at most
`8 (d + 1)² ρ^|u|`, where `ρ = contractionRatio d < 1`. -/
theorem norm_fderivWithin_wordMap_le (u : List (ℕ × Fin d)) {x : Fin d → ℝ} :
    ‖fderivWithin ℝ (wordMap u) (orderedSimplex d) x‖ ≤
      8 * (d + 1) ^ 2 * contractionRatio d ^ u.length := by
  by_cases hx : x ∈ orderedSimplex d
  · simpa [Real.coe_toNNReal _ (contractionRatio_pos d).le] using
      (convex_orderedSimplex d).norm_fderivWithin_le_of_lipschitzOn ℝ
        (interior_orderedSimplex_nonempty d) (subset_closure hx) (lipschitzOnWith_wordMap u)
  · have hnot : x ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hx
    rw [fderivWithin_zero_of_notMem_closure hnot, norm_zero]
    have hρ := (contractionRatio_pos d).le
    positivity

/-- The uniform bound `2 · 8 (d + 1)² / (1 - contractionRatio d)` for the derivatives of word delays
on the ordered simplex in dimension `d`. -/
noncomputable def wordDelayDerivBound (d : ℕ) : ℝ :=
  2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - contractionRatio d)

/-- The uniform word-delay derivative bound in terms of the word-map contraction ratio. -/
theorem wordDelayDerivBound_def (d : ℕ) :
    wordDelayDerivBound d = 2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - contractionRatio d) :=
  (rfl)

/-- The uniform bound for the derivatives of word delays is nonnegative. -/
theorem wordDelayDerivBound_nonneg (d : ℕ) :
    0 ≤ wordDelayDerivBound d := by
  rw [wordDelayDerivBound_def]
  exact div_nonneg (by positivity) (sub_pos.2 (contractionRatio_lt_one d)).le

/-- **Eventual uniform contraction** (Gamburd–Magee–Ronan 2019, Proposition 45): there are `D ≥ 1`
and `0 < ρ < 1`, depending only on `d`, such that the derivative within the ordered simplex of every
word map `F_u` has norm at most `D ρ^|u|` at every evaluation point. Explicit constants are given in
`TauCeti.norm_fderivWithin_wordMap_le`. -/
theorem eventual_contraction (d : ℕ) :
    ∃ D ρ : ℝ, 1 ≤ D ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (u : List (ℕ × Fin d)) (x : Fin d → ℝ),
      ‖fderivWithin ℝ (wordMap u) (orderedSimplex d) x‖ ≤ D * ρ ^ u.length := by
  refine ⟨8 * (d + 1) ^ 2, contractionRatio d, ?_,
    contractionRatio_pos d, ?_,
    fun u x => norm_fderivWithin_wordMap_le (x := x) u⟩
  · nlinarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  · exact contractionRatio_lt_one d

/-- The within-simplex derivative of a word delay is bounded at every evaluation point by
a partial geometric sum whose ratio comes from word-map contraction. -/
theorem norm_fderivWithin_wordDelay_le_sum (u : List (ℕ × Fin d)) {x : Fin d → ℝ} :
    ‖fderivWithin ℝ (wordDelay u) (orderedSimplex d) x‖ ≤
      2 * (8 * ((d : ℝ) + 1) ^ 2) * ∑ j ∈ Finset.range u.length, contractionRatio d ^ j := by
  by_cases hx : x ∈ orderedSimplex d
  · induction u using List.reverseRecOn with
    | nil =>
      have hnil : wordDelay ([] : List (ℕ × Fin d)) = fun _ => 0 := funext wordDelay_nil
      rw [hnil]
      simp
    | append_singleton u a ih =>
      have hux := wordMap_mem_orderedSimplex u hx
      have hT := ((contDiffOn_wordDelay u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hF := ((contDiffOn_wordMap u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have ha :=
        ((contDiffOn_branchDelay a (n := 1)).differentiableOn one_ne_zero _ hux).hasFDerivWithinAt
      have heq : wordDelay (u ++ [a]) = wordDelay u + branchDelay a ∘ wordMap u := by
        funext y
        simp
      rw [heq, (hT.add (ha.comp x hF (mapsTo_wordMap u))).fderivWithin
        (uniqueDiffOn_orderedSimplex d x hx)]
      have hcomp :
          ‖(fderivWithin ℝ (branchDelay a) (orderedSimplex d) (wordMap u x)).comp
            (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)‖ ≤
            2 * ((8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_mul (norm_fderivWithin_branchDelay_le_two (x := wordMap u x) a)
            (norm_fderivWithin_wordMap_le (x := x) u) (norm_nonneg _) (by norm_num)
      refine (norm_add_le _ _).trans ?_
      simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
      linarith
  · have hnot : x ∉ closure (orderedSimplex d) := by
      simpa only [(isClosed_orderedSimplex d).closure_eq] using hx
    rw [fderivWithin_zero_of_notMem_closure hnot, norm_zero]
    have hρ := (contractionRatio_pos d).le
    positivity

/-- The within-simplex derivatives of all word delays are bounded at every evaluation point
by a constant depending only on the dimension. -/
theorem norm_fderivWithin_wordDelay_le (u : List (ℕ × Fin d)) {x : Fin d → ℝ} :
    ‖fderivWithin ℝ (wordDelay u) (orderedSimplex d) x‖ ≤
      wordDelayDerivBound d := by
  refine (norm_fderivWithin_wordDelay_le_sum (x := x) u).trans ?_
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := u.length)
    (x := contractionRatio d)
    (contractionRatio_pos d).le (contractionRatio_lt_one d)
  rw [pow_zero, ← Finset.range_eq_Ico] at hg
  have hD : (0 : ℝ) ≤ 2 * (8 * ((d : ℝ) + 1) ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_left hg hD).trans_eq ?_
  simp only [wordDelayDerivBound_def]
  ring

end TauCeti
