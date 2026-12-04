/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Purely periodic Hirzebruch–Jung continued fractions

A digit cycle `L = [b₁, …, bₗ]` with every `bᵢ ≥ 2` defines the purely periodic minus continued
fraction

```text
w = b₁ - 1 / (b₂ - 1 / (⋯ - 1 / (bₗ - 1 / w))),
```

that is, a fixed point of the Möbius transformation of
`hjMatrix L = ∏ᵢ Tᵇⁱ S = !![a, b; c, d] ∈ SL(2, ℤ)`. Its fixed points are the roots
`(a - d ± √(tr² - 4)) / (2 c)` of `c x² + (d - a) x - b`. This file shows that the matrix is
hyperbolic exactly when some digit exceeds `2`, and that its two fixed points then lie on either
side of `1`. The larger, `hjPeriodicEval L`, is the value of the periodic continued fraction,
with first digit `b₁` (`b₁ - 1 < w < b₁`). The smaller, its conjugate `hjPeriodicEvalConj L`,
lies in `(0, 1)`. Both satisfy the continued-fraction recursion under rotation of the cycle:
`w(b :: L) = b - 1 / w(L ++ [b])`.

In the language of reduction theory, these are the reduced quadratic irrationals `w > 1 > w' > 0`
of the minus continued fraction algorithm, and the matrix is the corresponding automorph. When
every digit is `2` the matrix is parabolic, with the single fixed point `1`.

## Main definitions

* `TauCeti.HirzebruchJung.hjPeriodicEval`: the larger fixed point of `hjMatrix L`, the purely
  periodic continued fraction with period `L`.
* `TauCeti.HirzebruchJung.hjPeriodicEvalConj`: the smaller fixed point, its conjugate.

## Main statements

* `TauCeti.HirzebruchJung.two_le_trace_hjMatrix`,
  `TauCeti.HirzebruchJung.two_lt_trace_hjMatrix_iff`,
  `TauCeti.HirzebruchJung.isHyperbolic_hjMatrix_iff`: for digits at least `2`, the trace is at
  least `2`, and the matrix is hyperbolic exactly when some digit exceeds `2`.
* `TauCeti.HirzebruchJung.isParabolic_hjMatrix_replicate_two`: a nonempty cycle of `2`s gives a
  parabolic matrix.
* `TauCeti.HirzebruchJung.fixedBy_mapGL_hjMatrix`: the fixed points of `hjMatrix L` on the
  projective line are `hjPeriodicEval L` and `hjPeriodicEvalConj L`.
* `TauCeti.HirzebruchJung.hjPeriodicEval_cons`, `TauCeti.HirzebruchJung.hjPeriodicEvalConj_cons`:
  the continued-fraction recursion under rotation.
* `TauCeti.HirzebruchJung.sub_one_lt_hjPeriodicEval_cons`,
  `TauCeti.HirzebruchJung.hjPeriodicEval_cons_lt`,
  `TauCeti.HirzebruchJung.hjPeriodicEvalConj_pos`,
  `TauCeti.HirzebruchJung.hjPeriodicEvalConj_lt_one`: the reduced inequalities
  `b₁ - 1 < w < b₁` and `0 < w' < 1`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), 949–990, §3, (3.1)–(3.6).
* D. Zagier, *Zetafunktionen und quadratische Körper*, Springer, 1981, §13.
-/

public section

namespace TauCeti.HirzebruchJung

open Matrix Matrix.SpecialLinearGroup MulAction
open scoped Matrix MatrixGroups

variable {L : List ℕ} {b : ℕ}

/-! ### The image of `1` and the trace -/

/-- The matrix `hjMatrix L` sends the vector `(1, 1)` to a vector `(u, v)` with `0 < v ≤ u`, and
`v < u` exactly when some digit exceeds `2`: the Möbius transformation does not move `1` to the
left, and moves it to the right exactly when some digit exceeds `2`. -/
private theorem hjMatrix_one_one_le (hb : ∀ a ∈ L, 2 ≤ a) :
    0 < hjMatrix L 1 0 + hjMatrix L 1 1 ∧
      hjMatrix L 1 0 + hjMatrix L 1 1 ≤ hjMatrix L 0 0 + hjMatrix L 0 1 ∧
      (hjMatrix L 1 0 + hjMatrix L 1 1 < hjMatrix L 0 0 + hjMatrix L 0 1 ↔ ∃ a ∈ L, 2 < a) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨hv, hvu, hlt⟩ := ih fun a ha ↦ hb a (List.mem_cons_of_mem c ha)
    have hc : (2 : ℤ) ≤ c := by exact_mod_cast hb c List.mem_cons_self
    simp only [hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero, hjStepMatrix_mul_apply_zero_one,
      hjStepMatrix_mul_apply_one_zero, hjStepMatrix_mul_apply_one_one]
    -- with `(u, v)` the image of `(1, 1)` under `hjMatrix L`, the new image is `(c u - v, u)`,
    -- and `(c u - v) - u = (c - 2) u + (u - v)` with both summands nonnegative
    have hcu : 0 ≤ (c - 2) * (hjMatrix L 0 0 + hjMatrix L 0 1) :=
      mul_nonneg (by omega) (by omega)
    have hcu' : 0 < (c - 2) * (hjMatrix L 0 0 + hjMatrix L 0 1) ↔ 2 < c := by
      rw [mul_pos_iff_of_pos_right (by omega)]
      omega
    refine ⟨by omega, by linarith, ?_⟩
    have hcons : (∃ a ∈ c :: L, 2 < a) ↔ 2 < c ∨ ∃ a ∈ L, 2 < a := by simp
    rw [hcons, ← hlt, ← hcu']
    constructor
    · intro h
      by_contra h'
      rw [not_or, not_lt, not_lt] at h'
      linarith
    · rintro (h | h) <;> linarith

/-- The fixed-point quadratic of `hjMatrix L`, evaluated at `1`, in terms of the trace:
`tr² - 4 = (2 c + d - a)² - 4 c q(1)`, where `q(1) = c + d - a - b`. -/
private theorem trace_sq_sub_four_hjMatrix (L : List ℕ) :
    (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4 =
      (2 * hjMatrix L 1 0 + hjMatrix L 1 1 - hjMatrix L 0 0) ^ 2 -
        4 * hjMatrix L 1 0 *
          (hjMatrix L 1 0 + hjMatrix L 1 1 - hjMatrix L 0 0 - hjMatrix L 0 1) := by
  have hdet := fin_two_mul_sub_mul_eq_one (hjMatrix L)
  rw [trace_fin_two]
  linear_combination (4 : ℤ) * hdet

/-- For a nonempty cycle with digits at least `2`, the trace of `hjMatrix L` is positive. -/
private theorem trace_hjMatrix_pos (hL : L ≠ []) (hb : ∀ a ∈ L, 2 ≤ a) :
    0 < (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  obtain ⟨-, -, -, -, h₁, h₂⟩ := hjMatrix_entries hL hb
  rw [trace_fin_two]
  linarith

/-- For digits at least `2`, the trace of `hjMatrix L` is at least `2`. -/
theorem two_le_trace_hjMatrix (hb : ∀ a ∈ L, 2 ≤ a) :
    2 ≤ (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rcases eq_or_ne L [] with rfl | hL
  · simp
  obtain ⟨-, hvu, -⟩ := hjMatrix_one_one_le hb
  have hc := (hjMatrix_entries hL hb).1
  have htr := trace_hjMatrix_pos hL hb
  have hsq := trace_sq_sub_four_hjMatrix L
  nlinarith

/-- The matrix of a cycle of `2`s: `hjMatrix (replicate k 2) = !![k + 1, -k; k, 1 - k]`. -/
theorem coe_hjMatrix_replicate_two (k : ℕ) :
    (hjMatrix (List.replicate k 2) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(k : ℤ) + 1, -k; k, 1 - k] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [List.replicate_succ, hjMatrix_cons, coe_mul, ih, coe_hjStepMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- For digits at least `2`, the trace of `hjMatrix L` exceeds `2` exactly when some digit
exceeds `2`. -/
theorem two_lt_trace_hjMatrix_iff (hb : ∀ a ∈ L, 2 ≤ a) :
    2 < (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ↔ ∃ a ∈ L, 2 < a := by
  constructor
  · intro htr
    by_contra h
    push Not at h
    have hL : L = List.replicate L.length 2 :=
      List.eq_replicate_iff.2 ⟨rfl, fun a ha ↦ le_antisymm (h a ha) (hb a ha)⟩
    rw [hL, coe_hjMatrix_replicate_two, trace_fin_two_of] at htr
    linarith
  · intro h
    have hL : L ≠ [] := by
      rintro rfl
      simp at h
    obtain ⟨-, -, hlt⟩ := hjMatrix_one_one_le hb
    have hc := (hjMatrix_entries hL hb).1
    have htr := trace_hjMatrix_pos hL hb
    have hsq := trace_sq_sub_four_hjMatrix L
    nlinarith [hlt.2 h]

/-- For digits at least `2`, `hjMatrix L` is hyperbolic exactly when some digit exceeds `2`. -/
theorem isHyperbolic_hjMatrix_iff (hb : ∀ a ∈ L, 2 ≤ a) :
    (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).IsHyperbolic ↔ ∃ a ∈ L, 2 < a := by
  rw [isHyperbolic_iff_two_lt_abs_trace (hjMatrix L).det_coe,
    abs_of_nonneg (zero_le_two.trans (two_le_trace_hjMatrix hb)), two_lt_trace_hjMatrix_iff hb]

/-- A nonempty cycle of `2`s gives a parabolic matrix: for `L = [2]` this is `T² S`, which fixes
`1` and no other point. -/
theorem isParabolic_hjMatrix_replicate_two {k : ℕ} (hk : k ≠ 0) :
    (hjMatrix (List.replicate k 2) : Matrix (Fin 2) (Fin 2) ℤ).IsParabolic := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h := congrFun (congrFun hr 0) 1
    rw [scalar_apply, diagonal_apply_ne _ zero_ne_one, coe_hjMatrix_replicate_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_zero, zero_eq_neg, Nat.cast_eq_zero] at h
    exact hk h
  · rw [discr_fin_two, det_coe, coe_hjMatrix_replicate_two, trace_fin_two_of]
    ring

/-! ### The fixed points -/

/-- The purely periodic Hirzebruch–Jung continued fraction with period `L = [b₁, …, bₗ]`, as the
solution of `w = b₁ - 1 / (⋯ - 1 / (bₗ - 1 / w))`: the larger fixed point
`(a - d + √(tr² - 4)) / (2 c)` of the Möbius transformation of `hjMatrix L = !![a, b; c, d]`
(`fixedBy_mapGL_hjMatrix`). It satisfies the recursion under rotation (`hjPeriodicEval_cons`),
and when every digit is at least `2` and some digit exceeds `2` it lies strictly between
`b₁ - 1` and `b₁` (`sub_one_lt_hjPeriodicEval_cons`, `hjPeriodicEval_cons_lt`). -/
noncomputable def hjPeriodicEval (L : List ℕ) : ℝ :=
  (hjMatrix L 0 0 - hjMatrix L 1 1 + √((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4)) /
    (2 * hjMatrix L 1 0)

/-- The conjugate of `hjPeriodicEval L`: the smaller fixed point
`(a - d - √(tr² - 4)) / (2 c)` of the Möbius transformation of `hjMatrix L = !![a, b; c, d]`.
When every digit is at least `2` and some digit exceeds `2`, it lies in `(0, 1)`
(`hjPeriodicEvalConj_pos`, `hjPeriodicEvalConj_lt_one`). -/
noncomputable def hjPeriodicEvalConj (L : List ℕ) : ℝ :=
  (hjMatrix L 0 0 - hjMatrix L 1 1 - √((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4)) /
    (2 * hjMatrix L 1 0)

theorem hjPeriodicEval_def (L : List ℕ) :
    hjPeriodicEval L = (hjMatrix L 0 0 - hjMatrix L 1 1 +
      √((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4)) / (2 * hjMatrix L 1 0) :=
  (rfl)

theorem hjPeriodicEvalConj_def (L : List ℕ) :
    hjPeriodicEvalConj L = (hjMatrix L 0 0 - hjMatrix L 1 1 -
      √((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4)) / (2 * hjMatrix L 1 0) :=
  (rfl)

/-- The square root in `hjPeriodicEval` squares to `tr² - 4` for digits at least `2`. -/
private theorem sqrt_trace_sq_sub_four_sq (hb : ∀ a ∈ L, 2 ≤ a) :
    √(((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) ^ 2 - 4) ^ 2 =
      ((hjMatrix L 0 0 + hjMatrix L 1 1 : ℤ) : ℝ) ^ 2 - 4 := by
  have h : (2 : ℝ) ≤ (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    exact_mod_cast two_le_trace_hjMatrix hb
  rw [Real.sq_sqrt (by nlinarith), trace_fin_two]

/-- The fixed points of `hjMatrix L` on the affine line are the roots of the quadratic
`c x² + (d - a) x - b`. -/
private theorem mapGL_hjMatrix_smul_coe_eq_iff (L : List ℕ) (x : ℝ) :
    mapGL ℝ (hjMatrix L) • (x : OnePoint ℝ) = x ↔
      (hjMatrix L 1 0 : ℝ) * (x * x) + (hjMatrix L 1 1 - hjMatrix L 0 0) * x +
        -(hjMatrix L 0 1 : ℝ) = 0 := by
  rw [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  simp [GeneralLinearGroup.fixpointPolynomial, mapGL_coe_matrix, sq, sub_eq_add_neg]

/-- The two roots of the fixed-point quadratic of `hjMatrix L` are `hjPeriodicEval L` and
`hjPeriodicEvalConj L`. -/
private theorem quadratic_eq_zero_iff_hjPeriodicEval (hL : L ≠ []) (hb : ∀ a ∈ L, 2 ≤ a)
    (x : ℝ) :
    (hjMatrix L 1 0 : ℝ) * (x * x) + (hjMatrix L 1 1 - hjMatrix L 0 0) * x +
        -(hjMatrix L 0 1 : ℝ) = 0 ↔ x = hjPeriodicEval L ∨ x = hjPeriodicEvalConj L := by
  have hc : (hjMatrix L 1 0 : ℝ) ≠ 0 := by exact_mod_cast (hjMatrix_entries hL hb).1.ne'
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ℝ) (hjMatrix L)
  have hs := sqrt_trace_sq_sub_four_sq hb
  push_cast at hs
  rw [quadratic_eq_zero_iff hc (s := √(((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) ^ 2 - 4))
    (by rw [discrim, ← sq, hs]; linear_combination (-4 : ℝ) * hdet), hjPeriodicEval_def,
    hjPeriodicEvalConj_def, neg_sub]

/-- `hjPeriodicEval L` is fixed by the Möbius transformation of `hjMatrix L`. -/
theorem mapGL_hjMatrix_smul_hjPeriodicEval (hb : ∀ a ∈ L, 2 ≤ a) :
    mapGL ℝ (hjMatrix L) • (hjPeriodicEval L : OnePoint ℝ) = hjPeriodicEval L := by
  rcases eq_or_ne L [] with rfl | hL
  · simp
  exact (mapGL_hjMatrix_smul_coe_eq_iff L _).2
    ((quadratic_eq_zero_iff_hjPeriodicEval hL hb _).2 (Or.inl rfl))

/-- `hjPeriodicEvalConj L` is fixed by the Möbius transformation of `hjMatrix L`. -/
theorem mapGL_hjMatrix_smul_hjPeriodicEvalConj (hb : ∀ a ∈ L, 2 ≤ a) :
    mapGL ℝ (hjMatrix L) • (hjPeriodicEvalConj L : OnePoint ℝ) = hjPeriodicEvalConj L := by
  rcases eq_or_ne L [] with rfl | hL
  · simp
  exact (mapGL_hjMatrix_smul_coe_eq_iff L _).2
    ((quadratic_eq_zero_iff_hjPeriodicEval hL hb _).2 (Or.inr rfl))

/-- **The fixed points of a Hirzebruch–Jung cycle matrix.** For a nonempty cycle with digits at
least `2`, the Möbius transformation of `hjMatrix L` fixes exactly `hjPeriodicEval L` and
`hjPeriodicEvalConj L` on the projective line; in particular it does not fix `∞`. -/
theorem fixedBy_mapGL_hjMatrix (hL : L ≠ []) (hb : ∀ a ∈ L, 2 ≤ a) :
    fixedBy (OnePoint ℝ) (mapGL ℝ (hjMatrix L)) =
      {(hjPeriodicEval L : OnePoint ℝ), (hjPeriodicEvalConj L : OnePoint ℝ)} := by
  ext ξ
  induction ξ using OnePoint.rec with
  | infty =>
    simp only [mem_fixedBy, OnePoint.smul_infty_eq_self_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, OnePoint.infty_ne_coe, or_self, iff_false]
    simpa [mapGL_coe_matrix] using (hjMatrix_entries hL hb).1.ne'
  | coe x =>
    rw [mem_fixedBy, mapGL_hjMatrix_smul_coe_eq_iff, quadratic_eq_zero_iff_hjPeriodicEval hL hb]
    simp

/-! ### Location of the fixed points -/

/-- The conjugate fixed point is positive: `a - d > √(tr² - 4)`, since
`(a - d)² - (tr² - 4) = -4 b c > 0`. -/
theorem hjPeriodicEvalConj_pos (hL : L ≠ []) (hb : ∀ a ∈ L, 2 ≤ a) :
    0 < hjPeriodicEvalConj L := by
  obtain ⟨hc, -, hb', hd, -, -⟩ := hjMatrix_entries hL hb
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ℝ) (hjMatrix L)
  have hs := sqrt_trace_sq_sub_four_sq hb
  have hs0 := Real.sqrt_nonneg (((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) ^ 2 - 4)
  have hc' : (0 : ℝ) < hjMatrix L 1 0 := by exact_mod_cast hc
  have hb'' : (0 : ℝ) < -hjMatrix L 0 1 := by exact_mod_cast hb'
  have hd' : (0 : ℝ) ≤ -hjMatrix L 1 1 := by exact_mod_cast hd
  have ha' : (0 : ℝ) < hjMatrix L 0 0 := by exact_mod_cast (hc.trans (hjMatrix_entries hL hb).2.1)
  push_cast at hs
  rw [hjPeriodicEvalConj_def]
  apply div_pos _ (by positivity)
  nlinarith

/-- For digits at least `2`, the conjugate is at most the periodic value. -/
theorem hjPeriodicEvalConj_le_hjPeriodicEval (hb : ∀ a ∈ L, 2 ≤ a) :
    hjPeriodicEvalConj L ≤ hjPeriodicEval L := by
  have hc : (0 : ℝ) ≤ 2 * hjMatrix L 1 0 := by
    rcases eq_or_ne L [] with rfl | hL
    · simp
    · have := (hjMatrix_entries hL hb).1
      positivity
  have hs0 := Real.sqrt_nonneg (((hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) ^ 2 - 4)
  rw [hjPeriodicEval_def, hjPeriodicEvalConj_def]
  exact div_le_div_of_nonneg_right (by linarith) hc

/-- For a nonempty cycle with digits at least `2`, the periodic value is positive. -/
theorem hjPeriodicEval_pos (hL : L ≠ []) (hb : ∀ a ∈ L, 2 ≤ a) : 0 < hjPeriodicEval L :=
  (hjPeriodicEvalConj_pos hL hb).trans_le (hjPeriodicEvalConj_le_hjPeriodicEval hb)

/-- The two fixed points satisfy `c (x - w) (x - w') = c x² + (d - a) x - b`. -/
private theorem mul_sub_hjPeriodicEval_mul_sub_hjPeriodicEvalConj (hL : L ≠ [])
    (hb : ∀ a ∈ L, 2 ≤ a) (x : ℝ) :
    hjMatrix L 1 0 * ((x - hjPeriodicEval L) * (x - hjPeriodicEvalConj L)) =
      (hjMatrix L 1 0 : ℝ) * (x * x) + (hjMatrix L 1 1 - hjMatrix L 0 0) * x +
        -(hjMatrix L 0 1 : ℝ) := by
  have hc : (hjMatrix L 1 0 : ℝ) ≠ 0 := by exact_mod_cast (hjMatrix_entries hL hb).1.ne'
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ℝ) (hjMatrix L)
  have hs := sqrt_trace_sq_sub_four_sq hb
  push_cast at hs
  rw [hjPeriodicEval_def, hjPeriodicEvalConj_def]
  field_simp
  linear_combination (-1 : ℝ) * hs + (-4 : ℝ) * hdet

/-- For digits at least `2`, some exceeding `2`, the quadratic `c x² + (d - a) x - b` is negative
at `1`, so `1` lies strictly between the two fixed points. -/
private theorem hjPeriodicEvalConj_lt_one_lt_hjPeriodicEval (hb : ∀ a ∈ L, 2 ≤ a)
    (h : ∃ a ∈ L, 2 < a) : hjPeriodicEvalConj L < 1 ∧ 1 < hjPeriodicEval L := by
  have hL : L ≠ [] := by
    rintro rfl
    simp at h
  have hc : (0 : ℝ) < hjMatrix L 1 0 := by exact_mod_cast (hjMatrix_entries hL hb).1
  have hq : ((hjMatrix L 1 0 + hjMatrix L 1 1 : ℤ) : ℝ) < (hjMatrix L 0 0 + hjMatrix L 0 1 : ℤ) :=
    by exact_mod_cast (hjMatrix_one_one_le hb).2.2.2 h
  push_cast at hq
  have hv := mul_sub_hjPeriodicEval_mul_sub_hjPeriodicEvalConj hL hb 1
  have hle := hjPeriodicEvalConj_le_hjPeriodicEval hb
  -- `(1 - w) (1 - w') < 0` with `w' ≤ w` forces `w' < 1 < w`
  have hneg : (1 - hjPeriodicEval L) * (1 - hjPeriodicEvalConj L) < 0 := by
    have : (hjMatrix L 1 0 : ℝ) * ((1 - hjPeriodicEval L) * (1 - hjPeriodicEvalConj L)) < 0 := by
      rw [hv]
      linarith
    exact (mul_neg_iff.1 this).elim (fun h ↦ h.2) fun h ↦ absurd hc (not_lt.2 h.1.le)
  constructor <;> nlinarith

/-- For digits at least `2`, some exceeding `2`, the conjugate fixed point is less than `1`. -/
theorem hjPeriodicEvalConj_lt_one (hb : ∀ a ∈ L, 2 ≤ a) (h : ∃ a ∈ L, 2 < a) :
    hjPeriodicEvalConj L < 1 :=
  (hjPeriodicEvalConj_lt_one_lt_hjPeriodicEval hb h).1

/-- For digits at least `2`, some exceeding `2`, the periodic value exceeds `1`. -/
theorem one_lt_hjPeriodicEval (hb : ∀ a ∈ L, 2 ≤ a) (h : ∃ a ∈ L, 2 < a) :
    1 < hjPeriodicEval L :=
  (hjPeriodicEvalConj_lt_one_lt_hjPeriodicEval hb h).2

/-! ### Rotation -/

/-- The entries of `hjMatrix (L ++ [b]) = hjMatrix L * Tᵇ S`. -/
private theorem hjMatrix_append_singleton_apply (L : List ℕ) (b : ℕ) :
    hjMatrix (L ++ [b]) 0 0 = b * hjMatrix L 0 0 + hjMatrix L 0 1 ∧
      hjMatrix (L ++ [b]) 0 1 = -hjMatrix L 0 0 ∧
      hjMatrix (L ++ [b]) 1 0 = b * hjMatrix L 1 0 + hjMatrix L 1 1 ∧
      hjMatrix (L ++ [b]) 1 1 = -hjMatrix L 1 0 := by
  have h : (hjMatrix (L ++ [b]) : Matrix (Fin 2) (Fin 2) ℤ) =
      (hjMatrix L : Matrix (Fin 2) (Fin 2) ℤ) * !![(b : ℤ), -1; 1, 0] := by
    rw [hjMatrix_append, hjMatrix_cons, hjMatrix_nil, mul_one, coe_mul, coe_hjStepMatrix]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val] <;> ring

/-- Rotating the cycle conjugates its matrix, so the trace is unchanged. -/
private theorem trace_hjMatrix_append_singleton (L : List ℕ) (b : ℕ) :
    (hjMatrix (L ++ [b]) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (hjMatrix (b :: L) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [hjMatrix_append, hjMatrix_cons, coe_mul, coe_mul, trace_mul_comm]
  simp

/-- The shared step of `hjPeriodicEval_cons` and `hjPeriodicEvalConj_cons`: for either sign of
the square root `s`, `(a - d ± s) / (2 c)` for `b :: L` is `b - 1 / y`, where `y` is the
corresponding fixed point for `L ++ [b]`, provided the denominators do not vanish. -/
private theorem cons_eq_sub_one_div (L : List ℕ) (b : ℕ) {s : ℝ}
    (hs : s ^ 2 = ((hjMatrix (b :: L) 0 0 + hjMatrix (b :: L) 1 1 : ℤ) : ℝ) ^ 2 - 4)
    (hc : (hjMatrix (b :: L) 1 0 : ℝ) ≠ 0)
    (hy : (hjMatrix (L ++ [b]) 0 0 - hjMatrix (L ++ [b]) 1 1 + s : ℝ) ≠ 0) :
    (hjMatrix (b :: L) 0 0 - hjMatrix (b :: L) 1 1 + s) / (2 * hjMatrix (b :: L) 1 0) =
      (b : ℝ) - 1 / ((hjMatrix (L ++ [b]) 0 0 - hjMatrix (L ++ [b]) 1 1 + s) /
        (2 * hjMatrix (L ++ [b]) 1 0)) := by
  obtain ⟨h₀₀, -, h₁₀, h₁₁⟩ := hjMatrix_append_singleton_apply L b
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ℝ) (hjMatrix L)
  simp only [hjMatrix_cons, hjStepMatrix_mul_apply_zero_zero, hjStepMatrix_mul_apply_one_zero,
    hjStepMatrix_mul_apply_one_one] at hs hc ⊢
  rw [h₀₀, h₁₁] at hy ⊢
  rw [h₁₀]
  push_cast at hs hc hy ⊢
  field_simp
  linear_combination hs + 4 * hdet

/-- The rotated cycle `L ++ [b]` again has digits at least `2`, and the lower-left entry of
`hjMatrix (b :: L)` does not vanish. -/
private theorem hjMatrix_cons_rotate_facts (hb : ∀ a ∈ b :: L, 2 ≤ a) :
    (hjMatrix (b :: L) 1 0 : ℝ) ≠ 0 ∧ ∀ a ∈ L ++ [b], 2 ≤ a :=
  ⟨by exact_mod_cast (hjMatrix_entries (List.cons_ne_nil b L) hb).1.ne',
    fun a ha ↦ hb a (by simp at ha ⊢; tauto)⟩

/-- **The continued-fraction recursion.** For digits at least `2`, the periodic value of
`b :: L` is `b - 1 / w`, where `w` is the periodic value of the rotated cycle `L ++ [b]`. -/
theorem hjPeriodicEval_cons (hb : ∀ a ∈ b :: L, 2 ≤ a) :
    hjPeriodicEval (b :: L) = b - 1 / hjPeriodicEval (L ++ [b]) := by
  obtain ⟨hc, hb'⟩ := hjMatrix_cons_rotate_facts hb
  obtain ⟨h₁, h₂, -, h₃, -, -⟩ := hjMatrix_entries (L := L ++ [b]) (by simp) hb'
  rw [hjPeriodicEval_def, hjPeriodicEval_def, trace_hjMatrix_append_singleton]
  refine cons_eq_sub_one_div L b (sqrt_trace_sq_sub_four_sq hb) hc ?_
  have : (0 : ℝ) < hjMatrix (L ++ [b]) 0 0 - hjMatrix (L ++ [b]) 1 1 := by
    have : (0 : ℤ) < hjMatrix (L ++ [b]) 0 0 - hjMatrix (L ++ [b]) 1 1 := by omega
    exact_mod_cast this
  have hs0 := Real.sqrt_nonneg (((hjMatrix (b :: L) : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) ^ 2 - 4)
  exact (by linarith : (0 : ℝ) < _).ne'

/-- **The continued-fraction recursion for the conjugate.** For digits at least `2`, the
conjugate of `b :: L` is `b - 1 / w'`, where `w'` is the conjugate of the rotated cycle
`L ++ [b]`. -/
theorem hjPeriodicEvalConj_cons (hb : ∀ a ∈ b :: L, 2 ≤ a) :
    hjPeriodicEvalConj (b :: L) = b - 1 / hjPeriodicEvalConj (L ++ [b]) := by
  obtain ⟨hc, hb'⟩ := hjMatrix_cons_rotate_facts hb
  have hpos := hjPeriodicEvalConj_pos (L := L ++ [b]) (by simp) hb'
  rw [hjPeriodicEvalConj_def, trace_hjMatrix_append_singleton] at hpos
  rw [hjPeriodicEvalConj_def, hjPeriodicEvalConj_def, trace_hjMatrix_append_singleton,
    sub_eq_add_neg _ (√_), sub_eq_add_neg _ (√_)]
  refine cons_eq_sub_one_div L b (by rw [neg_sq]; exact sqrt_trace_sq_sub_four_sq hb) hc ?_
  rw [← sub_eq_add_neg]
  have hc'' : (0 : ℝ) < 2 * hjMatrix (L ++ [b]) 1 0 := by
    have := (hjMatrix_entries (L := L ++ [b]) (by simp) hb').1
    positivity
  exact ((div_pos_iff_of_pos_right hc'').1 hpos).ne'

/-! ### The reduced inequalities -/

/-- For digits at least `2`, some exceeding `2`, the periodic value of `b :: L` exceeds `b - 1`.
-/
theorem sub_one_lt_hjPeriodicEval_cons (hb : ∀ a ∈ b :: L, 2 ≤ a) (h : ∃ a ∈ b :: L, 2 < a) :
    (b : ℝ) - 1 < hjPeriodicEval (b :: L) := by
  obtain ⟨-, hb'⟩ := hjMatrix_cons_rotate_facts hb
  have hw := one_lt_hjPeriodicEval hb' (by simpa [or_comm] using h)
  rw [hjPeriodicEval_cons hb]
  have : 1 / hjPeriodicEval (L ++ [b]) < 1 := (div_lt_one (by linarith)).2 hw
  linarith

/-- For digits at least `2`, the periodic value of `b :: L` is less than its first digit `b`. -/
theorem hjPeriodicEval_cons_lt (hb : ∀ a ∈ b :: L, 2 ≤ a) : hjPeriodicEval (b :: L) < b := by
  obtain ⟨-, hb'⟩ := hjMatrix_cons_rotate_facts hb
  have hw := hjPeriodicEval_pos (L := L ++ [b]) (by simp) hb'
  rw [hjPeriodicEval_cons hb]
  have : 0 < 1 / hjPeriodicEval (L ++ [b]) := by positivity
  linarith

end TauCeti.HirzebruchJung
