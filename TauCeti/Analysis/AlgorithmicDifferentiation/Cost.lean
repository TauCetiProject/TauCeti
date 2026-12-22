/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cost of evaluating derivatives

An evaluation trace is a list of elementals of four kinds: constants, additions and subtractions,
multiplications, and univariate nonlinear functions. The work of a procedure on one elemental is a
vector of four counts: memory moves, additions, multiplications and nonlinear operations. The work
on a trace is the sum over its elementals, and the runtime is a weighted sum of the four counts.
The weights are normalized to `w = (μ, 1, π, ν)`, and they are admissible if `1 ≤ π ≤ μ` and
`2π ≤ ν`.

For admissible weights and every trace, relative to one evaluation,

* a tangent (one forward sweep) costs at most `5/2`,
* `p ≥ 1` tangents at once cost at most `1 + 3p/2`,
* a gradient (one reverse sweep) costs at most `4`, the *cheap gradient principle*,
* `q ≥ 1` adjoints at once cost at most `3/2 + 5q/2`.

None of these bounds depends on the number of independent variables. All four are attained by a
single multiplication at `w = (1, 1, 1, 2)`.

The counts are those of the tables in Griewank–Walther. They are taken as definitions here and are
not derived from a model of the sweeps.

## Main definitions

* `ElementalKind`: the four kinds of elementals.
* `workEval`, `workTangent`, `workTangentVec p`, `workGradient`, `workGradientVec q`: the work
  vectors `(moves, adds, mults, nlops)` per elemental.
* `work W P`: the work of the procedure `W` on the trace `P`.
* `runtime w u`: the runtime `∑ i, w i * u i` of a work vector `u`.
* `IsRuntimeWeight w`: the admissible weights.

## Main results

* `runtime_work`: the runtime of the work on a trace is the sum over its elementals.
* `runtime_work_le_of_forall`: a bound on the runtime ratio for every kind of elemental holds for
  every trace.
* `runtime_workTangent_le`, `runtime_workTangentVec_le`, `runtime_workGradient_le`,
  `runtime_workGradientVec_le`: the four bounds above. The vector bounds hold over every linearly
  ordered commutative ring in the form without division
  (`two_mul_runtime_workTangentVec_le`, `two_mul_runtime_workGradientVec_le`), and the bounds for
  one tangent and one gradient are their cases `p = 1` and `q = 1`
  (`workTangentVec_one`, `workGradientVec_one`).
* `runtime_mul_attains`: the four bounds are attained.

## References

* A. Griewank, A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM, 2008, Chapter 4, pp. 75–88.
-/

public section

open Finset

namespace TauCeti
namespace AlgorithmicDifferentiation

/-! ### Work vectors -/

/-- The kinds of elementals in the four-component cost model: constants, additions and
subtractions, multiplications, and univariate nonlinear functions. -/
inductive ElementalKind
  /-- Setting a variable to a constant. -/
  | const
  /-- An addition or subtraction. -/
  | addSub
  /-- A multiplication. -/
  | mul
  /-- A univariate nonlinear function. -/
  | unary
  deriving DecidableEq

/-- The work `(moves, adds, mults, nlops)` of evaluating one elemental
(Griewank–Walther, (4.7), p. 75). -/
def workEval : ElementalKind → Fin 4 → ℕ
  | .const => ![1, 0, 0, 0]
  | .addSub => ![3, 1, 0, 0]
  | .mul => ![3, 0, 1, 0]
  | .unary => ![2, 0, 0, 1]

/-- The work `(moves, adds, mults, nlops)` of evaluating one elemental together with one tangent
(Griewank–Walther, (4.16), p. 81). -/
def workTangent : ElementalKind → Fin 4 → ℕ
  | .const => ![2, 0, 0, 0]
  | .addSub => ![6, 2, 0, 0]
  | .mul => ![6, 1, 3, 0]
  | .unary => ![4, 0, 1, 2]

/-- The work `(moves, adds, mults, nlops)` of evaluating one elemental together with `p` tangents
(Griewank–Walther, Table 4.15, p. 82). -/
def workTangentVec (p : ℕ) : ElementalKind → Fin 4 → ℕ
  | .const => ![1 + p, 0, 0, 0]
  | .addSub => ![3 + 3 * p, 1 + p, 0, 0]
  | .mul => ![3 + 3 * p, p, 1 + 2 * p, 0]
  | .unary => ![2 + 2 * p, 0, p, 2]

/-- The work `(moves, adds, mults, nlops)` of one elemental in a gradient evaluation, that is, in
the forward and the reverse sweep together (Griewank–Walther, (4.20), p. 84). -/
def workGradient : ElementalKind → Fin 4 → ℕ
  | .const => ![2, 0, 0, 0]
  | .addSub => ![9, 3, 0, 0]
  | .mul => ![11, 2, 3, 0]
  | .unary => ![7, 1, 1, 2]

/-- The work `(moves, adds, mults, nlops)` of one elemental in the evaluation of `q` adjoints at
once (Griewank–Walther, (4.22) and Table 4.18, p. 85). -/
def workGradientVec (q : ℕ) : ElementalKind → Fin 4 → ℕ
  | .const => ![1 + q, 0, 0, 0]
  | .addSub => ![3 + 6 * q, 1 + 2 * q, 0, 0]
  | .mul => ![5 + 6 * q, 2 * q, 1 + 2 * q, 0]
  | .unary => ![3 + 4 * q, q, q, 2]

/-- The table defining `workEval`. -/
theorem workEval_def (e : ElementalKind) :
    workEval e = match e with
      | .const => ![1, 0, 0, 0]
      | .addSub => ![3, 1, 0, 0]
      | .mul => ![3, 0, 1, 0]
      | .unary => ![2, 0, 0, 1] := by
  cases e <;> rw [workEval]

/-- The table defining `workTangent`. -/
theorem workTangent_def (e : ElementalKind) :
    workTangent e = match e with
      | .const => ![2, 0, 0, 0]
      | .addSub => ![6, 2, 0, 0]
      | .mul => ![6, 1, 3, 0]
      | .unary => ![4, 0, 1, 2] := by
  cases e <;> rw [workTangent]

/-- The table defining `workTangentVec`. -/
theorem workTangentVec_def (p : ℕ) (e : ElementalKind) :
    workTangentVec p e = match e with
      | .const => ![1 + p, 0, 0, 0]
      | .addSub => ![3 + 3 * p, 1 + p, 0, 0]
      | .mul => ![3 + 3 * p, p, 1 + 2 * p, 0]
      | .unary => ![2 + 2 * p, 0, p, 2] := by
  cases e <;> rw [workTangentVec]

/-- The table defining `workGradient`. -/
theorem workGradient_def (e : ElementalKind) :
    workGradient e = match e with
      | .const => ![2, 0, 0, 0]
      | .addSub => ![9, 3, 0, 0]
      | .mul => ![11, 2, 3, 0]
      | .unary => ![7, 1, 1, 2] := by
  cases e <;> rw [workGradient]

/-- The table defining `workGradientVec`. -/
theorem workGradientVec_def (q : ℕ) (e : ElementalKind) :
    workGradientVec q e = match e with
      | .const => ![1 + q, 0, 0, 0]
      | .addSub => ![3 + 6 * q, 1 + 2 * q, 0, 0]
      | .mul => ![5 + 6 * q, 2 * q, 1 + 2 * q, 0]
      | .unary => ![3 + 4 * q, q, q, 2] := by
  cases e <;> rw [workGradientVec]

/-- The work of a procedure on an evaluation trace: the sum of the work over its elementals. -/
def work (W : ElementalKind → Fin 4 → ℕ) (P : List ElementalKind) : Fin 4 → ℕ :=
  (P.map W).sum

/-- The defining formula of `work`. -/
theorem work_def (W : ElementalKind → Fin 4 → ℕ) (P : List ElementalKind) :
    work W P = (P.map W).sum :=
  (rfl)

/-- The empty trace needs no work. -/
@[simp]
theorem work_nil (W : ElementalKind → Fin 4 → ℕ) : work W [] = 0 := by
  rw [work_def, List.map_nil, List.sum_nil]

/-- The work on a trace is that on its first elemental plus that on the rest. -/
@[simp]
theorem work_cons (W : ElementalKind → Fin 4 → ℕ) (e : ElementalKind) (P : List ElementalKind) :
    work W (e :: P) = W e + work W P := by
  rw [work_def, work_def, List.map_cons, List.sum_cons]

/-- The work on a concatenation of traces is the sum of the work on them. -/
@[simp]
theorem work_append (W : ElementalKind → Fin 4 → ℕ) (P Q : List ElementalKind) :
    work W (P ++ Q) = work W P + work W Q := by
  rw [work_def, work_def, work_def, List.map_append, List.sum_append]

/-! ### Runtime -/

section Runtime

variable {R : Type*} [Semiring R]

/-- The runtime `∑ i, w i * u i` of a work vector `u` with the weights `w`
(Griewank–Walther, (4.8), p. 75). -/
def runtime (w : Fin 4 → R) (u : Fin 4 → ℕ) : R :=
  ∑ i, w i * u i

/-- The defining formula of `runtime`. -/
theorem runtime_def (w : Fin 4 → R) (u : Fin 4 → ℕ) : runtime w u = ∑ i, w i * u i :=
  (rfl)

/-- No work takes no time. -/
@[simp]
theorem runtime_zero (w : Fin 4 → R) : runtime w 0 = 0 := by
  simp [runtime_def]

/-- The runtime is additive in the work. -/
@[simp]
theorem runtime_add (w : Fin 4 → R) (u v : Fin 4 → ℕ) :
    runtime w (u + v) = runtime w u + runtime w v := by
  simp only [runtime_def, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

/-- The runtime of a work vector given by its four counts. -/
theorem runtime_vec (w : Fin 4 → R) (a b c d : ℕ) :
    runtime w ![a, b, c, d] = w 0 * a + w 1 * b + w 2 * c + w 3 * d := by
  simp [runtime_def, Fin.sum_univ_four]

/-- The runtime of the work on a trace is the sum of the runtimes of its elementals. -/
theorem runtime_work (w : Fin 4 → R) (W : ElementalKind → Fin 4 → ℕ) (P : List ElementalKind) :
    runtime w (work W P) = (P.map fun e ↦ runtime w (W e)).sum := by
  induction P with
  | nil => simp
  | cons e P ih => rw [work_cons, runtime_add, ih, List.map_cons, List.sum_cons]

/-- **Boundedness of additive tasks.** A bound on the runtime ratio of two procedures for every
kind of elemental holds for every trace (Griewank–Walther, Proposition 4.3, p. 78). -/
theorem runtime_work_le_of_forall [PartialOrder R] [IsOrderedAddMonoid R] {w : Fin 4 → R}
    {W W' : ElementalKind → Fin 4 → ℕ} {c : R}
    (h : ∀ e, runtime w (W e) ≤ c * runtime w (W' e)) (P : List ElementalKind) :
    runtime w (work W P) ≤ c * runtime w (work W' P) := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [work_cons, work_cons, runtime_add, runtime_add, mul_add]
    exact add_le_add (h e) ih

/-- Admissible runtime weights `w = (μ, 1, π, ν)`: `1 ≤ π ≤ μ` and `2π ≤ ν`. A multiplication costs
at least an addition and at most a memory move, and a nonlinear operation costs at least two
multiplications (Griewank–Walther, (4.11), p. 76). -/
structure IsRuntimeWeight [LE R] (w : Fin 4 → R) : Prop where
  /-- The weight of an addition is the unit of time. -/
  adds : w 1 = 1
  /-- A multiplication costs at most a memory move. -/
  mults_le_moves : w 2 ≤ w 0
  /-- A multiplication costs at least an addition. -/
  one_le_mults : 1 ≤ w 2
  /-- A nonlinear operation costs at least two multiplications. -/
  two_mults_le_nlops : 2 * w 2 ≤ w 3

end Runtime

/-! ### Bounds for tangents and gradients -/

/-- The table of one tangent is that of `p = 1` tangents. -/
theorem workTangentVec_one : workTangentVec 1 = workTangent := by
  funext e
  cases e <;> rfl

/-- The table of one gradient is that of `q = 1` adjoints. -/
theorem workGradientVec_one : workGradientVec 1 = workGradient := by
  funext e
  cases e <;> rfl

section Bounds

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {w : Fin 4 → R}

/-- For admissible weights and `p ≥ 1`, twice the cost of evaluating a trace together with `p`
tangents is at most `2 + 3p` evaluations; this is the bound `1 + 3p/2` without division. -/
theorem two_mul_runtime_workTangentVec_le (hw : IsRuntimeWeight w) {p : ℕ} (hp : 1 ≤ p)
    (P : List ElementalKind) :
    2 * runtime w (work (workTangentVec p) P) ≤ (2 + 3 * p) * runtime w (work workEval P) := by
  obtain ⟨h1, h20, h2, h3⟩ := hw
  have hp' : (1 : R) ≤ p := by exact_mod_cast hp
  have hμ : 0 ≤ p * (w 0 - w 2) := mul_nonneg (by linarith) (by linarith)
  have hπ : 0 ≤ p * (w 2 - 1) := mul_nonneg (by linarith) (by linarith)
  have hν : 0 ≤ (p - 1) * w 3 := mul_nonneg (by linarith) (by linarith)
  rw [runtime_work, runtime_work, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun e _ ↦ ?_
  cases e <;> simp only [workTangentVec_def, workEval_def, runtime_vec, h1] <;> push_cast <;>
    linarith

/-- For admissible weights and `q ≥ 1`, twice the cost of evaluating a trace together with `q`
adjoints is at most `3 + 5q` evaluations; this is the bound `3/2 + 5q/2` without division. -/
theorem two_mul_runtime_workGradientVec_le (hw : IsRuntimeWeight w) {q : ℕ} (hq : 1 ≤ q)
    (P : List ElementalKind) :
    2 * runtime w (work (workGradientVec q) P) ≤ (3 + 5 * q) * runtime w (work workEval P) := by
  obtain ⟨h1, h20, h2, h3⟩ := hw
  have hq' : (1 : R) ≤ q := by exact_mod_cast hq
  have hμ : 0 ≤ (q - 1) * (w 0 - w 2) := mul_nonneg (by linarith) (by linarith)
  have hπ : 0 ≤ (q - 1) * (w 2 - 1) := mul_nonneg (by linarith) (by linarith)
  have hν : 0 ≤ (q - 1) * (w 3 - 2 * w 2) := mul_nonneg (by linarith) (by linarith)
  rw [runtime_work, runtime_work, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun e _ ↦ ?_
  cases e <;> simp only [workGradientVec_def, workEval_def, runtime_vec, h1] <;> push_cast <;>
    linarith

/-- **The cheap gradient principle.** For admissible weights, evaluating a trace together with its
gradient costs at most `4` evaluations (Griewank–Walther, (4.21), p. 85, and Rule 8, p. 88). -/
theorem runtime_workGradient_le (hw : IsRuntimeWeight w) (P : List ElementalKind) :
    runtime w (work workGradient P) ≤ 4 * runtime w (work workEval P) := by
  have h := two_mul_runtime_workGradientVec_le hw le_rfl P
  rw [workGradientVec_one, Nat.cast_one] at h
  linarith

end Bounds

section FieldBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {w : Fin 4 → K}

/-- For admissible weights and `p ≥ 1`, evaluating a trace together with `p` tangents costs at most
`1 + 3p/2` evaluations (Griewank–Walther, (4.18), p. 82). -/
theorem runtime_workTangentVec_le (hw : IsRuntimeWeight w) {p : ℕ} (hp : 1 ≤ p)
    (P : List ElementalKind) :
    runtime w (work (workTangentVec p) P) ≤ (1 + 3 * p / 2) * runtime w (work workEval P) := by
  have h := two_mul_runtime_workTangentVec_le hw hp P
  linarith

/-- **Tangents.** For admissible weights, evaluating a trace together with one tangent costs at
most `5/2` evaluations (Griewank–Walther, (4.17), p. 82). -/
theorem runtime_workTangent_le (hw : IsRuntimeWeight w) (P : List ElementalKind) :
    runtime w (work workTangent P) ≤ 5 / 2 * runtime w (work workEval P) := by
  have h := runtime_workTangentVec_le hw le_rfl P
  rw [workTangentVec_one, Nat.cast_one] at h
  linarith

/-- For admissible weights and `q ≥ 1`, evaluating a trace together with `q` adjoints costs at most
`3/2 + 5q/2` evaluations (Griewank–Walther, (4.23), p. 85). -/
theorem runtime_workGradientVec_le (hw : IsRuntimeWeight w) {q : ℕ} (hq : 1 ≤ q)
    (P : List ElementalKind) :
    runtime w (work (workGradientVec q) P) ≤
      (3 / 2 + 5 * q / 2) * runtime w (work workEval P) := by
  have h := two_mul_runtime_workGradientVec_le hw hq P
  linarith

end FieldBounds

/-- **Sharpness.** A single multiplication attains the four bounds at the admissible weights
`w = (1, 1, 1, 2)`. -/
theorem runtime_mul_attains {K : Type*} [Field K] [Preorder K] (p q : ℕ) :
    IsRuntimeWeight (![1, 1, 1, 2] : Fin 4 → K) ∧
    runtime (![1, 1, 1, 2] : Fin 4 → K) (work workTangent [.mul]) =
      5 / 2 * runtime ![1, 1, 1, 2] (work workEval [.mul]) ∧
    runtime (![1, 1, 1, 2] : Fin 4 → K) (work (workTangentVec p) [.mul]) =
      (1 + 3 * p / 2) * runtime ![1, 1, 1, 2] (work workEval [.mul]) ∧
    runtime (![1, 1, 1, 2] : Fin 4 → K) (work workGradient [.mul]) =
      4 * runtime ![1, 1, 1, 2] (work workEval [.mul]) ∧
    runtime (![1, 1, 1, 2] : Fin 4 → K) (work (workGradientVec q) [.mul]) =
      (3 / 2 + 5 * q / 2) * runtime ![1, 1, 1, 2] (work workEval [.mul]) := by
  -- this holds also in characteristic `2`, where both sides vanish
  have h (x : K) : x / 2 * 4 = 2 * x := by
    rcases eq_or_ne (2 : K) 0 with h0 | h0
    · linear_combination (2 * (x / 2) - x) * h0
    · field_simp
      ring
  refine ⟨⟨by simp, by simp, by simp, by simp⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [work_cons, work_nil, add_zero, workEval_def, workTangent_def, workTangentVec_def,
      workGradient_def, workGradientVec_def, runtime_vec, Matrix.cons_val]
  · linear_combination -h 5
  · push_cast
    linear_combination -h (3 * p)
  · push_cast
    ring
  · push_cast
    linear_combination -h 3 - h (5 * q)

end AlgorithmicDifferentiation
end TauCeti
