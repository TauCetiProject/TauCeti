/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Lagrange

/-!
# The Lebesgue function and the Lebesgue constant

For nodes `v i`, `i ∈ s`, with Lagrange basis polynomials `ℓᵢ = Lagrange.basis s v i`, the
*Lebesgue function* is `λ(x) = ∑ᵢ |ℓᵢ(x)|` (`TauCeti.lebesgueFunction`) and the *Lebesgue
constant* `Λ` on `[a, b]` is its supremum over `[a, b]` (`TauCeti.lebesgueConstant`). Since the
interpolant of values `rᵢ` is `∑ᵢ rᵢ ℓᵢ`, the Lebesgue function bounds the amplification of the
data by interpolation at each point.

The main result identifies `Λ` with the norm of the interpolation operator on `C([a, b], ℝ)`: for
nodes in `[a, b]`, the interpolant of every `f` has sup norm at most `Λ ‖f‖`, and some `f` with
`‖f‖ ≤ 1` has an interpolant of norm exactly `Λ`. This is the quantity through which the
interpolation error is compared with the best approximation (Lebesgue's inequality), and whose
growth for equally spaced and for Chebyshev points measures the stability of interpolation at
these nodes.

Labels need not be distinct: if two labels of `s` name the same point, both their basis
polynomials vanish (`Lagrange.basis_eq_zero_iff`).

## Main declarations

* `TauCeti.lebesgueFunction`: the Lebesgue function `x ↦ ∑ᵢ |ℓᵢ(x)|`.
* `TauCeti.lebesgueConstant`: its supremum over `[a, b]`.
* `TauCeti.lebesgueFunction_le_lebesgueConstant`, `TauCeti.lebesgueConstant_le`,
  `TauCeti.exists_lebesgueFunction_eq_lebesgueConstant`: the Lebesgue constant bounds the
  Lebesgue function on `[a, b]`, is the least such bound, and is attained there.
* `TauCeti.abs_eval_interpolate_le_mul_lebesgueFunction`: data bounded by `M` have an interpolant
  of absolute value at most `M λ(x)` at `x`.
* `TauCeti.norm_toContinuousMapOn_interpolate_le`: `‖p_f‖ ≤ Λ ‖f‖` on `[a, b]`.
* `TauCeti.norm_interpolate_le_and_exists_eq`: `Λ` is the norm of the interpolation operator on
  `C([a, b], ℝ)`.

## References

* Q. Sun, *Elementary Approximation Theory*, lecture notes (2011), §3.7, eqs. (3.7.2)–(3.7.3):
  the Lebesgue function and constant.
* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260: the Lebesgue constant as the norm of the
  interpolation operator.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Set

variable {ι : Type*} [DecidableEq ι]

/-- The Lebesgue function `x ↦ ∑ᵢ |ℓᵢ(x)|` of the nodes `v i`, `i ∈ s`, where
`ℓᵢ = Lagrange.basis s v i` are the Lagrange basis polynomials. -/
def lebesgueFunction (s : Finset ι) (v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, |(Lagrange.basis s v i).eval x|

/-- The Lebesgue constant of the nodes `v i`, `i ∈ s`, on `[a, b]`: the supremum of the Lebesgue
function over `[a, b]`. It is `0` when `[a, b]` is empty. -/
def lebesgueConstant (a b : ℝ) (s : Finset ι) (v : ι → ℝ) : ℝ :=
  sSup (lebesgueFunction s v '' Icc a b)

/-- The defining formula of `lebesgueFunction`. -/
theorem lebesgueFunction_def (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction s v x = ∑ i ∈ s, |(Lagrange.basis s v i).eval x| :=
  (rfl)

/-- The defining formula of `lebesgueConstant`. -/
theorem lebesgueConstant_def (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    lebesgueConstant a b s v = sSup (lebesgueFunction s v '' Icc a b) :=
  (rfl)

/-- Without nodes the Lebesgue function vanishes. -/
@[simp]
theorem lebesgueFunction_empty (v : ι → ℝ) (x : ℝ) : lebesgueFunction ∅ v x = 0 := by
  simp [lebesgueFunction_def]

/-- The Lebesgue function is nonnegative. -/
theorem lebesgueFunction_nonneg (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    0 ≤ lebesgueFunction s v x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The Lebesgue function is continuous. -/
@[fun_prop]
theorem continuous_lebesgueFunction (s : Finset ι) (v : ι → ℝ) :
    Continuous (lebesgueFunction s v) :=
  continuous_finsetSum _ fun i _ => (Lagrange.basis s v i).continuous.abs

/-- The Lebesgue function is bounded above on `[a, b]`. -/
theorem bddAbove_lebesgueFunction_image_Icc (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    BddAbove (lebesgueFunction s v '' Icc a b) :=
  isCompact_Icc.bddAbove_image (continuous_lebesgueFunction s v).continuousOn

/-- Without nodes the Lebesgue constant vanishes. -/
@[simp]
theorem lebesgueConstant_empty (a b : ℝ) (v : ι → ℝ) : lebesgueConstant a b ∅ v = 0 := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · simp [lebesgueConstant_def, h]
  · simp [lebesgueConstant_def, h.image_const]

/-- The Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    0 ≤ lebesgueConstant a b s v :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ => hx ▸ lebesgueFunction_nonneg s v x

/-- On `[a, b]` the Lebesgue function is at most the Lebesgue constant. -/
theorem lebesgueFunction_le_lebesgueConstant {a b : ℝ} (s : Finset ι) (v : ι → ℝ) {x : ℝ}
    (hx : x ∈ Icc a b) : lebesgueFunction s v x ≤ lebesgueConstant a b s v :=
  le_csSup (bddAbove_lebesgueFunction_image_Icc a b s v) (mem_image_of_mem _ hx)

/-- The Lebesgue constant is at most every nonnegative bound of the Lebesgue function on
`[a, b]`. -/
theorem lebesgueConstant_le {a b : ℝ} {s : Finset ι} {v : ι → ℝ} {c : ℝ}
    (h : ∀ x ∈ Icc a b, lebesgueFunction s v x ≤ c) (hc : 0 ≤ c) :
    lebesgueConstant a b s v ≤ c :=
  Real.sSup_le (forall_mem_image.2 h) hc

/-- On a nonempty interval the Lebesgue constant is a value of the Lebesgue function. -/
theorem exists_lebesgueFunction_eq_lebesgueConstant {a b : ℝ} (hab : a ≤ b) (s : Finset ι)
    (v : ι → ℝ) : ∃ x ∈ Icc a b, lebesgueFunction s v x = lebesgueConstant a b s v := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab)
    (continuous_lebesgueFunction s v).continuousOn
  exact ⟨x, hx, (IsGreatest.csSup_eq
    ⟨mem_image_of_mem _ hx, forall_mem_image.2 (isMaxOn_iff.1 hmax)⟩).symm⟩

/-- If the data are bounded by `M` at the nodes, their interpolant at `x` has absolute value at
most `M` times the Lebesgue function at `x`. -/
theorem abs_eval_interpolate_le_mul_lebesgueFunction (s : Finset ι) (v : ι → ℝ) {r : ι → ℝ}
    {M : ℝ} (hr : ∀ i ∈ s, |r i| ≤ M) (x : ℝ) :
    |(Lagrange.interpolate s v r).eval x| ≤ M * lebesgueFunction s v x := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, lebesgueFunction_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [eval_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hr i hi) (abs_nonneg _)

/-- Interpolation at nodes of `[a, b]` multiplies sup norms on `[a, b]` by at most the Lebesgue
constant: `‖p_f‖ ≤ Λ ‖f‖`. -/
theorem norm_toContinuousMapOn_interpolate_le {a b : ℝ} (s : Finset ι) (v : ι → Icc a b)
    (f : C(Icc a b, ℝ)) :
    ‖(Lagrange.interpolate s (fun i => (v i : ℝ)) (fun i => f (v i))).toContinuousMapOn
        (Icc a b)‖ ≤ lebesgueConstant a b s (fun i => (v i : ℝ)) * ‖f‖ := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (lebesgueConstant_nonneg ..) (norm_nonneg f))).2 fun x => ?_
  rw [toContinuousMapOn_apply, toContinuousMap_apply, Real.norm_eq_abs, mul_comm]
  refine (abs_eval_interpolate_le_mul_lebesgueFunction s _
    (fun i _ => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm (v i))) x).trans ?_
  exact mul_le_mul_of_nonneg_left (lebesgueFunction_le_lebesgueConstant s _ x.property)
    (norm_nonneg f)

/-- The sign data at the node points: `-1` at a point carrying a label `i` with `ℓᵢ(x) < 0`,
and `1` elsewhere. -/
private def signAt (s : Finset ι) (v : ι → ℝ) (x y : ℝ) : ℝ :=
  open scoped Classical in
  if ∃ i ∈ s, v i = y ∧ (Lagrange.basis s v i).eval x < 0 then -1 else 1

private theorem abs_signAt (s : Finset ι) (v : ι → ℝ) (x y : ℝ) : |signAt s v x y| = 1 := by
  unfold signAt
  split_ifs <;> simp

/-- At a node, the sign data turn `ℓᵢ(x)` into `|ℓᵢ(x)|`: if the sign is `-1` while
`ℓᵢ(x) ≥ 0`, another label names the same point, so `ℓᵢ = 0`. -/
private theorem signAt_mul_eval_basis (s : Finset ι) (v : ι → ℝ) (x : ℝ) {i : ι} (hi : i ∈ s) :
    signAt s v x (v i) * (Lagrange.basis s v i).eval x = |(Lagrange.basis s v i).eval x| := by
  unfold signAt
  split_ifs with h
  · obtain ⟨j, hj, hji, hneg⟩ := h
    rcases lt_or_ge ((Lagrange.basis s v i).eval x) 0 with hlt | hge
    · rw [abs_of_neg hlt, neg_one_mul]
    · have hji' : j ≠ i := by rintro rfl; exact (hneg.trans_le hge).false
      simp [Lagrange.basis_eq_zero_iff.2 ⟨j, hj, hji', hji⟩]
  · push Not at h
    rw [one_mul, abs_of_nonneg (h i hi rfl)]

/-- A continuous function on `[a, b]` with values in `[-1, 1]` taking the sign data at the node
points: the interpolant of the signs at the distinct node points, clamped to `[-1, 1]`. -/
private def signFunction {a b : ℝ} (s : Finset ι) (v : ι → Icc a b) (x : ℝ) : C(Icc a b, ℝ) :=
  let q := Lagrange.interpolate (s.image fun i => (v i : ℝ)) id
    (signAt s (fun i => (v i : ℝ)) x)
  ⟨fun y => max (-1) (min 1 (q.eval (y : ℝ))), by fun_prop⟩

private theorem norm_signFunction_le {a b : ℝ} (s : Finset ι) (v : ι → Icc a b) (x : ℝ) :
    ‖signFunction s v x‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun y => ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [signFunction, ContinuousMap.coe_mk]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem signFunction_apply_node {a b : ℝ} (s : Finset ι) (v : ι → Icc a b) (x : ℝ)
    {i : ι} (hi : i ∈ s) :
    signFunction s v x (v i) = signAt s (fun i => (v i : ℝ)) x (v i) := by
  have hnode := Lagrange.eval_interpolate_at_node (v := id) (signAt s (fun i => (v i : ℝ)) x)
    (injOn_id _) (Finset.mem_image_of_mem (fun i => (v i : ℝ)) hi)
  simp only [signFunction, ContinuousMap.coe_mk, id] at hnode ⊢
  rw [hnode]
  rcases abs_eq (zero_le_one' ℝ) |>.1 (abs_signAt s (fun i => (v i : ℝ)) x (v i)) with h | h <;>
    rw [h] <;> norm_num

/-- The Lebesgue constant is the norm of the interpolation operator on `C([a, b], ℝ)`:
interpolation at nodes of `[a, b]` multiplies sup norms by at most `Λ`, and some `f` with
`‖f‖ ≤ 1` has an interpolant of norm exactly `Λ`. -/
theorem norm_interpolate_le_and_exists_eq {a b : ℝ} (s : Finset ι) (v : ι → Icc a b) :
    (∀ f : C(Icc a b, ℝ),
      ‖(Lagrange.interpolate s (fun i => (v i : ℝ)) (fun i => f (v i))).toContinuousMapOn
          (Icc a b)‖ ≤ lebesgueConstant a b s (fun i => (v i : ℝ)) * ‖f‖) ∧
    ∃ f : C(Icc a b, ℝ), ‖f‖ ≤ 1 ∧
      ‖(Lagrange.interpolate s (fun i => (v i : ℝ)) (fun i => f (v i))).toContinuousMapOn
          (Icc a b)‖ = lebesgueConstant a b s (fun i => (v i : ℝ)) := by
  refine ⟨norm_toContinuousMapOn_interpolate_le s v, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · exact ⟨0, by simp, by rw [lebesgueConstant_empty, norm_eq_zero]; ext; simp⟩
  -- A node lies in `[a, b]`, so the Lebesgue function attains `Λ` at some `x ∈ [a, b]`.
  obtain ⟨x, hx, hΛ⟩ := exists_lebesgueFunction_eq_lebesgueConstant
    (nonempty_Icc.1 ⟨_, (v i₀).property⟩) s (fun i => (v i : ℝ))
  set f := signFunction s v x
  refine ⟨f, norm_signFunction_le s v x, le_antisymm ?_ ?_⟩
  · exact (norm_toContinuousMapOn_interpolate_le s v f).trans
      (mul_le_of_le_one_right (lebesgueConstant_nonneg ..) (norm_signFunction_le s v x))
  -- At `x` the interpolant of the signs is `∑ᵢ |ℓᵢ(x)| = Λ`.
  have heval : (Lagrange.interpolate s (fun i => (v i : ℝ)) (fun i => f (v i))).eval x =
      lebesgueConstant a b s (fun i => (v i : ℝ)) := by
    rw [← hΛ, Lagrange.interpolate_apply, eval_finsetSum, lebesgueFunction_def]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_C_mul, signFunction_apply_node s v x hi, signAt_mul_eval_basis _ _ _ hi]
  have hle := ContinuousMap.norm_coe_le_norm
    ((Lagrange.interpolate s (fun i => (v i : ℝ)) (fun i => f (v i))).toContinuousMapOn
      (Icc a b)) ⟨x, hx⟩
  rwa [toContinuousMapOn_apply, toContinuousMap_apply, Real.norm_eq_abs, heval,
    abs_of_nonneg (lebesgueConstant_nonneg ..)] at hle

end TauCeti
