/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Polynomial.BestApproximation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Lebesgue functions, Lebesgue constants and Lebesgue's inequality

For a finite set of nodes `v i`, `i ∈ s`, with Lagrange basis polynomials
`ℓᵢ = Lagrange.basis s v i`, the *Lebesgue function* `TauCeti.lebesgueFunction s v` is
`x ↦ ∑ᵢ |ℓᵢ(x)|`, and the *Lebesgue constant* `TauCeti.lebesgueConstant a b s v`, written `Λ`, is
its supremum over `[a, b]`. The Lebesgue function is continuous, so on a nonempty interval the
supremum is a maximum (`TauCeti.exists_lebesgueFunction_eq_lebesgueConstant`).

The value at `x` of the interpolating polynomial of values bounded by `C` is at most
`λ(x) C` (`TauCeti.abs_eval_interpolate_le`), so interpolation at nodes of `[a, b]`, seen as an
operator on `C(Set.Icc a b, ℝ)`, has norm at most `Λ`
(`TauCeti.norm_interpolate_toContinuousMapOn_le`). Since interpolation at `#s` distinct nodes
reproduces every polynomial of degree less than `#s`, this gives *Lebesgue's inequality*
(`TauCeti.norm_sub_interpolate_le`): the interpolant `p` of `f` at `n + 1` (or more) distinct nodes
of `[a, b]` satisfies `‖f - p‖ ≤ (1 + Λ) Eₙ(f)`, where `Eₙ(f) = TauCeti.bestApproxError a b n f`
is the error of best uniform approximation by polynomials of degree at most `n`. So
interpolation is within the factor `1 + Λ` of best approximation.

## Main declarations

* `TauCeti.lebesgueFunction`: the Lebesgue function `x ↦ ∑ᵢ |ℓᵢ(x)|` of the nodes.
* `TauCeti.lebesgueConstant`: its supremum `Λ` over `[a, b]`.
* `TauCeti.one_le_lebesgueFunction`, `TauCeti.one_le_lebesgueConstant`: for distinct nodes the
  Lebesgue function is at least `1`, with equality at the nodes
  (`TauCeti.lebesgueFunction_at_node`).
* `TauCeti.norm_interpolate_toContinuousMapOn_le`: `‖I g‖ ≤ Λ ‖g‖` for interpolation `I` at nodes
  of `[a, b]`.
* `TauCeti.norm_sub_interpolate_le`: Lebesgue's inequality `‖f - p‖ ≤ (1 + Λ) Eₙ(f)`.
* `TauCeti.abs_eval_le_lebesgueConstant_mul_sum_abs_eval`: a polynomial of degree less than the
  number of nodes is bounded on `[a, b]` by `Λ ∑ᵢ |q(a + vᵢ (b - a))|`, with `Λ` the Lebesgue
  constant of the nodes on `[0, 1]`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), §3.7: eqs. (3.7.2) and
  (3.7.3) for the Lebesgue function and constant, Theorem 3.7.1 for Lebesgue's inequality.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} {a b : ℝ}

/-! ### The Lebesgue function -/

/-- The Lebesgue function `x ↦ ∑ᵢ |ℓᵢ(x)|` of the nodes `v i`, `i ∈ s`, where
`ℓᵢ = Lagrange.basis s v i` are the Lagrange basis polynomials. -/
def lebesgueFunction (s : Finset ι) (v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, |(Lagrange.basis s v i).eval x|

theorem lebesgueFunction_def (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction s v x = ∑ i ∈ s, |(Lagrange.basis s v i).eval x| :=
  (rfl)

theorem lebesgueFunction_nonneg (x : ℝ) : 0 ≤ lebesgueFunction s v x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[fun_prop]
theorem continuous_lebesgueFunction : Continuous (lebesgueFunction s v) :=
  continuous_finsetSum _ fun _ _ ↦ (Polynomial.continuous _).abs

/-- Without nodes, the Lebesgue function vanishes. -/
@[simp]
theorem lebesgueFunction_empty (v : ι → ℝ) (x : ℝ) : lebesgueFunction ∅ v x = 0 := by
  simp [lebesgueFunction_def]

/-- With one node, the Lebesgue function is `1` everywhere. -/
@[simp]
theorem lebesgueFunction_singleton (i : ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction {i} v x = 1 := by
  simp [lebesgueFunction_def]

/-- At a node, the Lebesgue function of distinct nodes is `1`. -/
@[simp]
theorem lebesgueFunction_at_node (hv : InjOn v s) {i : ι} (hi : i ∈ s) :
    lebesgueFunction s v (v i) = 1 := by
  rw [lebesgueFunction_def, ← Finset.add_sum_erase _ _ hi, Lagrange.eval_basis_self hv hi,
    abs_one, add_eq_left]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1 hi, abs_zero]

/-- The Lagrange basis polynomials of distinct nodes sum to `1`, so their absolute values sum to
at least `1`: the Lebesgue function of a nonempty set of distinct nodes is at least `1`. -/
theorem one_le_lebesgueFunction (hv : InjOn v s) (hs : s.Nonempty) (x : ℝ) :
    1 ≤ lebesgueFunction s v x :=
  calc (1 : ℝ) = |(∑ i ∈ s, Lagrange.basis s v i).eval x| := by
        rw [Lagrange.sum_basis hv hs, eval_one, abs_one]
    _ ≤ lebesgueFunction s v x := by
        rw [eval_finsetSum, lebesgueFunction_def]
        exact Finset.abs_sum_le_sum_abs _ _

/-- The interpolating polynomial of values bounded by `C` is bounded by `C` times the Lebesgue
function. -/
theorem abs_eval_interpolate_le {r : ι → ℝ} {C : ℝ} (hr : ∀ i ∈ s, |r i| ≤ C) (x : ℝ) :
    |(Lagrange.interpolate s v r).eval x| ≤ lebesgueFunction s v x * C := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, lebesgueFunction_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [eval_mul, eval_C, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hr i hi) (abs_nonneg _)

/-! ### The Lebesgue constant -/

/-- The Lebesgue constant `Λ` of the nodes `v i`, `i ∈ s`, on `[a, b]`: the supremum of the
Lebesgue function over `[a, b]`. It is `0` when `[a, b]` is empty. -/
def lebesgueConstant (a b : ℝ) (s : Finset ι) (v : ι → ℝ) : ℝ :=
  sSup (lebesgueFunction s v '' Icc a b)

theorem lebesgueConstant_def (a b : ℝ) (s : Finset ι) (v : ι → ℝ) :
    lebesgueConstant a b s v = sSup (lebesgueFunction s v '' Icc a b) :=
  (rfl)

theorem bddAbove_lebesgueFunction_image : BddAbove (lebesgueFunction s v '' Icc a b) :=
  isCompact_Icc.bddAbove_image continuous_lebesgueFunction.continuousOn

theorem lebesgueFunction_le_lebesgueConstant {x : ℝ} (hx : x ∈ Icc a b) :
    lebesgueFunction s v x ≤ lebesgueConstant a b s v :=
  le_csSup bddAbove_lebesgueFunction_image (mem_image_of_mem _ hx)

theorem lebesgueConstant_nonneg : 0 ≤ lebesgueConstant a b s v :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact lebesgueFunction_nonneg x)

/-- A nonnegative bound for the Lebesgue function on `[a, b]` bounds the Lebesgue constant, and
conversely. -/
theorem lebesgueConstant_le_iff {C : ℝ} (hC : 0 ≤ C) :
    lebesgueConstant a b s v ≤ C ↔ ∀ x ∈ Icc a b, lebesgueFunction s v x ≤ C :=
  ⟨fun h _ hx ↦ (lebesgueFunction_le_lebesgueConstant hx).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC⟩

/-- On a nonempty interval, the Lebesgue constant is the largest value of the Lebesgue function. -/
theorem exists_lebesgueFunction_eq_lebesgueConstant (hab : a ≤ b) :
    ∃ x ∈ Icc a b, lebesgueFunction s v x = lebesgueConstant a b s v :=
  (isCompact_Icc.image continuous_lebesgueFunction).sSup_mem ((nonempty_Icc.mpr hab).image _)

/-- On a nonempty interval, the Lebesgue constant of a nonempty set of distinct nodes is at
least `1`. -/
theorem one_le_lebesgueConstant (hv : InjOn v s) (hs : s.Nonempty) (hab : a ≤ b) :
    1 ≤ lebesgueConstant a b s v :=
  (one_le_lebesgueFunction hv hs a).trans
    (lebesgueFunction_le_lebesgueConstant (left_mem_Icc.mpr hab))

/-- On a nonempty interval, the Lebesgue constant of one node is `1`. -/
theorem lebesgueConstant_singleton (i : ι) (v : ι → ℝ) (hab : a ≤ b) :
    lebesgueConstant a b {i} v = 1 := by
  simp [lebesgueConstant_def, (nonempty_Icc.mpr hab).image_const]

/-- **Bound by the values at affinely mapped nodes.** For distinct nodes `v i`, `i ∈ s`, every
real polynomial `q` of degree less than `#s` satisfies `|q(x)| ≤ Λ ∑ᵢ |q(a + vᵢ (b - a))|` for
`x ∈ [a, b]`, on every interval with `a < b`, where `Λ` is the Lebesgue constant of the nodes on
`[0, 1]`. -/
theorem abs_eval_le_lebesgueConstant_mul_sum_abs_eval (hv : InjOn v s) (hab : a < b) {q : ℝ[X]}
    (hq : q.degree < s.card) {x : ℝ} (hx : x ∈ Icc a b) :
    |q.eval x| ≤ lebesgueConstant 0 1 s v * ∑ i ∈ s, |q.eval (a + v i * (b - a))| := by
  have hba : 0 < b - a := sub_pos.2 hab
  -- `r(y) = q(a + y (b - a))`, the polynomial `q` in the coordinate of `[0, 1]`
  set r := q.comp (C (b - a) * X + C a)
  have hr (y : ℝ) : r.eval y = q.eval (a + y * (b - a)) := by
    simp only [r, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  have hdeg : r.degree < s.card := by
    rw [degree_comp (by rw [degree_linear hba.ne']; exact one_pos), degree_linear hba.ne', mul_one]
    exact hq
  set y := (x - a) / (b - a)
  have hy : y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hx.1) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
  have hxy : q.eval x = r.eval y := by
    rw [hr, div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  rw [hxy, Lagrange.eq_interpolate hv hdeg]
  refine (abs_eval_interpolate_le (fun i hi ↦ ?_) y).trans <|
    mul_le_mul_of_nonneg_right (lebesgueFunction_le_lebesgueConstant hy)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [hr]
  exact Finset.single_le_sum (f := fun i ↦ |q.eval (a + v i * (b - a))|)
    (fun _ _ ↦ abs_nonneg _) hi

/-! ### Lebesgue's inequality -/

/-- Interpolation at nodes of `[a, b]` has norm at most the Lebesgue constant as an operator on
`C(Set.Icc a b, ℝ)`: the interpolating polynomial `I g` of `g` satisfies `‖I g‖ ≤ Λ ‖g‖`. -/
theorem norm_interpolate_toContinuousMapOn_le {v : ι → Icc a b} (g : C(Icc a b, ℝ)) :
    ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ g (v i))).toContinuousMapOn
        (Icc a b)‖ ≤ lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg lebesgueConstant_nonneg (norm_nonneg g))).mpr
    fun x ↦ ?_
  rw [toContinuousMapOn_apply, Real.norm_eq_abs]
  refine (abs_eval_interpolate_le (fun i _ ↦ ?_) x).trans
    (mul_le_mul_of_nonneg_right (lebesgueFunction_le_lebesgueConstant x.property) (norm_nonneg g))
  simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (v i)

/-- Interpolation at the distinct nodes `v i`, `i ∈ s`, of `[a, b]` is within the factor `1 + Λ`
of the distance from `f` to any polynomial `q` of degree less than `#s`. -/
theorem norm_sub_interpolate_le_mul_norm_sub {v : ι → Icc a b}
    (hv : InjOn (fun i ↦ (v i : ℝ)) s) (f : C(Icc a b, ℝ)) {q : ℝ[X]} (hq : q.degree < s.card) :
    ‖f - (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
        (Icc a b)‖ ≤
      (1 + lebesgueConstant a b s (fun i ↦ (v i : ℝ))) *
        ‖f - q.toContinuousMapOn (Icc a b)‖ := by
  set g := f - q.toContinuousMapOn (Icc a b)
  -- Interpolation reproduces `q`, so `I f = I g + q` and `f - I f = g - I g`.
  have hI : Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i)) =
      Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ g (v i)) + q := by
    have hg : (fun i ↦ g (v i)) = (fun i ↦ f (v i)) - fun i ↦ q.eval (v i : ℝ) := by
      ext i
      simp [g]
    rw [hg, map_sub, ← Lagrange.eq_interpolate hv hq, sub_add_cancel]
  have hsub : f - (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
      (Icc a b) =
      g - (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ g (v i))).toContinuousMapOn
        (Icc a b) := by
    ext x
    rw [hI]
    simp only [g, sub_apply, toContinuousMapOn_apply, toContinuousMap_apply,
      eval_add]
    ring
  have hIg := norm_interpolate_toContinuousMapOn_le (s := s) (v := v) g
  rw [hsub]
  linarith [norm_sub_le g
    ((Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ g (v i))).toContinuousMapOn (Icc a b))]

/-- **Lebesgue's inequality.** If `p` is the interpolating polynomial of `f ∈ C(Set.Icc a b, ℝ)`
at distinct nodes `v i`, `i ∈ s`, of `[a, b]`, and there are more than `n` nodes, then
`‖f - p‖ ≤ (1 + Λ) Eₙ(f)`, where `Λ` is the Lebesgue constant of the nodes on `[a, b]` and `Eₙ(f)`
is the error of best uniform approximation by polynomials of degree at most `n`. With exactly
`n + 1` nodes, `p` has degree at most `n`. -/
theorem norm_sub_interpolate_le {n : ℕ} (hn : n < s.card) {v : ι → Icc a b}
    (hv : InjOn (fun i ↦ (v i : ℝ)) s) (f : C(Icc a b, ℝ)) :
    ‖f - (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
        (Icc a b)‖ ≤
      (1 + lebesgueConstant a b s (fun i ↦ (v i : ℝ))) * bestApproxError a b n f := by
  obtain ⟨q, hq, hqE⟩ := exists_norm_sub_eq_bestApproxError (n := n) f
  rw [← hqE]
  exact norm_sub_interpolate_le_mul_norm_sub hv f
    (degree_le_natDegree.trans_lt (by exact_mod_cast hq.trans_lt hn))

end TauCeti
