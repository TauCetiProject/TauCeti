/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Polynomial.BestApproximation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Lagrange

/-!
# Lebesgue functions, Lebesgue constants and Lebesgue's inequality

For a finite set of nodes `v i`, `i ∈ s`, with Lagrange basis polynomials
`ℓᵢ = Lagrange.basis s v i`, the *Lebesgue function* `TauCeti.lebesgueFunction s v` is
`x ↦ ∑ᵢ |ℓᵢ(x)|`, and the *Lebesgue constant* `TauCeti.lebesgueConstant a b s v`, written `Λ`, is
its supremum over `[a, b]`. The Lebesgue function is continuous, so on a nonempty interval the
supremum is a maximum (`TauCeti.exists_lebesgueFunction_eq_lebesgueConstant`).
If `y` is at least as far from each node as `x` is, then `λ(x) ≤ λ(y)`.

The value at `x` of the interpolating polynomial of values bounded by `C` is at most
`λ(x) C` (`TauCeti.abs_eval_interpolate_le`), so interpolation at nodes of `[a, b]`, seen as an
operator on `C(Set.Icc a b, ℝ)`, has norm at most `Λ`
(`TauCeti.norm_interpolate_toContinuousMapOn_le`). Since interpolation at `#s` distinct nodes
reproduces every polynomial of degree less than `#s`, this gives *Lebesgue's inequality*
(`TauCeti.norm_sub_interpolate_le`): the interpolant `p` of `f` at `n + 1` (or more) distinct nodes
of `[a, b]` satisfies `‖f - p‖ ≤ (1 + Λ) Eₙ(f)`, where `Eₙ(f) = TauCeti.bestApproxError a b n f`
is the error of best uniform approximation by polynomials of degree at most `n`. So
interpolation is within the factor `1 + Λ` of best approximation.

The bound `‖I g‖ ≤ Λ ‖g‖` is sharp: some `g` with `‖g‖ ≤ 1` has an interpolant of norm exactly
`Λ`, so `Λ` is the norm of the interpolation operator
(`TauCeti.norm_interpolate_le_and_exists_eq`). Such a `g` takes at each node the sign of its
Lagrange basis polynomial at a point where the Lebesgue function attains `Λ`. Labels need not be
distinct: if two labels of `s` name the same point, both their basis polynomials vanish
(`Lagrange.basis_eq_zero_iff`), so the sign chosen there does not matter.

If `d + 1` nodes in `[a,b]` have pairwise distances at least `η (b - a)` for `η > 0`,
each basis polynomial has absolute value at most `η⁻¹ ^ d` on the interval. The Lebesgue
function is at most `(d + 1) η⁻¹ ^ d`. A polynomial of degree at most `d` with absolute
values at most `M` at the nodes has absolute value at most `(d + 1) M η⁻¹ ^ d` throughout.

## Main declarations

* `TauCeti.abs_eval_basis_le_of_separated` bounds each basis polynomial for separated nodes.
* `TauCeti.lebesgueFunction_le_of_separated` bounds the sum of their absolute values.
* `TauCeti.abs_eval_le_of_separated` extends the bound at the nodes to the interval.

* `TauCeti.lebesgueFunction`: the Lebesgue function `x ↦ ∑ᵢ |ℓᵢ(x)|` of the nodes.
* `TauCeti.lebesgueFunction_le_of_abs_sub_le` compares values by distances to the nodes.
* `TauCeti.lebesgueFunction_mul_add`: invariance under nonconstant affine maps of the nodes and the
  point.
* `TauCeti.lebesgueFunction_zero`: the explicit value `∑ᵢ ∏_{j ≠ i} |vⱼ| / |vⱼ - vᵢ|` at `0`.
* `TauCeti.norm_eval_sq_le_lebesgueFunction_mul_sum`: `|p(x)|² ≤ λ(x) ∑ᵢ |ℓᵢ(x)| |p(vᵢ)|²` for
  distinct nodes and polynomials `p` of degree less than the number of nodes.
* `TauCeti.exists_degree_lt_eval_eq_one_abs_eval_le_inv`: for a nonempty set of distinct nodes,
  some polynomial `p` of degree less than the number of nodes has `p(x) = 1` and
  `|p(vᵢ)| ≤ 1 / λ(x)` at every node.
* `TauCeti.lebesgueConstant`: its supremum `Λ` over `[a, b]`.
* `TauCeti.one_le_lebesgueFunction`, `TauCeti.one_le_lebesgueConstant`: for distinct nodes the
  Lebesgue function is at least `1`, with equality at the nodes
  (`TauCeti.lebesgueFunction_at_node`).
* `TauCeti.norm_interpolate_toContinuousMapOn_le`: `‖I g‖ ≤ Λ ‖g‖` for interpolation `I` at nodes
  of `[a, b]`.
* `TauCeti.norm_sub_interpolate_le`: Lebesgue's inequality `‖f - p‖ ≤ (1 + Λ) Eₙ(f)`.
* `TauCeti.norm_sub_C_le_two_mul_bestApproxError_zero`: its case of one node `c`,
  `‖f - f c‖ ≤ 2 E₀(f)`.
* `TauCeti.norm_interpolate_le_and_exists_eq`: `Λ` is the norm of the interpolation operator on
  `C(Set.Icc a b, ℝ)`.
* `TauCeti.abs_eval_le_lebesgueConstant_mul_sum_abs_eval`: a polynomial of degree less than the
  number of nodes is bounded on `[a, b]` by `Λ ∑ᵢ |q(a + vᵢ (b - a))|`, with `Λ` the Lebesgue
  constant of the nodes on `[0, 1]`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), §3.7: eqs. (3.7.2) and
  (3.7.3) for the Lebesgue function and constant, Theorem 3.7.1 for Lebesgue's inequality.
* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260: the Lebesgue constant as the norm of the
  interpolation operator.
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

/-- Moving no closer to any node cannot decrease the Lebesgue function. -/
theorem lebesgueFunction_le_of_abs_sub_le {x y : ℝ}
    (h : ∀ i ∈ s, |x - v i| ≤ |y - v i|) :
    lebesgueFunction s v x ≤ lebesgueFunction s v y := by
  simp only [lebesgueFunction_def, Lagrange.eval_basis, Finset.abs_prod]
  refine Finset.sum_le_sum fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
  rw [abs_div, abs_div]
  exact div_le_div_of_nonneg_right (h j (Finset.mem_of_mem_erase hj)) (abs_nonneg _)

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

/-- The Lebesgue function is invariant under a nonconstant affine map of the nodes and the point. -/
theorem lebesgueFunction_mul_add {c : ℝ} (hc : c ≠ 0) (d : ℝ) (s : Finset ι) (v : ι → ℝ) (x : ℝ) :
    lebesgueFunction s (fun i ↦ c * v i + d) (c * x + d) = lebesgueFunction s v x := by
  simp only [lebesgueFunction_def, Lagrange.eval_basis, add_sub_add_right_eq_sub, ← mul_sub,
    mul_div_mul_left _ _ hc]

/-- The Lebesgue function at the origin is `∑ᵢ ∏_{j ≠ i} |vⱼ| / |vⱼ - vᵢ|`. -/
theorem lebesgueFunction_zero (s : Finset ι) (v : ι → ℝ) :
    lebesgueFunction s v 0 = ∑ i ∈ s, ∏ j ∈ s.erase i, |v j| / |v j - v i| := by
  simp only [lebesgueFunction_def, Lagrange.eval_basis, Finset.abs_prod, abs_div, zero_sub,
    abs_neg, abs_sub_comm (v _) (v _)]

/-- **The mean-square bound for values of polynomials.** Let `p` be a real or complex polynomial of
degree less than the number of the distinct real nodes `v i`, `i ∈ s`. Then
`|p(x)|² ≤ λ(x) ∑ᵢ |ℓᵢ(x)| |p(vᵢ)|²` at every real `x`, where `ℓᵢ` are the Lagrange basis
polynomials and `λ = ∑ᵢ |ℓᵢ|` is the Lebesgue function. -/
theorem norm_eval_sq_le_lebesgueFunction_mul_sum {𝕜 : Type*} [RCLike 𝕜] (hv : InjOn v s) {p : 𝕜[X]}
    (hp : p.degree < s.card) (x : ℝ) :
    ‖p.eval (x : 𝕜)‖ ^ 2 ≤ lebesgueFunction s v x *
      ∑ i ∈ s, |(Lagrange.basis s v i).eval x| * ‖p.eval (v i : 𝕜)‖ ^ 2 := by
  have hv' : InjOn (fun i ↦ (v i : 𝕜)) s := fun i hi j hj h ↦ hv hi hj (RCLike.ofReal_injective h)
  have hle : ‖p.eval (x : 𝕜)‖ ≤ ∑ i ∈ s, |(Lagrange.basis s v i).eval x| * ‖p.eval (v i : 𝕜)‖ := by
    have hsum := Lagrange.sum_aeval_basis_mul_algebraMap_eval hv' hp (x : 𝕜)
    simp only [coe_aeval_eq_eval, Algebra.algebraMap_self_apply] at hsum
    rw [← hsum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h := Lagrange.eval_map_basis (algebraMap ℝ 𝕜) s v i x
    simp only [RCLike.algebraMap_eq_ofReal] at h
    rw [h, norm_mul, RCLike.norm_ofReal]
  calc ‖p.eval (x : 𝕜)‖ ^ 2
      ≤ (∑ i ∈ s, |(Lagrange.basis s v i).eval x| * ‖p.eval (v i : 𝕜)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ _ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ abs_nonneg _)
        (fun _ _ ↦ by positivity) fun _ _ ↦ (by ring : _ = _).le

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

/-- Without nodes, the Lebesgue constant vanishes. -/
@[simp]
theorem lebesgueConstant_empty (v : ι → ℝ) : lebesgueConstant a b ∅ v = 0 := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · simp [lebesgueConstant_def, h]
  · simp [lebesgueConstant_def, h.image_const]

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

/-- Interpolation of `f` at the distinct nodes `v i`, `i ∈ s`, of `[a, b]` is within the factor
`1 + Λ` of the distance from `f` to any polynomial `q` of degree less than `#s`. Labels outside `s`
may name points outside `[a, b]`. -/
theorem norm_sub_interpolate_le_mul_norm_sub (hv : InjOn v s) (hmem : ∀ i ∈ s, v i ∈ Icc a b)
    (f : C(Icc a b, ℝ)) {r : ι → ℝ} (hr : ∀ i (hi : i ∈ s), r i = f ⟨v i, hmem i hi⟩) {q : ℝ[X]}
    (hq : q.degree < s.card) :
    ‖f - (Lagrange.interpolate s v r).toContinuousMapOn (Icc a b)‖ ≤
      (1 + lebesgueConstant a b s v) * ‖f - q.toContinuousMapOn (Icc a b)‖ := by
  set g := f - q.toContinuousMapOn (Icc a b) with hg
  have hgx (x : Icc a b) : g x = f x - q.eval (x : ℝ) := by simp [hg]
  -- Interpolation reproduces `q`, so the interpolant of `f` is that of `g` plus `q`.
  have hI : Lagrange.interpolate s v r =
      Lagrange.interpolate s v (r - fun i ↦ q.eval (v i)) + q := by
    rw [map_sub, ← Lagrange.eq_interpolate hv hq, sub_add_cancel]
  refine (ContinuousMap.norm_le _ (mul_nonneg (add_nonneg zero_le_one lebesgueConstant_nonneg)
    (norm_nonneg g))).mpr fun x ↦ ?_
  have hx : (f - (Lagrange.interpolate s v r).toContinuousMapOn (Icc a b)) x =
      g x - (Lagrange.interpolate s v (r - fun i ↦ q.eval (v i))).eval (x : ℝ) := by
    rw [hI, hgx, sub_apply, toContinuousMapOn_apply, toContinuousMap_apply, eval_add]
    ring
  have hIg : |(Lagrange.interpolate s v (r - fun i ↦ q.eval (v i))).eval (x : ℝ)| ≤
      lebesgueConstant a b s v * ‖g‖ := by
    refine (abs_eval_interpolate_le (fun i hi ↦ ?_) _).trans
      (mul_le_mul_of_nonneg_right (lebesgueFunction_le_lebesgueConstant x.property) (norm_nonneg g))
    rw [Pi.sub_apply, hr i hi, ← hgx ⟨v i, hmem i hi⟩]
    exact g.norm_coe_le_norm _
  rw [hx, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm x) hIg)

/-- **Lebesgue's inequality.** If `p` is the interpolating polynomial of `f ∈ C(Set.Icc a b, ℝ)`
at distinct nodes `v i`, `i ∈ s`, of `[a, b]`, and there are more than `n` nodes, then
`‖f - p‖ ≤ (1 + Λ) Eₙ(f)`, where `Λ` is the Lebesgue constant of the nodes on `[a, b]` and `Eₙ(f)`
is the error of best uniform approximation by polynomials of degree at most `n`. With exactly
`n + 1` nodes, `p` has degree at most `n`. Labels outside `s` may name points outside `[a, b]`. -/
theorem norm_sub_interpolate_le {n : ℕ} (hn : n < s.card) (hv : InjOn v s)
    (hmem : ∀ i ∈ s, v i ∈ Icc a b) (f : C(Icc a b, ℝ)) {r : ι → ℝ}
    (hr : ∀ i (hi : i ∈ s), r i = f ⟨v i, hmem i hi⟩) :
    ‖f - (Lagrange.interpolate s v r).toContinuousMapOn (Icc a b)‖ ≤
      (1 + lebesgueConstant a b s v) * bestApproxError a b n f := by
  obtain ⟨q, hq, hqE⟩ := exists_norm_sub_eq_bestApproxError (n := n) f
  rw [← hqE]
  exact norm_sub_interpolate_le_mul_norm_sub hv hmem f hr
    (degree_le_natDegree.trans_lt (by exact_mod_cast hq.trans_lt hn))

/-- Lebesgue's inequality for the single node `c`: on `[a, b]` a continuous function differs from
its value at `c` by at most twice the error of the best constant. -/
theorem norm_sub_C_le_two_mul_bestApproxError_zero (c : Icc a b) (f : C(Icc a b, ℝ)) :
    ‖f - (C (f c)).toContinuousMapOn (Icc a b)‖ ≤ 2 * bestApproxError a b 0 f := by
  have h := norm_sub_interpolate_le (n := 0) (s := {()}) (v := fun _ ↦ (c : ℝ)) (r := fun _ ↦ f c)
    (by simp) (by simp) (fun _ _ ↦ c.property) f fun _ _ ↦ rfl
  rwa [Lagrange.interpolate_singleton,
    lebesgueConstant_singleton _ _ (c.property.1.trans c.property.2), one_add_one_eq_two] at h

/-! ### The Lebesgue constant is the norm of interpolation -/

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

/-- For a nonempty set of distinct nodes, some polynomial of degree less than the number of nodes
has value `1` at `x` and absolute value at most `1 / λ(x)` at the nodes, where `λ` is the Lebesgue
function. No smaller bound at the nodes is possible, by `TauCeti.abs_eval_interpolate_le`. -/
theorem exists_degree_lt_eval_eq_one_abs_eval_le_inv (hv : InjOn v s) (hs : s.Nonempty) (x : ℝ) :
    ∃ p : ℝ[X], p.degree < s.card ∧ p.eval x = 1 ∧
      ∀ i ∈ s, |p.eval (v i)| ≤ (lebesgueFunction s v x)⁻¹ := by
  have hpos : 0 < lebesgueFunction s v x := one_pos.trans_le (one_le_lebesgueFunction hv hs x)
  refine ⟨Lagrange.interpolate s v fun i ↦ (lebesgueFunction s v x)⁻¹ * signAt s v x (v i),
    Lagrange.degree_interpolate_lt _ hv, ?_, fun i hi ↦ ?_⟩
  · rw [Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C, mul_assoc]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i hi ↦ signAt_mul_eval_basis s v x hi,
      ← lebesgueFunction_def, inv_mul_cancel₀ hpos.ne']
  · rw [Lagrange.eval_interpolate_at_node _ hv hi, abs_mul, abs_signAt, mul_one,
      abs_of_pos (inv_pos.2 hpos)]

/-- A continuous function on `[a, b]` with values in `[-1, 1]` taking the sign data at the node
points: the interpolant of the signs at the distinct node points, clamped to `[-1, 1]`. -/
private def signFunction (s : Finset ι) (v : ι → Icc a b) (x : ℝ) : C(Icc a b, ℝ) :=
  let q := Lagrange.interpolate (s.image fun i ↦ (v i : ℝ)) id
    (signAt s (fun i ↦ (v i : ℝ)) x)
  ⟨fun y ↦ max (-1) (min 1 (q.eval (y : ℝ))), by fun_prop⟩

private theorem norm_signFunction_le (s : Finset ι) (v : ι → Icc a b) (x : ℝ) :
    ‖signFunction s v x‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [signFunction, ContinuousMap.coe_mk]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem signFunction_apply_node (s : Finset ι) (v : ι → Icc a b) (x : ℝ)
    {i : ι} (hi : i ∈ s) :
    signFunction s v x (v i) = signAt s (fun i ↦ (v i : ℝ)) x (v i) := by
  have hnode := Lagrange.eval_interpolate_at_node (v := id) (signAt s (fun i ↦ (v i : ℝ)) x)
    (injOn_id _) (Finset.mem_image_of_mem (fun i ↦ (v i : ℝ)) hi)
  simp only [signFunction, ContinuousMap.coe_mk, id] at hnode ⊢
  rw [hnode]
  rcases abs_eq (zero_le_one' ℝ) |>.1 (abs_signAt s (fun i ↦ (v i : ℝ)) x (v i)) with h | h <;>
    rw [h] <;> norm_num

/-- The Lebesgue constant is the norm of the interpolation operator on `C(Set.Icc a b, ℝ)`:
interpolation at nodes of `[a, b]` multiplies sup norms by at most `Λ`, and some `f` with
`‖f‖ ≤ 1` has an interpolant of norm exactly `Λ`. -/
theorem norm_interpolate_le_and_exists_eq (s : Finset ι) (v : ι → Icc a b) :
    (∀ f : C(Icc a b, ℝ),
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ ≤ lebesgueConstant a b s (fun i ↦ (v i : ℝ)) * ‖f‖) ∧
    ∃ f : C(Icc a b, ℝ), ‖f‖ ≤ 1 ∧
      ‖(Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
          (Icc a b)‖ = lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
  refine ⟨fun f ↦ norm_interpolate_toContinuousMapOn_le f, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · exact ⟨0, by simp, by rw [lebesgueConstant_empty, norm_eq_zero]; ext; simp⟩
  -- A node lies in `[a, b]`, so the Lebesgue function attains `Λ` at some `x ∈ [a, b]`.
  obtain ⟨x, hx, hΛ⟩ := exists_lebesgueFunction_eq_lebesgueConstant (s := s)
    (v := fun i ↦ (v i : ℝ)) (nonempty_Icc.1 ⟨_, (v i₀).property⟩)
  set f := signFunction s v x
  refine ⟨f, norm_signFunction_le s v x, le_antisymm ?_ ?_⟩
  · exact (norm_interpolate_toContinuousMapOn_le f).trans
      (mul_le_of_le_one_right lebesgueConstant_nonneg (norm_signFunction_le s v x))
  -- At `x` the interpolant of the signs is `∑ᵢ |ℓᵢ(x)| = Λ`.
  have heval : (Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).eval x =
      lebesgueConstant a b s (fun i ↦ (v i : ℝ)) := by
    rw [← hΛ, Lagrange.interpolate_apply, eval_finsetSum, lebesgueFunction_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [eval_C_mul, signFunction_apply_node s v x hi, signAt_mul_eval_basis _ _ _ hi]
  have hle := ContinuousMap.norm_coe_le_norm
    ((Lagrange.interpolate s (fun i ↦ (v i : ℝ)) (fun i ↦ f (v i))).toContinuousMapOn
      (Icc a b)) ⟨x, hx⟩
  rwa [toContinuousMapOn_apply, toContinuousMap_apply, Real.norm_eq_abs, heval,
    abs_of_nonneg lebesgueConstant_nonneg] at hle

end TauCeti

namespace TauCeti

section Separated

variable {d : ℕ} {a b η M : ℝ} {s : Finset ℝ}

/-- A Lagrange basis polynomial is bounded on an interval when its nodes are separated
by a positive fraction of the length of the interval. -/
theorem abs_eval_basis_le_of_separated (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : (s : Set ℝ).Pairwise fun x y ↦ η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) {x t : ℝ} (hx : x ∈ s) (ht : t ∈ Icc a b) :
    |(Lagrange.basis s id x).eval t| ≤ η⁻¹ ^ d := by
  classical
  rw [Lagrange.basis, eval_prod, Finset.abs_prod]
  have hcard' : (s.erase x).card = d := by rw [Finset.card_erase_of_mem hx, hcard]; simp
  have hprod : (∏ _ ∈ s.erase x, η⁻¹) = η⁻¹ ^ d := by rw [Finset.prod_const, hcard']
  rw [← hprod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
  intro y hy
  obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
  have hd := hsep hx hys hyx.symm
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hyx.symm)
  have hy' := hs y hys
  have hty := Real.dist_le_of_mem_Icc ht hy'
  rw [Real.dist_eq] at hty
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, id, abs_mul, abs_inv]
  rw [inv_mul_le_iff₀ hpos, le_mul_inv_iff₀' hη]
  exact (mul_le_mul_of_nonneg_left hty hη.le).trans hd

/-- The Lebesgue function for `d + 1` separated nodes is bounded on the interval.
This uses the interpolation estimate in Kleinbock and Margulis (1998), Proposition 3.2. -/
theorem lebesgueFunction_le_of_separated (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : (s : Set ℝ).Pairwise fun x y ↦ η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) {t : ℝ} (ht : t ∈ Icc a b) :
    TauCeti.lebesgueFunction s id t ≤ (d + 1 : ℝ) * η⁻¹ ^ d := by
  rw [TauCeti.lebesgueFunction_def]
  apply (Finset.sum_le_card_nsmul _ _ _ fun _ hx ↦
    abs_eval_basis_le_of_separated hη hs hsep hcard hx ht).trans
  simp [hcard, nsmul_eq_mul]

/-- A bound for the whole interval from `d + 1` values separated by a fraction
`η` of its length. -/
theorem abs_eval_le_of_separated {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : (s : Set ℝ).Pairwise fun x y ↦ η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) (h : ∀ x ∈ s, |p.eval x| ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    |p.eval t| ≤ (d + 1 : ℝ) * (M * η⁻¹ ^ d) := by
  classical
  have hsize : p.natDegree < s.card := by omega
  have hd : p.degree < ↑s.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hsize)
  rw [Lagrange.eq_interpolate (s := s) (injOn_id _) hd]
  apply (TauCeti.abs_eval_interpolate_le (v := id) h t).trans
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hM := (abs_nonneg _).trans (h x hx)
  rw [mul_comm M, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (TauCeti.lebesgueFunction_le_of_separated hη hs hsep hcard ht) hM

end Separated

end TauCeti
