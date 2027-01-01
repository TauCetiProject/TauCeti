/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Order.Fin.Basic

/-!
# Divided differences

The divided difference `[x₀, …, xₙ] f` of a function `f : 𝕜 → 𝕜` on nodes `x : Fin (n + 1) → 𝕜`
is defined by recursion on the number of nodes: `[x₀] f = f x₀`, and for `n ≥ 1`

* if `x₀ = xₙ` the value is the normalized derivative `f⁽ⁿ⁾(x₀) / n!`;
* otherwise it is `([x₁, …, xₙ] f - [x₀, …, x_{n-1}] f) / (xₙ - x₀)`.

The definition is total. It is the usual divided difference on nodes that are distinct, where
the first case does not occur, and on nondecreasing real nodes, where `x₀ = xₙ` means that all the
nodes are equal, provided `f` has `r - 1` derivatives at each node repeated `r` times; with two
nodes it is Mathlib's `dslope`.

On distinct nodes the divided difference is the sum of the values `f (xᵢ)` multiplied by the
nodal weights `∏_{j ≠ i} (xᵢ - xⱼ)⁻¹`, and it is the coefficient of `Xⁿ` of the Lagrange
interpolant of `f` at the nodes. Injectivity is needed: on the nodes `(0, 0)` the divided
difference of `f` is `f' 0`, and the nodal weights vanish.

## Main definitions

* `TauCeti.dividedDifference f n x`: the divided difference of `f` on the `n + 1` nodes `x`.

## Main results

* `TauCeti.dividedDifference_of_last_eq`: when the first and the last node agree, the divided
  difference is `f⁽ⁿ⁾(x₀) / n!`.
* `TauCeti.dividedDifference_eq_iteratedDeriv_of_forall_eq`: on a single repeated node `c`, the
  divided difference is `f⁽ⁿ⁾(c) / n!`.
* `Monotone.dividedDifference_congr`: on nondecreasing nodes the divided difference depends only on
  the derivatives of order less than `m` at each node of multiplicity `m`.
* `TauCeti.dividedDifference_const`, `TauCeti.dividedDifference_add`,
  `TauCeti.dividedDifference_sum`, `TauCeti.dividedDifference_const_mul`:
  the divided difference is linear in the function, for
  functions that are `n` times continuously differentiable at the nodes.
* `TauCeti.dividedDifference_one`: with two nodes, the divided difference is `dslope`.
* `TauCeti.dividedDifference_eq_sum_nodalWeight`: the explicit formula on distinct nodes.
* `TauCeti.dividedDifference_eq_coeff_interpolate`: on distinct nodes, the divided difference is
  the coefficient of `Xⁿ` of the Lagrange interpolant.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer (1993), Chapter 4, §7, pp. 120-121: (7.1), properties (c), (d),
  (g), (7.5) and (7.7).
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  Definition 2.49, p. 45, Theorem 2.50, (2.87), p. 46, and Theorem 2.51, (2.91)-(2.92), p. 47,
  where the divided difference is a quotient of determinants and the recurrence is a theorem.

The identification with the coefficient of `Xⁿ` of the interpolant follows the treatment of
divided differences along a sequence of nodes in B. Braams, `lean-POLY`
(https://github.com/bjbraams/lean-POLY), `POLY/Interpolation/Newton.lean`
(`coeff_interpolate_Ico`).
-/

public section

open Finset Polynomial

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

open scoped Classical in
/-- The divided difference `[x₀, …, xₙ] f` of `f` on the nodes `x : Fin (n + 1) → 𝕜`: `f (x 0)`
for one node; for more nodes the normalized derivative `f⁽ⁿ⁾(x₀) / n!` if the first and the last
node are equal, and otherwise the difference of the divided differences on the last `n` and on
the first `n` nodes, divided by `xₙ - x₀`. -/
noncomputable def dividedDifference (f : 𝕜 → 𝕜) : (n : ℕ) → (Fin (n + 1) → 𝕜) → 𝕜
  | 0, x => f (x 0)
  | n + 1, x =>
    if x 0 = x (Fin.last (n + 1)) then
      iteratedDeriv (n + 1) f (x 0) / (n + 1).factorial
    else
      (dividedDifference f n (Fin.tail x) - dividedDifference f n (Fin.init x)) /
        (x (Fin.last (n + 1)) - x 0)

variable (f : 𝕜 → 𝕜)

/-- The divided difference on one node is the value at the node. -/
@[simp]
theorem dividedDifference_zero (x : Fin 1 → 𝕜) : dividedDifference f 0 x = f (x 0) :=
  (rfl)

open scoped Classical in
/-- The defining recurrence of the divided difference on at least two nodes. -/
theorem dividedDifference_succ (n : ℕ) (x : Fin (n + 2) → 𝕜) :
    dividedDifference f (n + 1) x =
      if x 0 = x (Fin.last (n + 1)) then iteratedDeriv (n + 1) f (x 0) / (n + 1).factorial
      else (dividedDifference f n (Fin.tail x) - dividedDifference f n (Fin.init x)) /
        (x (Fin.last (n + 1)) - x 0) :=
  (rfl)

/-- If the first and the last node are equal, the divided difference is the normalized
derivative at that node. -/
theorem dividedDifference_succ_of_eq {n : ℕ} {x : Fin (n + 2) → 𝕜}
    (h : x 0 = x (Fin.last (n + 1))) :
    dividedDifference f (n + 1) x = iteratedDeriv (n + 1) f (x 0) / (n + 1).factorial := by
  simp only [dividedDifference_succ, h, ↓reduceIte]

/-- If the first and the last node are different, the divided difference is the difference of
the divided differences on the last and on the first nodes, divided by the difference of the
two nodes. -/
theorem dividedDifference_succ_of_ne {n : ℕ} {x : Fin (n + 2) → 𝕜}
    (h : x 0 ≠ x (Fin.last (n + 1))) :
    dividedDifference f (n + 1) x =
      (dividedDifference f n (Fin.tail x) - dividedDifference f n (Fin.init x)) /
        (x (Fin.last (n + 1)) - x 0) := by
  simp only [dividedDifference_succ, h, ↓reduceIte]

/-- If the first and the last of `n + 1` nodes are equal, the divided difference is the normalized
derivative `f⁽ⁿ⁾(x₀) / n!`, also for a single node. -/
theorem dividedDifference_of_last_eq {n : ℕ} {x : Fin (n + 1) → 𝕜} (h : x (Fin.last n) = x 0) :
    dividedDifference f n x = iteratedDeriv n f (x 0) / n.factorial := by
  cases n with
  | zero => simp
  | succ n => exact dividedDifference_succ_of_eq f h.symm

/-- On a single repeated node `c` the divided difference is the normalized derivative
`f⁽ⁿ⁾(c) / n!`. -/
theorem dividedDifference_eq_iteratedDeriv_of_forall_eq {n : ℕ} {x : Fin (n + 1) → 𝕜} {c : 𝕜}
    (h : ∀ i, x i = c) : dividedDifference f n x = iteratedDeriv n f c / n.factorial := by
  rw [dividedDifference_of_last_eq f ((h _).trans (h _).symm), h]

open scoped Classical in
/-- **A divided difference depends only on the Hermite data at its nodes.** If at every node of
multiplicity `m` among the nodes `x₀ ≤ ⋯ ≤ xₙ`, nondecreasing for a partial order on `𝕜`, the
derivatives of `f` and `g` of every order `r < m` agree, then `[x₀, …, xₙ] f = [x₀, …, xₙ] g`. No
differentiability is assumed. -/
theorem _root_.Monotone.dividedDifference_congr [PartialOrder 𝕜] {f g : 𝕜 → 𝕜} {n : ℕ}
    {x : Fin (n + 1) → 𝕜} (hx : Monotone x)
    (h : ∀ i, ∀ r < #{l | x l = x i}, iteratedDeriv r f (x i) = iteratedDeriv r g (x i)) :
    dividedDifference f n x = dividedDifference g n x := by
  induction n with
  | zero => simpa using h 0 0 (card_pos.2 ⟨0, by simp⟩)
  | succ n ih =>
    by_cases h0 : x 0 = x (Fin.last (n + 1))
    · have hc := hx.eq_apply_zero_of_zero_eq_last h0
      rw [dividedDifference_succ_of_eq f h0, dividedDifference_succ_of_eq g h0,
        h 0 (n + 1) (by simp [hc])]
    · -- Dropping the first or the last node does not increase a multiplicity.
      have hsub {e : Fin (n + 1) → Fin (n + 2)} (he : StrictMono e) :
          dividedDifference f n (fun i ↦ x (e i)) = dividedDifference g n (fun i ↦ x (e i)) :=
        ih (hx.comp he.monotone) fun i r hr ↦ h (e i) r <| hr.trans_le <|
          card_le_card_of_injOn e (fun l hl ↦ by simpa using hl) he.injective.injOn
      rw [dividedDifference_succ_of_ne f h0, dividedDifference_succ_of_ne g h0]
      simp only [Fin.tail_def, Fin.init_def, hsub Fin.strictMono_succ, hsub Fin.strictMono_castSucc]

/-- The divided difference of a constant function is the constant on one node and `0` on more
nodes. -/
@[simp]
theorem dividedDifference_const (c : 𝕜) (n : ℕ) (x : Fin (n + 1) → 𝕜) :
    dividedDifference (fun _ ↦ c) n x = if n = 0 then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x 0 = x (Fin.last (n + 1))
    · simp [dividedDifference_succ_of_eq _ h, iteratedDeriv_const]
    · simp [dividedDifference_succ_of_ne _ h, ih]

/-- The divided difference is additive in the function, provided both functions are `n` times
continuously differentiable at the nodes. The differentiability matters only at repeated nodes,
where the divided difference is a derivative. -/
theorem dividedDifference_add {g : 𝕜 → 𝕜} {n : ℕ} {x : Fin (n + 1) → 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 n f (x i)) (hg : ∀ i, ContDiffAt 𝕜 n g (x i)) :
    dividedDifference (fun y ↦ f y + g y) n x =
      dividedDifference f n x + dividedDifference g n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast n.le_succ
    by_cases h : x 0 = x (Fin.last (n + 1))
    · rw [dividedDifference_succ_of_eq _ h, dividedDifference_succ_of_eq _ h,
        dividedDifference_succ_of_eq _ h, iteratedDeriv_fun_add (hf 0) (hg 0), add_div]
    · rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h,
        dividedDifference_succ_of_ne _ h,
        ih (x := Fin.tail x) (fun i ↦ (hf _).of_le hle) (fun i ↦ (hg _).of_le hle),
        ih (x := Fin.init x) (fun i ↦ (hf _).of_le hle) (fun i ↦ (hg _).of_le hle)]
      ring

/-- A divided difference commutes with a finite sum of functions that are `n` times
continuously differentiable at each node. -/
theorem dividedDifference_sum {ι : Type*} (s : Finset ι) (g : ι → 𝕜 → 𝕜) {n : ℕ}
    {x : Fin (n + 1) → 𝕜} (hg : ∀ j ∈ s, ∀ i, ContDiffAt 𝕜 n (g j) (x i)) :
    dividedDifference (fun y ↦ ∑ j ∈ s, g j y) n x = ∑ j ∈ s, dividedDifference (g j) n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dividedDifference_const]
  | @insert j s hj ih =>
    have hs : ∀ l ∈ s, ∀ i, ContDiffAt 𝕜 n (g l) (x i) :=
      fun l hl ↦ hg l (mem_insert_of_mem hl)
    simp only [sum_insert hj]
    rw [dividedDifference_add _ (hg j (mem_insert_self _ _))
      (fun i ↦ ContDiffAt.sum fun l hl ↦ hs l hl i), ih hs]

/-- The divided difference commutes with multiplication of the function by a constant. -/
@[simp]
theorem dividedDifference_const_mul (c : 𝕜) (n : ℕ) (x : Fin (n + 1) → 𝕜) :
    dividedDifference (fun y ↦ c * f y) n x = c * dividedDifference f n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x 0 = x (Fin.last (n + 1))
    · rw [dividedDifference_succ_of_eq _ h, dividedDifference_succ_of_eq _ h,
        iteratedDeriv_const_mul_field, mul_div_assoc]
    · rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h, ih, ih]
      ring

/-- The divided difference on two nodes is Mathlib's `dslope`: the slope for distinct nodes and
the derivative for equal ones. -/
theorem dividedDifference_one (x : Fin 2 → 𝕜) :
    dividedDifference f 1 x = dslope f (x 0) (x 1) := by
  by_cases h : x 0 = x 1
  · rw [dividedDifference_succ_of_eq f h, ← h, dslope_same]
    simp
  · rw [dividedDifference_succ_of_ne f h, dslope_of_ne f (Ne.symm h), slope_def_field]
    simp [Fin.tail, Fin.init]

/-- The divided difference on the two nodes `a`, `b` is `dslope f a b`. -/
theorem dividedDifference_one_eq_dslope (a b : 𝕜) :
    dividedDifference f 1 ![a, b] = dslope f a b :=
  dividedDifference_one f ![a, b]

/-- **The explicit formula for the divided difference.** On distinct nodes,
`[x₀, …, xₙ] f = ∑ᵢ f (xᵢ) ∏_{j ≠ i} (xᵢ - xⱼ)⁻¹`. -/
theorem dividedDifference_eq_sum_nodalWeight (n : ℕ) {x : Fin (n + 1) → 𝕜}
    (hx : Function.Injective x) :
    dividedDifference f n x = ∑ i, f (x i) * Lagrange.nodalWeight univ x i := by
  induction n with
  | zero => simp [Lagrange.nodalWeight]
  | succ n ih =>
    have h0 : x 0 ≠ x (Fin.last (n + 1)) := fun h ↦ (Fin.last_pos' (n := n + 1)).ne (hx h)
    have htail : ∑ i, f (Fin.tail x i) * Lagrange.nodalWeight univ (Fin.tail x) i =
        ∑ j, f (x j) * Lagrange.nodalWeight univ x j * (x j - x 0) := by
      rw [Fin.sum_univ_succ (fun j ↦ f (x j) * Lagrange.nodalWeight univ x j * (x j - x 0)),
        sub_self, mul_zero, zero_add]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Lagrange.nodalWeight_univ_succ, Fin.tail]
      field_simp [sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero i))]
    have hinit : ∑ i, f (Fin.init x i) * Lagrange.nodalWeight univ (Fin.init x) i =
        ∑ j, f (x j) * Lagrange.nodalWeight univ x j * (x j - x (Fin.last (n + 1))) := by
      rw [Fin.sum_univ_castSucc
          (fun j ↦ f (x j) * Lagrange.nodalWeight univ x j * (x j - x (Fin.last (n + 1)))),
        sub_self, mul_zero, add_zero]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Lagrange.nodalWeight_univ_castSucc, Fin.init]
      field_simp [sub_ne_zero.mpr (hx.ne (Fin.castSucc_lt_last i).ne)]
    have hxt : Function.Injective (Fin.tail x) := hx.comp (Fin.succ_injective _)
    have hxi : Function.Injective (Fin.init x) := hx.comp (Fin.castSucc_injective _)
    rw [dividedDifference_succ_of_ne f h0, ih hxt, ih hxi, htail, hinit, ← sum_sub_distrib,
      div_eq_iff (sub_ne_zero.mpr h0.symm), sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring

/-- **The divided difference as the coefficient of `Xⁿ` of the interpolant.** On distinct nodes,
the divided difference of `f` is the coefficient of `Xⁿ` of the Lagrange interpolant of `f` at
the nodes. -/
theorem dividedDifference_eq_coeff_interpolate (n : ℕ) {x : Fin (n + 1) → 𝕜}
    (hx : Function.Injective x) :
    dividedDifference f n x = (Lagrange.interpolate univ x fun i ↦ f (x i)).coeff n := by
  rw [dividedDifference_eq_sum_nodalWeight f n hx, ← Lagrange.coeff_interpolate_card_sub_one,
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]

end TauCeti
