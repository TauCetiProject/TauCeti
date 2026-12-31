/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Polynomial.LebesgueConstant

import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange.Newton

/-!
# The Lagrange interpolation error

`TauCeti.exists_sub_eval_interpolate_eq` proves Cauchy’s remainder formula for Lagrange
interpolation by specializing `TauCeti.exists_sub_eval_eq_hermite` to nodes of multiplicity one.
`TauCeti.exists_sub_linear_interpolation_eq` is its case of two nodes, written out explicitly:
the error of linear interpolation.

For inexact data, the error splits into the exact interpolation remainder and a polynomial
controlled by the nodal errors and the Lebesgue constant on the reference interval.

If the `#s`-th derivative vanishes on an interval, the error formula says that the function
is equal to its interpolant there. If moreover the nodes and the values at the nodes lie in a
subfield of `ℝ`, for instance `ℚ`, it is a polynomial with coefficients in that subfield.

If the derivatives of orders `0, …, #s` are nonnegative, the error formula and Newton's
interpolation formula show that beyond all the nodes the interpolant lies between `0` and the
function.

## Main results

* `TauCeti.exists_sub_eval_interpolate_eq`: the interpolation error for distinct nodes.
* `TauCeti.eval_interpolate_mem_Icc_of_iteratedDerivWithin_nonneg`: if the derivatives of `f` of
  orders at most `#s` are nonnegative, its interpolant lies between `0` and `f` to the right of the
  nodes.
* `ContDiffOn.abs_sub_eval_le_of_nodal_error_le`: a uniform bound on a cell for interpolation
  with inexact nodal values.
* `ContDiffOn.eq_eval_interpolate_of_iteratedDeriv_eq_zero`: a function whose `#s`-th derivative
  vanishes on an interval agrees there with its interpolant at any `#s` nodes.
* `ContDiffOn.exists_forall_eq_eval₂_of_iteratedDeriv_eq_zero`: if in addition the nodes and the
  values there come from a field `K` embedded in `ℝ`, the function is a polynomial with coefficients
  in `K`.
* `TauCeti.exists_sub_linear_interpolation_eq`: for distinct `a, b ∈ [l, r]` and `x ∈ [l, r]`,
  `f x - (f b + (f b - f a) / (b - a) * (x - b)) = f'' (ξ) / 2 * ((x - a) * (x - b))` for some
  `ξ ∈ [l, r]`.
-/

public section

open Set Polynomial Lagrange
open scoped Nat

namespace TauCeti

/-- **Cauchy’s interpolation error formula.** Let the nodes `v i`, `i ∈ s`, be distinct points
of `Icc a b` and let `f` be `s.card` times continuously differentiable there. At `x ∈ Icc a b`,
the Lagrange interpolation error is the node polynomial evaluated at `x` times the
`s.card`-th derivative of `f` within `Icc a b` at some point of that interval, divided by
`s.card!`. -/
theorem exists_sub_eval_interpolate_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s.card f (Icc a b))
    (hv : InjOn v s) (hvab : ∀ i ∈ s, v i ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, f x - (interpolate s v (f ∘ v)).eval x =
      iteratedDerivWithin s.card f (Icc a b) ξ / (s.card ! : ℝ) * (nodal s v).eval x := by
  have hcard : (∑ _ ∈ s, (1 : ℕ)) = s.card := (Finset.card_eq_sum_ones s).symm
  have hfit : ∀ i ∈ s, ∀ k < (1 : ℕ),
      iteratedDerivWithin k f (Icc a b) (v i) =
        (derivative^[k] (interpolate s v (f ∘ v))).eval (v i) := by
    intro i hi k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply,
      eval_interpolate_at_node (f ∘ v) hv hi, Function.comp_apply]
  have hdegree : (interpolate s v (f ∘ v)).degree < (s.card : WithBot ℕ) :=
    degree_interpolate_lt (f ∘ v) hv
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by simpa only [hcard] using hf) (by simpa only [hcard] using hdegree) hfit hx
  exact ⟨ξ, hξ, by simpa only [hcard, pow_one, eval_nodal] using herr⟩

/-- **Interpolants of functions with nonnegative derivatives.** Let `f` be `s.card` times
continuously differentiable on `Icc a b`, with nonnegative derivatives of orders `0, …, s.card`
within `Icc a b`. At a point `x ∈ Icc a b` to the right of all the nodes `v i`, `i ∈ s`, which are
distinct points of `Icc a x`, the Lagrange interpolant of `f` lies between `0` and `f x`. -/
theorem eval_interpolate_mem_Icc_of_iteratedDerivWithin_nonneg {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ℝ} {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s.card f (Icc a b))
    (hf0 : ∀ k ≤ s.card, ∀ t ∈ Icc a b, 0 ≤ iteratedDerivWithin k f (Icc a b) t)
    (hv : InjOn v s) {x : ℝ} (hx : x ∈ Icc a b) (hvx : ∀ i ∈ s, v i ∈ Icc a x) :
    (interpolate s v (f ∘ v)).eval x ∈ Icc 0 (f x) := by
  induction s using Finset.induction_on_max_value v generalizing x with
  | empty => simpa using hf0 0 le_rfl x hx
  | insert i s hi hmax ih =>
    refine ⟨?_, ?_⟩
    · -- By Newton's formula the new interpolant is `p + c ∏ j ∈ s, (X - v j)`, with `p` the
      -- interpolant at the other nodes; `c ≥ 0`, since `p` is at most `f` at the new node `v i`.
      have hcard : s.card ≤ (insert i s).card := Finset.card_le_card (Finset.subset_insert i s)
      have hsub : (s : Set ι) ⊆ (insert i s : Finset ι) := by simp
      have hvi := hvx i (Finset.mem_insert_self i s)
      have hp {y : ℝ} := ih (hf.of_le (by exact_mod_cast hcard))
        (fun k hk ↦ hf0 k (hk.trans hcard)) (hv.mono hsub) (x := y)
      have hnewton := interpolate_sub_C_coeff_mul_nodal_erase (f ∘ v) hv
        (Finset.mem_insert_self i s)
      rw [Finset.erase_insert hi, sub_eq_iff_eq_add] at hnewton
      set c := (interpolate (insert i s) v (f ∘ v)).coeff ((insert i s).card - 1)
      have hc : 0 ≤ c := by
        have hlt : ∀ j ∈ s, v j < v i := fun j hj ↦ (hmax j hj).lt_of_ne fun h ↦
          hi (hv (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) h ▸ hj)
        have hnode := eval_interpolate_at_node (f ∘ v) hv (Finset.mem_insert_self i s)
        rw [hnewton, eval_add, eval_mul, eval_C, Function.comp_apply] at hnode
        have hle := (hp ⟨hvi.1, hvi.2.trans hx.2⟩ fun j hj ↦
          ⟨(hvx j (Finset.mem_insert_of_mem hj)).1, hmax j hj⟩).2
        exact nonneg_of_mul_nonneg_left (by linarith) (eval_nodal_pos_of_forall_lt hlt)
      rw [hnewton, eval_add, eval_mul, eval_C]
      exact add_nonneg (hp hx fun j hj ↦ hvx j (Finset.mem_insert_of_mem hj)).1
        (mul_nonneg hc (eval_nodal_nonneg_of_forall_le fun j hj ↦
          (hvx j (Finset.mem_insert_of_mem hj)).2))
    · obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq hf hv
        (fun j hj ↦ ⟨(hvx j hj).1, (hvx j hj).2.trans hx.2⟩) hx
      rw [← sub_nonneg, herr]
      exact mul_nonneg (div_nonneg (hf0 _ le_rfl ξ hξ) (Nat.cast_nonneg _))
        (eval_nodal_nonneg_of_forall_le fun j hj ↦ (hvx j hj).2)

/-- **A vanishing derivative forces a polynomial.** If the `#s`-th derivative of a function `f`,
`#s` times continuously differentiable on an interval `U` (possibly unbounded), vanishes on
`U`, then on `U` the function `f` agrees with its Lagrange interpolant at any `#s` distinct nodes
in `U`. -/
theorem _root_.ContDiffOn.eq_eval_interpolate_of_iteratedDeriv_eq_zero {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ℝ} {f : ℝ → ℝ} {U : Set ℝ} [U.OrdConnected]
    (hf : ContDiffOn ℝ s.card f U) (h0 : ∀ t ∈ U, iteratedDeriv s.card f t = 0)
    (hv : InjOn v s) (hvU : ∀ i ∈ s, v i ∈ U) {x : ℝ} (hx : x ∈ U) :
    f x = (interpolate s v (f ∘ v)).eval x := by
  set S : Finset ℝ := insert x (s.image v)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hSU : ∀ y ∈ S, y ∈ U := by
    simp only [S, Finset.mem_insert, Finset.mem_image]
    rintro y (rfl | ⟨i, hi, rfl⟩)
    exacts [hx, hvU i hi]
  set a := S.min' hS
  set b := S.max' hS
  have hmem (y : ℝ) (hy : y ∈ S) : y ∈ Icc a b := ⟨S.min'_le y hy, S.le_max' y hy⟩
  have hsub : Icc a b ⊆ U := OrdConnected.out ‹_› (hSU _ (S.min'_mem hS)) (hSU _ (S.max'_mem hS))
  have hvS (i : ι) (hi : i ∈ s) : v i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem v hi)
  have hxS : x ∈ S := Finset.mem_insert_self _ _
  rcases (S.min'_le_max' hS).eq_or_lt with hab | hab
  · -- If all the points coincide, `x` is a node, or there are no nodes and `f` vanishes at `x`.
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa using h0 x hx
    · have hxi : x = v i :=
        subsingleton_Icc_of_ge hab.ge (hmem x hxS) (hmem _ (hvS i hi))
      rw [hxi, eval_interpolate_at_node _ hv hi, Function.comp_apply]
  have huniq := uniqueDiffOn_Icc hab
  -- The derivative within `[a, b]` vanishes inside, hence at the end points by continuity.
  have hzero : EqOn (iteratedDerivWithin s.card f (Icc a b)) 0 (Icc a b) := by
    refine EqOn.of_subset_closure (s := Ioo a b) (fun t ht ↦ ?_)
      ((hf.mono hsub).continuousOn_iteratedDerivWithin le_rfl huniq) continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hf.mono hsub).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)) (Ioo_subset_Icc_self ht), h0 t (hsub (Ioo_subset_Icc_self ht)),
      Pi.zero_apply]
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (hf.mono hsub) hv
    (fun i hi ↦ hmem _ (hvS i hi)) (hmem x hxS)
  rwa [hzero hξ, Pi.zero_apply, zero_div, zero_mul, sub_eq_zero] at herr

/-- **Polynomials over a subfield from values in it.** Let `σ : K →+* ℝ` embed a field `K` in `ℝ`,
for instance `K = ℚ`. Suppose the `#s`-th derivative of a function `f`, `#s` times continuously
differentiable on an interval `U` (possibly unbounded), vanishes on `U`, and `f` takes values in
`σ(K)` at `#s` distinct points of `U` in `σ(K)`. Then `f` agrees on `U` with a polynomial with
coefficients in `K`. -/
theorem _root_.ContDiffOn.exists_forall_eq_eval₂_of_iteratedDeriv_eq_zero {ι K : Type*} [Field K]
    (σ : K →+* ℝ) {s : Finset ι} {v : ι → K} {f : ℝ → ℝ} {U : Set ℝ} [U.OrdConnected]
    (hf : ContDiffOn ℝ s.card f U) (h0 : ∀ t ∈ U, iteratedDeriv s.card f t = 0)
    (hv : InjOn v s) (hvU : ∀ i ∈ s, σ (v i) ∈ U) (hfv : ∀ i ∈ s, ∃ q : K, f (σ (v i)) = σ q) :
    ∃ P : K[X], ∀ t ∈ U, f t = P.eval₂ σ t := by
  classical
  choose! r hr using hfv
  refine ⟨interpolate s v r, fun t ht ↦ ?_⟩
  rw [hf.eq_eval_interpolate_of_iteratedDeriv_eq_zero h0 (v := fun i ↦ σ (v i))
    (fun i hi j hj h ↦ hv hi hj (σ.injective h)) hvU ht, ← eval_map]
  congr 1
  simp only [interpolate_apply, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    map_basis, Function.comp_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hr i hi]

/-- **The error of linear interpolation.** Let `f` be twice continuously differentiable on
`[l, r]` and let `a ≠ b` and `x` lie in `[l, r]`. The error at `x` of the line through
`(a, f a)` and `(b, f b)` is `f'' (ξ) / 2 * ((x - a) * (x - b))` for some `ξ ∈ [l, r]`, with the
second derivative taken within `[l, r]`. -/
theorem exists_sub_linear_interpolation_eq {f : ℝ → ℝ} {l r a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b)
    (hx : x ∈ Icc l r) :
    ∃ ξ ∈ Icc l r, f x - (f b + (f b - f a) / (b - a) * (x - b)) =
      iteratedDerivWithin 2 f (Icc l r) ξ / 2 * ((x - a) * (x - b)) := by
  -- The two nodes `![a, b]`, each of multiplicity one: the total multiplicity is `2`.
  have hsum : (∑ _ : Fin 2, (1 : ℕ)) = 2 := by simp
  have hv : InjOn ![a, b] (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hvab : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![a, b] i ∈ Icc l r := by
    intro i _
    fin_cases i
    exacts [ha, hb]
  -- The interpolating line `p = f b + (f b - f a) / (b - a) * (X - b)`.
  set p : ℝ[X] := C (f b) + C ((f b - f a) / (b - a)) * (X - C b) with hp
  have hpeval (y : ℝ) : p.eval y = f b + (f b - f a) / (b - a) * (y - b) := by simp [hp]
  have hdeg : p.degree < ((∑ _ : Fin 2, (1 : ℕ) : ℕ) : WithBot ℕ) := by
    rw [hsum, hp]
    compute_degree!
  have hfit : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ k < (fun _ ↦ 1 : Fin 2 → ℕ) i,
      iteratedDerivWithin k f (Icc l r) (![a, b] i) = (derivative^[k] p).eval (![a, b] i) := by
    intro i _ k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [iteratedDerivWithin_zero, Function.iterate_zero_apply, hpeval]
    fin_cases i
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp
  obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by rwa [hsum]) hdeg hfit hx
  refine ⟨ξ, hξ, ?_⟩
  -- Write out the sum and product over the two nodes.
  simpa [hsum, hpeval, Fin.prod_univ_two] using he

/-- Error on a closed cell `[a, b]` with inexact interpolation data. Let `n = #s` and let `f` be
`Cⁿ` on an enclosing interval. Suppose its `n`-th derivative within that interval is bounded
in absolute value by `M` on `[a, b]`. Let `q` have degree less than `n`. If `q` fits `f` within
`ε` at the affine images of the distinct nodes `v` in `[0, 1]`, then the error is at most
`M (b - a)ⁿ / n! + n Λ ε`, where `Λ` is the Lebesgue constant on `[0, 1]`. -/
theorem _root_.ContDiffOn.abs_sub_eval_le_of_nodal_error_le {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ℝ} {a b l r M ε : ℝ} {f : ℝ → ℝ} {q : ℝ[X]}
    (hf : ContDiffOn ℝ s.card f (Icc l r))
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin s.card f (Icc l r) x| ≤ M)
    (hv : InjOn v s) (hv01 : ∀ i ∈ s, v i ∈ Icc (0 : ℝ) 1)
    (hsub : Icc a b ⊆ Icc l r) (hq : q.degree < s.card)
    (he : ∀ i ∈ s, |f (a + v i * (b - a)) - q.eval (a + v i * (b - a))| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - q.eval x| ≤ M / (s.card ! : ℝ) * (b - a) ^ s.card +
      s.card * lebesgueConstant 0 1 s v * ε := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · have hxa := le_antisymm hx.2 hx.1
    subst x
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hq0 : q = 0 := (eq_interpolate hv hq).trans (interpolate_empty _)
      simpa [hq0] using hM a hx
    have hΛ := one_le_lebesgueConstant hv hs zero_le_one
    have hpos := Finset.card_pos.mpr hs
    obtain ⟨i, hi⟩ := hs
    have he' : |f a - q.eval a| ≤ ε := by simpa using he i hi
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hpos
    simpa [zero_pow hpos.ne'] using
      he'.trans (le_mul_of_one_le_left ((abs_nonneg _).trans he')
        (one_le_mul_of_one_le_of_one_le hc hΛ))
  let u (i : ι) := a + v i * (b - a)
  have hu : InjOn u s := fun i hi j hj hij ↦
    hv hi hj (mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hij))
  have hmem (i : ι) (hi : i ∈ s) : u i ∈ Icc a b := by
    simpa only [u, smul_eq_mul] using (convex_Icc a b).add_smul_sub_mem
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) (hv01 i hi)
  let p := interpolate s u (f ∘ u)
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (hf.mono hsub) hu hmem hx
  obtain ⟨hla, hbr⟩ := (Icc_subset_Icc_iff hab.le).mp hsub
  have hlr := hla.trans_lt (hab.trans_le hbr)
  rw [hf.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc hab)
    (uniqueDiffOn_Icc hlr) hξ] at herr
  refine (abs_sub_le (f x) (p.eval x) (q.eval x)).trans (add_le_add ?_ ?_)
  · have hM₀ := (abs_nonneg _).trans (hM ξ hξ)
    have hprod : |(nodal s u).eval x| ≤ (b - a) ^ s.card := by
      refine abs_eval_nodal_le fun i hi ↦ ?_
      rw [← Real.dist_eq]
      exact Real.dist_le_of_mem_Icc hx (hmem i hi)
    unfold p
    rw [herr, abs_mul, abs_div, Nat.abs_cast]
    gcongr
    exact hM ξ hξ
  · have hdeg : (p - q).degree < s.card :=
      (degree_sub_le _ _).trans_lt (max_lt (degree_interpolate_lt _ hu) hq)
    rw [← eval_sub]
    refine (abs_eval_le_lebesgueConstant_mul_sum_abs_eval hv hab hdeg hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ ε fun i hi ↦ ?_)
      lebesgueConstant_nonneg).trans_eq (by rw [nsmul_eq_mul]; ring)
    rw [eval_sub, eval_interpolate_at_node (f ∘ u) hu hi, Function.comp_apply]
    exact he i hi

end TauCeti
