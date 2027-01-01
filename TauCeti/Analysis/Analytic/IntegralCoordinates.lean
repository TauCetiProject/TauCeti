/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Analysis.Complex.Weierstrass

/-!
# Analytic functions in coordinates which are integral over a map

Let `F : X → M` be a map to a finite-dimensional complex vector space and let
`z₁, …, zₙ : X → ℂ` be functions which are *integral over `F` near `x₀`*: each `zⱼ` satisfies an
equation `Pⱼ (F x, zⱼ x) = 0` for `x` near `x₀`, where `Pⱼ` is holomorphic and the slice
`w ↦ Pⱼ (F x₀, w)` vanishes to a finite order `dⱼ` at `aⱼ = zⱼ x₀`. This file proves that every
function `u (F x, z x)`, with `u` holomorphic, is near `x₀` a combination

`u (F x, z x) = ∑ α, c_α (F x) * ∏ j, (zⱼ x - aⱼ) ^ αⱼ`, with `αⱼ < dⱼ`,

whose coefficients `c_α` are holomorphic functions of `F x` alone. In other words the monomials in
the `zⱼ - aⱼ` of multidegree less than `d` generate the germs of holomorphic functions of
`(F, z)` as a module over the germs of holomorphic functions of `F`. When the `zⱼ` are coordinates
this is the finiteness of the map `F` at `x₀`.

The proof divides by `P₁, …, Pₙ` in turn: after Weierstrass division of `u` by `Pⱼ` in the
variable `zⱼ`, the quotient disappears on the locus where `Pⱼ` vanishes, and the remainder has
degree less than `dⱼ` in `zⱼ`. Only the limits `m₀` of `F` and `aⱼ` of `zⱼ` matter, so the result
is stated for a filter `l` on a type `X`, such as the neighbourhood filter of `x₀`.

A single function `z₁` of order one is itself a holomorphic function of `F x`. This case is the
analytic implicit root theorem `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`.

## Main results

* `AnalyticAt.exists_eventually_eq_sum_mul_prod_pow`: the monomials of multidegree less than `d`
  generate.

## References

* H. Grauert, R. Remmert, *Coherent Analytic Sheaves*, Chapter 2 (Weierstrass division and finite
  maps).
-/

public section

open Filter
open scoped Topology

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  {X : Type*} {l : Filter X} {F : X → M} {m₀ : M}

/-- **Division along integral coordinates.** Suppose that each of the functions `x ↦ z x j`, for
`j : Fin n`, satisfies an equation `P j (F x, z x j) = 0` eventually along the filter `l`, where `F`
tends to `m₀` and `z` to `a`, `P j` is holomorphic and `w ↦ P j (m₀, w)` vanishes to order
`d j < ∞` at `a j`. Then every holomorphic function of `(F x, z x)` is eventually a linear
combination of the monomials `∏ j, (z x j - a j) ^ α j`, `α j < d j`, with coefficients which are
holomorphic functions of `F x`. -/
theorem AnalyticAt.exists_eventually_eq_sum_mul_prod_pow {n : ℕ} {z : X → Fin n → ℂ} {a : Fin n → ℂ}
    {P : Fin n → M × ℂ → ℂ} {d : Fin n → ℕ} {u : M × (Fin n → ℂ) → ℂ}
    (hu : AnalyticAt ℂ u (m₀, a)) (hF : Tendsto F l (𝓝 m₀)) (hz : Tendsto z l (𝓝 a))
    (hP : ∀ j, AnalyticAt ℂ (P j) (m₀, a j))
    (hd : ∀ j, analyticOrderAt (fun w ↦ P j (m₀, w)) (a j) = d j)
    (hzero : ∀ j, ∀ᶠ x in l, P j (F x, z x j) = 0) :
    ∃ c : (∀ j, Fin (d j)) → M → ℂ, (∀ α, AnalyticAt ℂ (c α) m₀) ∧
      ∀ᶠ x in l, u (F x, z x) = ∑ α, c α (F x) * ∏ j, (z x j - a j) ^ (α j : ℕ) := by
  induction n with
  | zero =>
    refine ⟨fun _ m ↦ u (m, a), fun _ ↦ hu.comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl, .of_forall fun x ↦ ?_⟩
    simp [Subsingleton.elim (z x) a]
  | succ n ih =>
    -- Divide by `P 0` in the variable `z 0`, with parameters `F` and the other variables.
    have htail : Tendsto (fun x ↦ Fin.tail (z x)) l (𝓝 (Fin.tail a)) :=
      tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.1 hz j.succ
    have hz0 : Tendsto (fun x ↦ z x 0) l (𝓝 (a 0)) := tendsto_pi_nhds.1 hz 0
    have hg : AnalyticAt ℂ
        (fun q : (M × (Fin n → ℂ)) × ℂ ↦ u (q.1.1, Fin.cons q.2 q.1.2))
        ((m₀, Fin.tail a), a 0) := by
      refine hu.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_pi_iff.2 fun j ↦ ?_)) (by simp)
      cases j using Fin.cases with
      | zero => simpa using analyticAt_snd
      | succ j =>
        have h : AnalyticAt ℂ (fun q : (M × (Fin n → ℂ)) × ℂ ↦ q.1.2) ((m₀, Fin.tail a), a 0) :=
          analyticAt_snd.comp analyticAt_fst
        simpa using analyticAt_pi_iff.1 h j
    have hf : AnalyticAt ℂ
        (fun q : (M × (Fin n → ℂ)) × ℂ ↦ P 0 (q.1.1, q.2)) ((m₀, Fin.tail a), a 0) :=
      (hP 0).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
    obtain ⟨q, r, -, hr, hdiv⟩ := hg.exists_weierstrassDivision hf (hd 0)
    -- The remainder coefficients are divided further by induction.
    choose c hc hcr using fun i ↦ ih (z := fun x ↦ Fin.tail (z x)) (hr i) htail
      (fun j ↦ hP j.succ) (fun j ↦ hd j.succ) (fun j ↦ hzero j.succ)
    refine ⟨fun α ↦ c (α 0) (Fin.tail α), fun α ↦ hc _ _, ?_⟩
    filter_upwards [((hF.prodMk_nhds htail).prodMk_nhds hz0).eventually hdiv,
      hzero 0, eventually_all.2 hcr] with x hx h0 hcx
    simp only [Fin.cons_self_tail] at hx
    rw [hx, h0, zero_mul, zero_add, ← (Fin.consEquiv fun j ↦ Fin (d j)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcx i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
    ring
