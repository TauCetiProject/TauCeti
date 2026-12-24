/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Topology.Algebra.InfiniteSum.Group

/-!
# Positivity and finite-level splitting of convergent real infinite products

For a positive real family `f` satisfying `Summable fun a ↦ |f a - 1|`, the logarithms
`Real.log (f a)` are summable, so `∏' a, f a = Real.exp (∑' a, Real.log (f a)) > 0`; the finite
partial products are then bounded below by a single positive constant. Conversely, for
`0 ≤ f n ≤ 1` with `∑ f n = ∞`, the partial products `∏_{i < n} (1 - f i)` tend to `0`.

## Main results

* `TauCeti.summable_log_of_summable_abs_sub_one`,
  `TauCeti.tprod_eq_rexp_tsum_log_of_summable_abs_sub_one`,
  `TauCeti.tprod_pos_of_summable_abs_sub_one`: summability of `Real.log (f a)`, exponential
  formula, and positivity of `∏' a, f a`.
* `TauCeti.exists_pos_le_prod_of_summable_abs_sub_one`: under the same hypotheses, the finite
  products `∏ a ∈ s, f a` are bounded below by one positive constant.
* `TauCeti.tendsto_prod_range_one_sub_of_not_summable`: if `0 ≤ f n ≤ 1` and `f` is not
  summable, then `∏ i ∈ range n, (1 - f i) → 0`.
* `TauCeti.tprod_split_finset`: for `S ⊆ T`,
  `(∏' i : {i // i ∉ S}, f i.1) = (∏ i ∈ T \ S, f i) * (∏' i : {i // i ∉ T}, f i.1)`.
-/

public section

namespace TauCeti

/-- If `∑' a, |f a - 1|` converges, then `∑' a, Real.log (f a)` converges. -/
theorem summable_log_of_summable_abs_sub_one {α : Type*} {f : α → ℝ}
    (hconv : Summable fun a ↦ |f a - 1|) :
    Summable fun a ↦ Real.log (f a) := by
  simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hconv.of_abs

/-- For a positive real family `f` with `Summable fun a ↦ |f a - 1|`, the infinite product
`∏' a, f a` equals `Real.exp (∑' a, Real.log (f a))`. -/
theorem tprod_eq_rexp_tsum_log_of_summable_abs_sub_one {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 < f a) (hconv : Summable fun a ↦ |f a - 1|) :
    ∏' a, f a = Real.exp (∑' a, Real.log (f a)) :=
  (Real.rexp_tsum_eq_tprod hf (summable_log_of_summable_abs_sub_one hconv)).symm

/-- For a positive real family `f` with `Summable fun a ↦ |f a - 1|`, the infinite product
`∏' a, f a` is strictly positive. -/
theorem tprod_pos_of_summable_abs_sub_one {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 < f a) (hconv : Summable fun a ↦ |f a - 1|) :
    0 < ∏' a, f a :=
  tprod_eq_rexp_tsum_log_of_summable_abs_sub_one hf hconv ▸ Real.exp_pos _

/-- For a positive real family `f` with `Summable fun a ↦ |f a - 1|`, the finite products
`∏ a ∈ s, f a` are bounded below by one positive constant. -/
theorem exists_pos_le_prod_of_summable_abs_sub_one {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 < f a) (hconv : Summable fun a ↦ |f a - 1|) :
    ∃ δ > 0, ∀ s : Finset α, δ ≤ ∏ a ∈ s, f a := by
  have hlog := (summable_log_of_summable_abs_sub_one hconv).abs
  refine ⟨Real.exp (-∑' a, |Real.log (f a)|), Real.exp_pos _, fun s ↦ ?_⟩
  rw [← Real.exp_log (Finset.prod_pos fun a _ ↦ hf a), Real.log_prod fun a _ ↦ (hf a).ne']
  refine Real.exp_le_exp.2 ?_
  calc
    -∑' a, |Real.log (f a)| ≤ -∑ a ∈ s, |Real.log (f a)| :=
      neg_le_neg (hlog.sum_le_tsum s fun _ _ ↦ abs_nonneg _)
    _ ≤ ∑ a ∈ s, Real.log (f a) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun a _ ↦ neg_abs_le _

/-- If `0 ≤ f n ≤ 1` and `∑ f n` diverges, then the partial products `∏_{i < n} (1 - f i)` tend
to `0`. -/
theorem tendsto_prod_range_one_sub_of_not_summable {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h1 : ∀ n, f n ≤ 1) (hf : ¬ Summable f) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ Finset.range n, (1 - f i)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (h1 i)) (fun n ↦ ?_)
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hf)))
  calc
    ∏ i ∈ Finset.range n, (1 - f i) ≤ ∏ i ∈ Finset.range n, Real.exp (-f i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (h1 i)) fun i _ ↦ Real.one_sub_le_exp_neg _
    _ = Real.exp (-∑ i ∈ Finset.range n, f i) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]

/-- For finite index sets `S ⊆ T` and a real family `f` that is positive outside `S` with
`Summable fun i : {i // i ∉ S} ↦ |f i.1 - 1|`, the tail product outside `S` splits into the finite
product over `T \ S` times the tail product outside `T`. -/
theorem tprod_split_finset {ι : Type*} [DecidableEq ι] {S T : Finset ι} (hST : S ⊆ T)
    (f : ι → ℝ) (hf : ∀ i ∉ S, 0 < f i)
    (hconv : Summable fun i : {i // i ∉ S} ↦ |f i.val - 1|) :
    (∏' i : {i // i ∉ S}, f i.val) =
      (∏ i ∈ T \ S, f i) * (∏' i : {i // i ∉ T}, f i.val) := by
  have hconvT := summable_notMem_of_subset hST (fun i ↦ |f i - 1|) hconv
  let s : Set {i // i ∉ S} := {x | x.val ∈ T}
  let e₁ : s ≃ ↥(T \ S) :=
    { toFun x := ⟨x.val.val, Finset.mem_sdiff.mpr ⟨x.property, x.val.property⟩⟩
      invFun y := ⟨⟨y.val, (Finset.mem_sdiff.mp y.property).2⟩, (Finset.mem_sdiff.mp y.property).1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e₂ : ↑sᶜ ≃ {i // i ∉ T} :=
    { toFun x := ⟨x.val.val, x.property⟩
      invFun y := ⟨⟨y.val, fun h ↦ y.property (hST h)⟩, y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have _ : Fintype s := Fintype.ofEquiv _ e₁.symm
  have hsc : Multipliable (fun x : ↑sᶜ ↦ f x.val.val) := e₂.multipliable_iff.mpr <|
    Real.multipliable_of_summable_log (fun y ↦ hf y.val fun h ↦ y.property (hST h))
      (summable_log_of_summable_abs_sub_one hconvT)
  rw [← Multipliable.tprod_mul_tprod_compl (f := fun x : {i // i ∉ S} ↦ f x.val)
    (hasProd_fintype _).multipliable hsc]
  exact congrArg₂ (· * ·)
    ((tprod_fintype _).trans ((e₁.prod_comp fun y : ↥(T \ S) ↦ f y.val).trans
      (Finset.prod_coe_sort (T \ S) f)))
    (e₂.tprod_eq fun y ↦ f y.val)

end TauCeti
