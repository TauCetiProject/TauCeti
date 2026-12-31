/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# The distance to a bounded set at infinity

Let `K` be a bounded subset of a normed space `V`. This file describes `|x − y|` as `|x| → ∞`,
uniformly for `y ∈ K`. Uniformity is expressed by asymptotics along the filter
`cobounded V ×ˢ 𝓟 K` on pairs `(x, y)`; in a proper space `cobounded V = cocompact V`
(`Metric.cobounded_eq_cocompact`).

In any seminormed group `|x − y| − |x| = O(1)`, so `|x − y|^e − |x|^e = O(|x|^{e−1})` for every
real `e`. In a real inner product space, with `x̂ = x/|x|`, the bounded difference is identified to
first order by the **far-field approximation** `|x − y| = |x| − x̂·y + O(|x|⁻¹)`. These estimates
turn an expansion of a radial wave `e^{ikr} r^a` at `r = |x − y|` into one in `|x|`: they are the
step from the large-argument behaviour of a fundamental solution to its far-field pattern.

## Main results

* `TauCeti.tendsto_norm_sub_cobounded_prod`: `|x − y| → ∞`.
* `TauCeti.tendsto_list_prod_norm_sub_div_norm_pow`: normalized distance products tend to one.
* `TauCeti.isBigO_norm_sub_rpow`, `TauCeti.isBigO_norm_sub_rpow_sub_norm_rpow`:
  `|x − y|^e = O(|x|^e)` and `|x − y|^e − |x|^e = O(|x|^{e−1})`.
* `TauCeti.isBigO_norm_sub_sub_norm_sub_inner`: `|x − y| = |x| − x̂·y + O(|x|⁻¹)`.
* `TauCeti.isBigO_inv_norm_sub_mul_inner_sub_one`: `(x − y)·x̂ / |x − y| = 1 + O(|x|⁻¹)`.
* `TauCeti.isBigO_cexp_norm_sub_sub_cexp_mul_rpow`, `TauCeti.isBigO_cexp_mul_norm_sub_rpow_sub`:
  replacing the phase `k|x − y|` by `k(|x| − x̂·y)`, and the amplitude `|x − y|^a` by `|x|^a`, in
  `e^{ik|x−y|} |x − y|^a` costs `O(|x|^{a−1})` each.
-/

public section

open Asymptotics Bornology Filter Topology Complex
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] {K : Set V}

/-! ### Seminormed groups -/

/-- `|x| → ∞` along `cobounded V ×ˢ 𝓟 K`. -/
theorem tendsto_norm_fst_cobounded_prod (K : Set V) :
    Tendsto (fun p : V × V ↦ ‖p.1‖) (cobounded V ×ˢ 𝓟 K) atTop :=
  tendsto_norm_cobounded_atTop.comp tendsto_fst

/-- `|x − y| − |x|` stays bounded for `y` in a bounded set. -/
theorem isBigO_norm_sub_sub_norm (hK : IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ - ‖p.1‖) =O[cobounded V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine IsBigO.of_bound M
    ((tendsto_snd.eventually (eventually_principal.2 hM)).mono fun p hp ↦ ?_)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (by simpa using hp)

/-- `|x − y| → ∞` as `|x| → ∞`, uniformly for `y` in a bounded set. -/
theorem tendsto_norm_sub_cobounded_prod (hK : IsBounded K) :
    Tendsto (fun p : V × V ↦ ‖p.1 - p.2‖) (cobounded V ×ˢ 𝓟 K) atTop := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine tendsto_atTop_mono' _
    ((tendsto_snd.eventually (eventually_principal.2 hM)).mono fun p hp ↦ ?_)
    (tendsto_atTop_add_const_right _ (-M) (tendsto_norm_fst_cobounded_prod K))
  have := norm_sub_norm_le p.1 p.2
  linarith

/-- `|x − y|/|x| = 1 + O(|x|⁻¹)`, uniformly for `y` in a bounded set. -/
theorem isBigO_norm_sub_div_norm_sub_one (hK : IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ / ‖p.1‖ - 1) =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  refine ((isBigO_norm_sub_sub_norm hK).mul (isBigO_refl (fun p : V × V ↦ ‖p.1‖⁻¹) _)).congr'
    ?_ (.of_forall fun _ ↦ one_mul _)
  filter_upwards [(tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0] with p hp
  field_simp

/-- `|x − y|/|x| → 1` as `|x| → ∞`, uniformly for `y` in a bounded set. -/
theorem tendsto_norm_sub_div_norm (hK : IsBounded K) :
    Tendsto (fun p : V × V ↦ ‖p.1 - p.2‖ / ‖p.1‖) (cobounded V ×ˢ 𝓟 K) (𝓝 1) :=
  tendsto_sub_nhds_zero_iff.1 ((isBigO_norm_sub_div_norm_sub_one hK).trans_tendsto
    (tendsto_inv_atTop_zero.comp (tendsto_norm_fst_cobounded_prod K)))

/-- The product of distances to a fixed list of points grows like the corresponding
power of the norm, counting repeated points with multiplicity. -/
theorem tendsto_list_prod_norm_sub_div_norm_pow (L : List V) :
    Tendsto (fun x => (L.map fun y => ‖x - y‖).prod / ‖x‖ ^ L.length)
      (cobounded V) (𝓝 1) := by
  have h (y : V) : Tendsto (fun x => ‖x - y‖ / ‖x‖) (cobounded V) (𝓝 1) := by
    have hy := tendsto_norm_sub_div_norm (isBounded_singleton (x := y))
    rw [principal_singleton, prod_pure, tendsto_map'_iff] at hy
    exact hy
  simpa only [div_eq_mul_inv, List.prod_map_mul, List.map_const', List.prod_replicate,
    inv_pow, one_pow] using tendsto_list_prod (f := fun y x : V => ‖x - y‖ / ‖x‖)
      (a := fun _ => (1 : ℝ)) L (fun y _ => h y)

/-- `|x − y|^e = O(|x|^e)` for every real `e`, uniformly for `y` in a bounded set. -/
theorem isBigO_norm_sub_rpow (hK : IsBounded K) (e : ℝ) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ ^ e) =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖ ^ e := by
  have h := ((tendsto_norm_sub_div_norm hK).rpow_const (p := e) (.inl one_ne_zero)).isBigO_one ℝ
  refine (h.mul (isBigO_refl (fun p : V × V ↦ ‖p.1‖ ^ e) _)).congr' ?_
    (.of_forall fun _ ↦ one_mul _)
  filter_upwards [(tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0] with p hp
  rw [← Real.mul_rpow (by positivity) hp.le, div_mul_cancel₀ _ hp.ne']

/-- `|x − y|^e − |x|^e = O(|x|^{e−1})` for every real `e`, uniformly for `y` in a bounded set. -/
theorem isBigO_norm_sub_rpow_sub_norm_rpow (hK : IsBounded K) (e : ℝ) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ ^ e - ‖p.1‖ ^ e) =O[cobounded V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (e - 1) := by
  have hd := (Real.hasDerivAt_rpow_const (x := 1) (p := e) (.inl one_ne_zero)).isBigO_sub
  rw [Real.one_rpow] at hd
  have h := (hd.comp_tendsto (tendsto_norm_sub_div_norm hK)).trans
    (isBigO_norm_sub_div_norm_sub_one hK)
  refine ((isBigO_refl (fun p : V × V ↦ ‖p.1‖ ^ e) _).mul h).congr' ?_ ?_
  · filter_upwards [(tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0] with p hp
    simp only [Function.comp_apply]
    rw [Real.div_rpow (norm_nonneg _) hp.le]
    field_simp
  · filter_upwards [(tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0] with p hp
    rw [Real.rpow_sub_one hp.ne', div_eq_mul_inv]

/-! ### Real inner product spaces -/

variable [InnerProductSpace ℝ V]

/-- **The far-field approximation of the distance**: `|x − y| = |x| − x̂·y + O(|x|⁻¹)`, uniformly
for `y` in a bounded set. -/
theorem isBigO_norm_sub_sub_norm_sub_inner (hK : IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ - (‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫))
      =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine IsBigO.of_bound (M ^ 2) ?_
  filter_upwards [tendsto_snd.eventually (eventually_principal.2 hM),
    (tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0,
    (tendsto_norm_fst_cobounded_prod K).eventually_ge_atTop (2 * M)] with ⟨x, y⟩ hy hx hxM
  dsimp only at hy hx hxM ⊢
  set t := ⟪‖x‖⁻¹ • x, y⟫
  set r := ‖x - y‖
  have ht : ‖x‖ * t = ⟪x, y⟫ := by
    simp only [t, real_inner_smul_left]
    field_simp
  have htl := abs_le.1 (abs_real_inner_inv_norm_smul_le x y)
  have hr : ‖x‖ - ‖y‖ ≤ r := norm_sub_norm_le x y
  have key : (r - (‖x‖ - t)) * (r + (‖x‖ - t)) = ‖y‖ ^ 2 - t ^ 2 := by
    have := norm_sub_sq_real x y
    linear_combination this + 2 * ht
  have hsum : ‖x‖ ≤ r + (‖x‖ - t) := by linarith
  rw [norm_inv, norm_norm, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hx]
  calc |r - (‖x‖ - t)| * ‖x‖ ≤ |r - (‖x‖ - t)| * (r + (‖x‖ - t)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |‖y‖ ^ 2 - t ^ 2| := by rw [← key, abs_mul, abs_of_pos (hx.trans_le hsum)]
    _ ≤ M ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg y]

/-- The cosine of the angle between `x − y` and `x` tends to one at the rate `O(|x|⁻¹)`,
uniformly for `y` in a bounded set. -/
theorem isBigO_inv_norm_sub_mul_inner_sub_one (hK : IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖⁻¹ * ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ - 1)
      =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  have hb : (fun p : V × V ↦ ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ - ‖p.1 - p.2‖)
      =O[cobounded V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound (2 * M) ?_
    filter_upwards [tendsto_snd.eventually (eventually_principal.2 hM)] with ⟨x, y⟩ hy
    dsimp only at hy ⊢
    rw [real_inner_comm, inner_sub_right, real_inner_inv_norm_smul_self, norm_one, mul_one,
      Real.norm_eq_abs]
    have h₁ := abs_le.1 (abs_real_inner_inv_norm_smul_le x y)
    have h₂ := norm_sub_norm_le x y
    have h₃ := norm_sub_le x y
    rw [abs_le]
    constructor <;> linarith
  have hr := (isBigO_norm_sub_rpow hK (-1)).congr (fun p ↦ Real.rpow_neg_one _)
    (fun p ↦ Real.rpow_neg_one _)
  refine (hr.mul hb).congr' ?_ (.of_forall fun _ ↦ mul_one _)
  filter_upwards [(tendsto_norm_sub_cobounded_prod hK).eventually_gt_atTop 0] with p hp
  field_simp

/-- Replacing the phase `k|x − y|` by `k(|x| − x̂·y)` in `e^{ik|x−y|} |x − y|^a` costs
`O(|x|^{a−1})`, uniformly for `y` in a bounded set. -/
theorem isBigO_cexp_norm_sub_sub_cexp_mul_rpow (hK : IsBounded K) (k a : ℝ) :
    (fun p : V × V ↦ (cexp (I * k * ‖p.1 - p.2‖) -
        cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ))) *
          ((‖p.1 - p.2‖ ^ a : ℝ) : ℂ)) =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖ ^ (a - 1) := by
  -- `|e^{iks} − e^{ikt}| = |e^{ik(s − t)} − 1| ≤ |k| |s − t|`
  have hexp (s t : ℝ) : ‖cexp (I * k * s) - cexp (I * k * t)‖ ≤ |k| * ‖s - t‖ := by
    have hfac : cexp (I * k * s) - cexp (I * k * t) =
        cexp (I * (k * t : ℝ)) * (cexp (I * (k * (s - t) : ℝ)) - 1) := by
      rw [mul_sub, ← exp_add, mul_one]
      push_cast
      congr 2 <;> ring
    rw [hfac, norm_mul, norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs, ← norm_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hphase : (fun p : V × V ↦ cexp (I * k * ‖p.1 - p.2‖) -
      cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ))) =O[cobounded V ×ˢ 𝓟 K]
        fun p ↦ ‖p.1 - p.2‖ - (‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫) :=
    IsBigO.of_bound |k| (.of_forall fun p ↦ hexp _ _)
  refine ((hphase.trans (isBigO_norm_sub_sub_norm_sub_inner hK)).mul
    (isBigO_ofReal_left.2 (isBigO_norm_sub_rpow hK a))).trans_eventuallyEq ?_
  filter_upwards [(tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0] with p hp
  rw [Real.rpow_sub_one hp.ne', div_eq_inv_mul]

/-- Replacing the amplitude `|x − y|^a` by `|x|^a` in front of the unimodular phase
`e^{ik(|x| − x̂·y)}` costs `O(|x|^{a−1})`, uniformly for `y` in a bounded set. -/
theorem isBigO_cexp_mul_norm_sub_rpow_sub (hK : IsBounded K) (k a : ℝ) :
    (fun p : V × V ↦ cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)) *
      ((‖p.1 - p.2‖ ^ a - ‖p.1‖ ^ a : ℝ) : ℂ)) =O[cobounded V ×ˢ 𝓟 K]
        fun p ↦ ‖p.1‖ ^ (a - 1) := by
  have hunit : (fun p : V × V ↦ cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)))
      =O[cobounded V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (.of_forall fun p ↦ by
      rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, norm_one, one_mul])
  exact (hunit.mul (isBigO_ofReal_left.2 (isBigO_norm_sub_rpow_sub_norm_rpow hK a))).congr_right
    fun _ ↦ one_mul _

end TauCeti
