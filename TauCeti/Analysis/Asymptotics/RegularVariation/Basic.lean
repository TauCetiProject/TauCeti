/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Regularly varying functions

A function `U : ℝ → ℝ` is *regularly varying at `∞` with index `ρ`* if it is eventually positive
and `U (t x) / U t → x ^ ρ` as `t → ∞` for every `x > 0`. Regular variation is the language of
domains of attraction to stable laws and of their norming sequences, and of Karamata's Abelian
and Tauberian theorems.

## Main definitions

* `TauCeti.IsRegularlyVarying ρ U`: `U` is regularly varying at `∞` with index `ρ`;
  `TauCeti.isRegularlyVarying_iff` restates it as a conjunction.

## Main results

* `TauCeti.isRegularlyVarying_rpow`, `TauCeti.isRegularlyVarying_const`,
  `TauCeti.IsRegularlyVarying.congr`, `TauCeti.IsRegularlyVarying.const_mul`,
  `TauCeti.IsRegularlyVarying.mul`, `TauCeti.IsRegularlyVarying.inv`: powers and positive constants
  are regularly varying, and regular variation is
  stable under eventual equality, positive scalars, products and inverses;
  `TauCeti.IsRegularlyVarying.of_tendsto_div`: a function asymptotic to a positive multiple of a
  regularly varying function is regularly varying with the same index;
  `TauCeti.IsRegularlyVarying.unique`: the index is unique.
* `TauCeti.IsRegularlyVarying.eventually_le_pow_mul`: for `1 ≤ b` and `b ^ ρ < r`, eventually
  `U (x bᵏ) ≤ rᵏ U x` for every `k`; `TauCeti.IsRegularlyVarying.eventually_comp_mul_le` turns this
  into a power bound for `U (x v)`, uniform in `v ≥ 0`, when `U` is monotone on `[0, ∞)` and
  dominated by a regularly varying function.
* `TauCeti.IsRegularlyVarying.nonneg_of_monotoneOn`: a nondecreasing regularly varying function has
  nonnegative index.
* `TauCeti.exists_rpow_of_tendsto_div`: if `U` is measurable and eventually positive and the
  ratios `U (t x) / U t` converge for every `x > 0`, the limit is a power `x ^ ρ`
  (Bingham–Goldie–Teugels, Theorem 1.4.1; Resnick, Proposition 2.3(i)).
* `TauCeti.tendstoUniformlyOn_add_sub_of_tendsto`: the *uniform convergence theorem* in additive
  form. If `f` is measurable and `f (y + u) - f y → 0` as `y → ∞` for every `u`, the convergence
  is uniform for `u` in every compact interval (Bingham–Goldie–Teugels, Theorem 1.2.1).
* `TauCeti.IsRegularlyVarying.tendstoUniformlyOn`: for measurable regularly varying `U`, the
  convergence `U (t x) / U t → x ^ ρ` is uniform for `x` in every interval `[a, b]` with `0 < a`
  (Bingham–Goldie–Teugels, Theorem 1.5.2; Resnick, Proposition 2.4).

## Implementation notes

The uniform convergence theorem is proved by a measure argument. By dominated convergence, the
set of shifts `s` in a fixed bounded interval at which `|f (y + s) - f y|` is not small has
Lebesgue measure tending to `0` as `y → ∞`. For `u ∈ [a, b]` and `y` large, the bad shifts
`w ∈ [0, 1]` from the base point `y + u` and the bad shifts `u + w` from the base point `y` then
have total measure less than `1`, so some `w ∈ [0, 1]` is good for both, and
`f (y + u) - f y` is the difference of two small increments. The multiplicative statements follow
by applying the additive ones to `y ↦ log (U (exp y))`. Measurability enters the power theorem
through the continuity of measurable additive maps `ℝ → ℝ`
(`MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable`).

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §§1.2–1.5.
* S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, 2007,
  §2.2 (pp. 20–25).
-/

public section

open Filter Set MeasureTheory Topology

open scoped ENNReal

namespace TauCeti

/-- `U` is **regularly varying at `∞` with index `ρ`**: `U` is eventually positive, and
`U (t x) / U t → x ^ ρ` as `t → ∞` for every `x > 0`. -/
structure IsRegularlyVarying (ρ : ℝ) (U : ℝ → ℝ) : Prop where
  /-- A regularly varying function is eventually positive. -/
  eventually_pos : ∀ᶠ t in atTop, 0 < U t
  /-- The ratios `U (t x) / U t` converge to `x ^ ρ`. -/
  tendsto_div : ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (x ^ ρ))

/-- `IsRegularlyVarying ρ U` is the conjunction of eventual positivity and the convergence of the
ratios `U (t x) / U t` to `x ^ ρ`. -/
theorem isRegularlyVarying_iff {ρ : ℝ} {U : ℝ → ℝ} : IsRegularlyVarying ρ U ↔
    (∀ᶠ t in atTop, 0 < U t) ∧ ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (x ^ ρ)) :=
  ⟨fun h ↦ ⟨h.eventually_pos, h.tendsto_div⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-! ### Elementary closure properties -/

/-- The power `t ↦ t ^ ρ` is regularly varying with index `ρ`. -/
theorem isRegularlyVarying_rpow (ρ : ℝ) : IsRegularlyVarying ρ (fun t ↦ t ^ ρ) where
  eventually_pos := by
    filter_upwards [eventually_gt_atTop 0] with t ht using Real.rpow_pos_of_pos ht ρ
  tendsto_div x hx := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.mul_rpow ht.le hx.le, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht ρ).ne']

/-- If `t ↦ t * x` tends to `∞`, an eventual property of `U` holds at `t * x` eventually. -/
private theorem eventually_comp_mul {p : ℝ → Prop} (hp : ∀ᶠ t in atTop, p t) {x : ℝ}
    (hx : 0 < x) : ∀ᶠ t in atTop, p (t * x) :=
  (tendsto_id.atTop_mul_const hx).eventually hp

/-- Regular variation depends only on the germ of `U` at `∞`. -/
theorem IsRegularlyVarying.congr {ρ : ℝ} {U V : ℝ → ℝ} (h : IsRegularlyVarying ρ U)
    (hUV : U =ᶠ[atTop] V) : IsRegularlyVarying ρ V where
  eventually_pos := by
    filter_upwards [h.eventually_pos, hUV] with t ht hUVt using hUVt ▸ ht
  tendsto_div x hx := by
    refine (h.tendsto_div x hx).congr' ?_
    filter_upwards [hUV, eventually_comp_mul hUV hx] with t ht htx
    rw [ht, htx]

/-- A positive multiple of a regularly varying function is regularly varying with the same
index. -/
theorem IsRegularlyVarying.const_mul {ρ c : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U)
    (hc : 0 < c) : IsRegularlyVarying ρ (fun t ↦ c * U t) where
  eventually_pos := by
    filter_upwards [h.eventually_pos] with t ht using mul_pos hc ht
  tendsto_div x hx := by
    refine (h.tendsto_div x hx).congr' (Eventually.of_forall fun t ↦ ?_)
    exact (mul_div_mul_left _ _ hc.ne').symm

/-- A positive constant is regularly varying with index `0`. -/
theorem isRegularlyVarying_const {c : ℝ} (hc : 0 < c) : IsRegularlyVarying 0 fun _ ↦ c := by
  simpa using (isRegularlyVarying_rpow 0).const_mul hc

/-- The product of regularly varying functions of indices `ρ` and `σ` is regularly varying with
index `ρ + σ`. -/
theorem IsRegularlyVarying.mul {ρ σ : ℝ} {U V : ℝ → ℝ} (hU : IsRegularlyVarying ρ U)
    (hV : IsRegularlyVarying σ V) : IsRegularlyVarying (ρ + σ) (fun t ↦ U t * V t) where
  eventually_pos := by
    filter_upwards [hU.eventually_pos, hV.eventually_pos] with t hUt hVt using mul_pos hUt hVt
  tendsto_div x hx := by
    rw [Real.rpow_add hx]
    refine ((hU.tendsto_div x hx).mul (hV.tendsto_div x hx)).congr
      (fun t ↦ ?_)
    rw [mul_div_mul_comm]

/-- The reciprocal of a function regularly varying with index `ρ` is regularly varying with
index `-ρ`. -/
theorem IsRegularlyVarying.inv {ρ : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U) :
    IsRegularlyVarying (-ρ) (fun t ↦ (U t)⁻¹) where
  eventually_pos := by
    filter_upwards [h.eventually_pos] with t ht using inv_pos.2 ht
  tendsto_div x hx := by
    rw [Real.rpow_neg hx.le]
    refine ((h.tendsto_div x hx).inv₀ (Real.rpow_pos_of_pos hx ρ).ne').congr (fun t ↦ ?_)
    rw [inv_div_inv, inv_div]

/-- A function asymptotic to a positive multiple of a regularly varying function is regularly
varying with the same index: if `V t / U t → k > 0`, then `V` varies like `U`. -/
theorem IsRegularlyVarying.of_tendsto_div {ρ k : ℝ} {U V : ℝ → ℝ} (h : IsRegularlyVarying ρ U)
    (hVU : Tendsto (fun t ↦ V t / U t) atTop (𝓝 k)) (hk : 0 < k) : IsRegularlyVarying ρ V := by
  have hV : ∀ᶠ t in atTop, 0 < V t := by
    filter_upwards [h.eventually_pos, hVU.eventually (lt_mem_nhds hk)] with t hUt hVUt
    simpa [hUt.ne'] using mul_pos hVUt hUt
  refine ⟨hV, fun x hx ↦ ?_⟩
  have := ((hVU.comp (tendsto_id.atTop_mul_const hx)).mul (h.tendsto_div x hx)).mul
    (hVU.inv₀ hk.ne')
  rw [mul_right_comm, mul_inv_cancel₀ hk.ne', one_mul] at this
  refine this.congr' ?_
  filter_upwards [h.eventually_pos, hV, eventually_comp_mul h.eventually_pos hx] with t ht hVt htx
  simp only [Function.comp_apply, id]
  field_simp

/-- **Geometric growth bound.** If `U` is regularly varying with index `ρ`, `1 ≤ b` and
`b ^ ρ < r`, then eventually `U (x bᵏ) > 0` and `U (x bᵏ) ≤ rᵏ U x` for every `k`: the ratio
`U (y b) / U y` tends to `b ^ ρ`, so it is eventually at most `r`, and the bound iterates. -/
theorem IsRegularlyVarying.eventually_le_pow_mul {ρ : ℝ} {U : ℝ → ℝ}
    (hU : IsRegularlyVarying ρ U) {b r : ℝ} (hb : 1 ≤ b) (hr : b ^ ρ < r) :
    ∀ᶠ x in atTop, (∀ k : ℕ, 0 < U (x * b ^ k)) ∧ ∀ k : ℕ, U (x * b ^ k) ≤ r ^ k * U x := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hr0 : 0 ≤ r := ((Real.rpow_pos_of_pos hb0 ρ).trans hr).le
  obtain ⟨x₀, hx₀⟩ := (hU.eventually_pos.and ((hU.tendsto_div b hb0).eventually
    (gt_mem_nhds hr))).exists_forall_of_atTop
  have hge (x : ℝ) (hx : max x₀ 1 ≤ x) (k : ℕ) : max x₀ 1 ≤ x * b ^ k :=
    hx.trans (le_mul_of_one_le_right ((lt_max_of_lt_right one_pos).le.trans hx)
      (one_le_pow₀ hb))
  filter_upwards [eventually_ge_atTop (max x₀ 1)] with x hx
  refine ⟨fun k ↦ (hx₀ _ ((le_max_left _ _).trans (hge x hx k))).1, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hx₀ _ ((le_max_left _ _).trans (hge x hx k))
    calc U (x * b ^ (k + 1)) = U (x * b ^ k * b) := by rw [pow_succ, mul_assoc]
      _ ≤ r * U (x * b ^ k) := ((div_lt_iff₀ hk.1).1 hk.2).le
      _ ≤ r * (r ^ k * U x) := mul_le_mul_of_nonneg_left ih hr0
      _ = r ^ (k + 1) * U x := by ring

/-- **Power domination of a monotone function by a regularly varying one.** Let `G` be regularly
varying with index `ρ`, not necessarily measurable, and let `U` be nondecreasing on `[0, ∞)` with
`U ≤ M G` near `∞` for some `M ≥ 0`. For every nonnegative `σ > ρ`, eventually
`U (x v) ≤ M (1 + (2 v) ^ σ) G x` for all `v ≥ 0` at once. -/
theorem IsRegularlyVarying.eventually_comp_mul_le {ρ σ M : ℝ} {U G : ℝ → ℝ}
    (hG : IsRegularlyVarying ρ G) (hU : MonotoneOn U (Ici 0)) (hM : 0 ≤ M)
    (hUG : ∀ᶠ x in atTop, U x ≤ M * G x) (hσ : 0 ≤ σ) (hρσ : ρ < σ) :
    ∀ᶠ x in atTop, ∀ v ≥ 0, U (x * v) ≤ M * (1 + (2 * v) ^ σ) * G x := by
  have h2 : (2 : ℝ) ^ ρ < 2 ^ σ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hρσ
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hUG
  filter_upwards [hG.eventually_le_pow_mul one_le_two h2, eventually_ge_atTop x₀,
    eventually_ge_atTop 0, hG.eventually_pos] with x hx hxx₀ hx0 hGx v hv
  have hMG : 0 ≤ M * G x := mul_nonneg hM hGx.le
  have hpow : 0 ≤ (2 * v) ^ σ := by positivity
  rcases le_total v 1 with hv1 | hv1
  · calc U (x * v) ≤ U x := hU (mul_nonneg hx0 hv) hx0 (mul_le_of_le_one_right hx0 hv1)
      _ ≤ M * G x := hx₀ x hxx₀
      _ ≤ M * (1 + (2 * v) ^ σ) * G x := by linarith [mul_nonneg hMG hpow]
  -- For `v ≥ 1`, compare with the dyadic point `2 ^ j ∈ [v, 2 v]`.
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hv1 one_lt_two
  have hj : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
  calc U (x * v) ≤ U (x * 2 ^ (n + 1)) :=
        hU (mul_nonneg hx0 hv) (mul_nonneg hx0 (zero_le_one.trans hj))
          (mul_le_mul_of_nonneg_left hn'.le hx0)
    _ ≤ M * G (x * 2 ^ (n + 1)) := hx₀ _ (hxx₀.trans (le_mul_of_one_le_right hx0 hj))
    _ ≤ M * ((2 ^ σ) ^ (n + 1) * G x) := mul_le_mul_of_nonneg_left (hx.2 _) hM
    _ = M * G x * (2 ^ (n + 1)) ^ σ := by rw [Real.rpow_pow_comm zero_le_two]; ring
    _ ≤ M * G x * (2 * v) ^ σ := by
      gcongr
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hn zero_le_two
    _ ≤ M * (1 + (2 * v) ^ σ) * G x := by linarith

/-- The index of a regularly varying function that is nondecreasing near `∞` is nonnegative. -/
theorem IsRegularlyVarying.nonneg_of_monotoneOn {ρ x₀ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : MonotoneOn U (Ici x₀)) : 0 ≤ ρ := by
  have h1 : (2 : ℝ) ^ (0 : ℝ) ≤ 2 ^ ρ := by
    rw [Real.rpow_zero]
    refine ge_of_tendsto (h.tendsto_div 2 two_pos) ?_
    filter_upwards [h.eventually_pos, eventually_ge_atTop x₀, eventually_ge_atTop 0]
      with t ht htx ht0
    have hle : t ≤ t * 2 := le_mul_of_one_le_right ht0 one_le_two
    exact (one_le_div ht).2 (hU htx (htx.trans hle) hle)
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h1

/-- The index of a regularly varying function is unique. -/
theorem IsRegularlyVarying.unique {ρ σ : ℝ} {U : ℝ → ℝ} (hρ : IsRegularlyVarying ρ U)
    (hσ : IsRegularlyVarying σ U) : ρ = σ := by
  have h2 : (2 : ℝ) ^ ρ = 2 ^ σ :=
    tendsto_nhds_unique (hρ.tendsto_div 2 two_pos) (hσ.tendsto_div 2 two_pos)
  have := congrArg Real.log h2
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at this
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' this

/-! ### The limit of the ratios is a power -/

/-- If `U` is eventually positive, the limit `h` of the ratios `U (t x) / U t` is multiplicative
on `(0, ∞)`. -/
private theorem limit_mul_of_tendsto_div {U h : ℝ → ℝ} (hpos : ∀ᶠ t in atTop, 0 < U t)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (h x))) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : h (x * y) = h x * h y := by
  have hy' : Tendsto (fun t ↦ U (t * x * y) / U (t * x)) atTop (𝓝 (h y)) :=
    (hlim y hy).comp (tendsto_id.atTop_mul_const hx)
  refine tendsto_nhds_unique (hlim (x * y) (mul_pos hx hy)) ?_
  rw [mul_comm (h x)]
  refine (hy'.mul (hlim x hx)).congr' ?_
  filter_upwards [eventually_comp_mul hpos hx] with t ht
  rw [div_mul_div_cancel₀ ht.ne', mul_assoc]

/-- If `U` is eventually positive, the limit `h` of the ratios `U (t x) / U t` is positive on
`(0, ∞)`. -/
private theorem limit_pos_of_tendsto_div {U h : ℝ → ℝ} (hpos : ∀ᶠ t in atTop, 0 < U t)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (h x))) {x : ℝ}
    (hx : 0 < x) : 0 < h x := by
  have hnonneg : ∀ y > 0, 0 ≤ h y := fun y hy ↦ ge_of_tendsto (hlim y hy) <| by
    filter_upwards [hpos, eventually_comp_mul hpos hy] with t ht hty using
      div_nonneg hty.le ht.le
  have h1 : h 1 = 1 := tendsto_nhds_unique (hlim 1 one_pos) <| tendsto_const_nhds.congr' <| by
    filter_upwards [hpos] with t ht
    rw [mul_one, div_self ht.ne']
  refine (hnonneg x hx).lt_of_ne fun h0 ↦ ?_
  have := limit_mul_of_tendsto_div hpos hlim hx (inv_pos.2 hx)
  rw [mul_inv_cancel₀ hx.ne', h1, ← h0, zero_mul] at this
  exact one_ne_zero this

/-- **The limit of the ratios is a power.** If `U` is measurable and eventually positive and
`U (t x) / U t → h x` as `t → ∞` for every `x > 0`, then `h x = x ^ ρ` on `(0, ∞)` for some
`ρ`. -/
theorem exists_rpow_of_tendsto_div {U h : ℝ → ℝ} (hU : Measurable U)
    (hpos : ∀ᶠ t in atTop, 0 < U t)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (h x))) :
    ∃ ρ : ℝ, ∀ x > 0, h x = x ^ ρ := by
  have hhpos : ∀ x > 0, 0 < h x := fun x hx ↦ limit_pos_of_tendsto_div hpos hlim hx
  -- `φ s = log (h (exp s))` is an additive map `ℝ → ℝ`.
  let φ : ℝ →+ ℝ := AddMonoidHom.mk' (fun s ↦ Real.log (h (Real.exp s))) fun s s' ↦ by
    rw [Real.exp_add, limit_mul_of_tendsto_div hpos hlim (Real.exp_pos s) (Real.exp_pos s'),
      Real.log_mul (hhpos _ (Real.exp_pos s)).ne' (hhpos _ (Real.exp_pos s')).ne']
  -- It is measurable, as the pointwise limit of `s ↦ log (U (n exp s) / U n)`.
  have hφ : Measurable φ := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) s ↦
      Real.log (U (n * Real.exp s) / U n)) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun s ↦ ?_)
    · exact Real.measurable_log.comp
        ((hU.comp (measurable_const_mul _ |>.comp Real.measurable_exp)).div_const _)
    · exact ((hlim _ (Real.exp_pos s)).comp tendsto_natCast_atTop_atTop).log
        (hhpos _ (Real.exp_pos s)).ne'
  -- Being measurable, it is continuous, hence linear.
  have hlin : ∀ s, φ s = s * φ 1 := fun s ↦ by
    simpa using map_real_smul φ (Measure.AddMonoidHom.continuous_of_measurable φ hφ) s 1
  refine ⟨φ 1, fun x hx ↦ ?_⟩
  have hφx : Real.log (h x) = Real.log x * φ 1 := by
    simpa [φ, Real.exp_log hx] using hlin (Real.log x)
  rw [Real.rpow_def_of_pos hx, ← hφx, Real.exp_log (hhpos x hx)]

/-! ### The uniform convergence theorem -/

/-- The set of shifts `s ∈ [c, d]` at which `|f (y + s) - f y| ≥ δ` has Lebesgue measure tending
to `0` as `y → ∞`, when `f` is measurable and `f (y + u) - f y → 0` for every `u`. -/
private theorem tendsto_volume_setOf_le_abs_add_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0)) (c d : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun y ↦ volume {s ∈ Icc c d | δ ≤ |f (y + s) - f y|}) atTop (𝓝 0) := by
  have hmeas : ∀ y, MeasurableSet {s | δ ≤ |f (y + s) - f y|} := fun y ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hf.comp (measurable_const_add y)).sub_const _))
  -- The sets are eventually (indeed always) inside `[c, d]`, and each shift `s` eventually
  -- leaves them, so their measures tend to `volume ∅ = 0`.
  have hlim' := tendsto_measure_of_ae_tendsto_indicator atTop (μ := volume)
    (As := fun y ↦ {s ∈ Icc c d | δ ≤ |f (y + s) - f y|}) MeasurableSet.empty
    (fun y ↦ measurableSet_Icc.inter (hmeas y)) measurableSet_Icc (by simp)
    (Eventually.of_forall fun _ ↦ sep_subset _ _) (ae_of_all _ fun s ↦ ?_)
  · simpa using hlim'
  · filter_upwards [(hlim s).eventually (Metric.ball_mem_nhds 0 hδ)] with y hy
    rw [Real.dist_eq, sub_zero] at hy
    simp [not_le.2 hy]

/-- **Uniform convergence theorem**, additive form. If `f : ℝ → ℝ` is measurable and
`f (y + u) - f y → 0` as `y → ∞` for every `u`, then the convergence is uniform for `u` in every
compact interval `[a, b]`. -/
theorem tendstoUniformlyOn_add_sub_of_tendsto {f : ℝ → ℝ} (hf : Measurable f)
    (hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0)) (a b : ℝ) :
    TendstoUniformlyOn (fun y u ↦ f (y + u) - f y) 0 atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
  -- From the base point `y`, few shifts in `[a, b + 1]` are bad.
  have h₁ := (tendsto_volume_setOf_le_abs_add_sub hf hlim a (b + 1) (half_pos hε)).eventually
    (gt_mem_nhds hhalf)
  -- From every large base point `z`, few shifts in `[0, 1]` are bad.
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 <|
    (tendsto_volume_setOf_le_abs_add_sub hf hlim 0 1 (half_pos hε)).eventually
      (gt_mem_nhds hhalf)
  filter_upwards [h₁, eventually_ge_atTop (Z - a)] with y hy hyZ u hu
  -- Some `w ∈ [0, 1]` is good both from `y + u` and, as the shift `u + w`, from `y`.
  obtain ⟨w, -, hw₁, hw₂⟩ : ∃ w ∈ Icc (0 : ℝ) 1, |f (y + u + w) - f (y + u)| < ε / 2 ∧
      |f (y + (u + w)) - f y| < ε / 2 := by
    by_contra! H
    have hsub : Icc (0 : ℝ) 1 ⊆ {w ∈ Icc 0 1 | ε / 2 ≤ |f (y + u + w) - f (y + u)|} ∪
        (fun w ↦ u + w) ⁻¹' {s ∈ Icc a (b + 1) | ε / 2 ≤ |f (y + s) - f y|} := fun w hw' ↦ by
      by_cases hle : ε / 2 ≤ |f (y + u + w) - f (y + u)|
      · exact Or.inl ⟨hw', hle⟩
      · exact Or.inr ⟨⟨by linarith [hu.1, hw'.1], by linarith [hu.2, hw'.2]⟩,
          H w hw' (not_le.1 hle)⟩
    have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [measure_preimage_add, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hle
    have hlt := ENNReal.add_lt_add (hZ (y + u) (by linarith [hu.1])) hy
    rw [ENNReal.inv_two_add_inv_two] at hlt
    exact (hle.trans_lt hlt).false
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  calc |f (y + u) - f y|
      ≤ |f (y + u + w) - f (y + u)| + |f (y + (u + w)) - f y| := by
        rw [← add_assoc, abs_sub_comm (f (y + u + w))]
        exact abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw₁ hw₂
    _ = ε := add_halves ε

/-- For `U` regularly varying with index `ρ`, the function `f y = log (U (exp y)) - ρ y`
satisfies `f (y + u) - f y → 0` as `y → ∞`, for every `u`. -/
theorem IsRegularlyVarying.tendsto_log_exp_add_sub {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (u : ℝ) :
    Tendsto (fun y ↦ (Real.log (U (Real.exp (y + u))) - ρ * (y + u)) -
      (Real.log (U (Real.exp y)) - ρ * y)) atTop (𝓝 0) := by
  have hu := ((h.tendsto_div _ (Real.exp_pos u)).comp Real.tendsto_exp_atTop).log
    (Real.rpow_pos_of_pos (Real.exp_pos u) ρ).ne'
  rw [Real.log_rpow (Real.exp_pos u), Real.log_exp] at hu
  have hu' := hu.sub_const (ρ * u)
  rw [sub_self] at hu'
  refine hu'.congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually h.eventually_pos,
    Real.tendsto_exp_atTop.eventually (eventually_comp_mul h.eventually_pos (Real.exp_pos u))]
    with y hy hyu
  simp only [Function.comp_apply, Real.exp_add] at hy hyu ⊢
  rw [Real.log_div hyu.ne' hy.ne']
  ring

/-- **Uniform convergence theorem.** If `U` is measurable and regularly varying with index `ρ`,
the convergence `U (t x) / U t → x ^ ρ` is uniform for `x` in every interval `[a, b]` with
`0 < a`. -/
theorem IsRegularlyVarying.tendstoUniformlyOn {ρ : ℝ} {U : ℝ → ℝ} (hU : Measurable U)
    (h : IsRegularlyVarying ρ U) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun t x ↦ U (t * x) / U t) (fun x ↦ x ^ ρ) atTop (Icc a b) := by
  -- The additive form, for `f y = log (U (exp y)) - ρ y`.
  set f : ℝ → ℝ := fun y ↦ Real.log (U (Real.exp y)) - ρ * y with hf_def
  have hf : Measurable f :=
    (Real.measurable_log.comp (hU.comp Real.measurable_exp)).sub (measurable_const_mul ρ)
  have hlim : ∀ u, Tendsto (fun y ↦ f (y + u) - f y) atTop (𝓝 0) := h.tendsto_log_exp_add_sub
  have hunif := tendstoUniformlyOn_add_sub_of_tendsto hf hlim (Real.log a) (Real.log b)
  -- A bound for `x ^ ρ` on `[a, b]`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx.1).ne' : ContinuousOn
      (fun x : ℝ ↦ x ^ ρ) (Icc a b))
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  set η := min 1 (ε / (2 * (|M| + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 h.eventually_pos
  filter_upwards [Real.tendsto_log_atTop.eventually (hunif η hη), eventually_ge_atTop T,
    eventually_ge_atTop (max T 1 / a)] with t ht htT htTa x hx
  have hxpos : 0 < x := ha.trans_le hx.1
  have hta : max T 1 ≤ t * a := by rwa [div_le_iff₀ ha] at htTa
  have htpos : 0 < t := pos_of_mul_pos_left ((lt_max_of_lt_right one_pos).trans_le hta) ha.le
  have hUt : 0 < U t := hT t htT
  have hUtx : 0 < U (t * x) := hT _ <| (le_max_left T 1).trans <| hta.trans <|
    mul_le_mul_of_nonneg_left hx.1 htpos.le
  -- The increment `g` of `f` between `log t` and `log t + log x`.
  set g := f (Real.log t + Real.log x) - f (Real.log t) with hg_def
  have hg : |g| < η := by
    have := ht (Real.log x) ⟨Real.log_le_log ha hx.1, Real.log_le_log hxpos hx.2⟩
    rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at this
  have hratio : U (t * x) / U t = Real.exp g * x ^ ρ := by
    have hlog : Real.log (U (t * x) / U t) = g + Real.log x * ρ := by
      rw [Real.log_div hUtx.ne' hUt.ne', hg_def, hf_def]
      simp only [Real.exp_add, Real.exp_log htpos, Real.exp_log hxpos]
      ring
    rw [← Real.exp_log (div_pos hUtx hUt), hlog, Real.exp_add, Real.rpow_def_of_pos hxpos]
  have hxρ : |x ^ ρ| ≤ |M| + 1 := by
    have := hM x hx
    simp only [id, Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  have hexp : |Real.exp g - 1| ≤ 2 * |g| :=
    Real.abs_exp_sub_one_le (hg.le.trans (min_le_left _ _))
  rw [Real.dist_eq, hratio, ← one_sub_mul, abs_mul, abs_sub_comm]
  calc |Real.exp g - 1| * |x ^ ρ| ≤ 2 * |g| * (|M| + 1) :=
        mul_le_mul hexp hxρ (abs_nonneg _) (by positivity)
    _ < 2 * η * (|M| + 1) := by gcongr
    _ ≤ 2 * (ε / (2 * (|M| + 1))) * (|M| + 1) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

end TauCeti
