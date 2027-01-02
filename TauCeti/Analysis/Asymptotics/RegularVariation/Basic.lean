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
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Function.MeasurableLogarithm
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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

* `TauCeti.isRegularlyVarying_log`: the logarithm is slowly varying;
  `TauCeti.isRegularlyVarying_rpow_mul_log_rpow`: `x ^ α * log x ^ β` is regularly varying with
  index `α`.
* `TauCeti.isRegularlyVarying_rpow`, `TauCeti.isRegularlyVarying_const`,
  `TauCeti.IsRegularlyVarying.congr`, `TauCeti.IsRegularlyVarying.const_mul`,
  `TauCeti.IsRegularlyVarying.mul`, `TauCeti.IsRegularlyVarying.rpow`,
  `TauCeti.IsRegularlyVarying.inv`: powers and positive constants are regularly varying, and
  regular variation is stable under eventual equality, positive scalars, products, real powers and
  inverses;
  `TauCeti.IsRegularlyVarying.of_tendsto_div`: a function asymptotic to a positive multiple of a
  regularly varying function is regularly varying with the same index;
  `TauCeti.IsRegularlyVarying.unique`: the index is unique.
* `TauCeti.IsRegularlyVarying.eventually_le_pow_mul`: for `1 ≤ b` and `b ^ ρ < r`, eventually
  `U (x bᵏ) ≤ rᵏ U x` for every `k`; `TauCeti.IsRegularlyVarying.eventually_comp_mul_le` turns this
  into a power bound for `U (x v)`, uniform in `v ≥ 0`, when `U` is monotone on `[0, ∞)` and
  dominated by a regularly varying function.
* `TauCeti.IsRegularlyVarying.pos_of_antitone`: a nonincreasing regularly varying function is
  positive everywhere.
* `TauCeti.IsRegularlyVarying.nonneg_of_monotoneOn`: a nondecreasing regularly varying function has
  nonnegative index.
* `TauCeti.IsRegularlyVarying.index_nonpos_of_tendsto_zero`: if `U` tends to zero, then `ρ ≤ 0`,
  with no measurability assumption.
* `TauCeti.exists_rpow_of_tendsto_div`: if `U` is measurable and eventually positive and the
  ratios `U (t x) / U t` converge for every `x > 0`, the limit is a power `x ^ ρ`
  (Bingham–Goldie–Teugels, Theorem 1.4.1; Resnick, Proposition 2.3(i)).
* `TauCeti.tendstoUniformlyOn_add_sub_of_tendsto`: the *uniform convergence theorem* in additive
  form. If `f` is measurable and `f (y + u) - f y → 0` as `y → ∞` for every `u`, the convergence
  is uniform for `u` in every compact interval (Bingham–Goldie–Teugels, Theorem 1.2.1).
* `TauCeti.IsRegularlyVarying.tendstoUniformlyOn`: for measurable regularly varying `U`, the
  convergence `U (t x) / U t → x ^ ρ` is uniform for `x` in every interval `[a, b]` with `0 < a`
  (Bingham–Goldie–Teugels, Theorem 1.5.2; Resnick, Proposition 2.4). In particular
  `U (t x) ≤ C U t` for all large `t` and all such `x`
  (`TauCeti.IsRegularlyVarying.exists_pos_eventually_forall_mem_Icc_le_mul`).
* `TauCeti.IsRegularlyVarying.tendsto_comp_div_of_tendsto_div`: if `U` is measurable on a
  tail and regularly varying, `f i → ∞` and `g i / f i → x > 0`, then `U (g i) / U (f i) → x ^ ρ`.
* `TauCeti.IsRegularlyVarying.tendsto_comp_add_div`: in particular `U (t + c) / U t → 1` for
  every `c`.
* `TauCeti.IsRegularlyVarying.comp_of_tendsto_div`: if `U` is measurable and regularly varying and
  `g t / t → c > 0`, then `U ∘ g` is regularly varying with the same index. This applies to the
  integer parts `g t = ⌊t⌋₊` and `g t = ⌈t⌉₊`, with `c = 1`.

## Implementation notes

The uniform convergence theorem is proved by a measure argument. By dominated convergence, the
set of shifts `s` in a fixed bounded interval at which `|f (y + s) - f y|` is not small has
Lebesgue measure tending to `0` as `y → ∞`. For `u ∈ [a, b]` and `y` large, the bad shifts
`w ∈ [0, 1]` from the base point `y + u` and the bad shifts `u + w` from the base point `y` then
have total measure less than `1`, so some `w ∈ [0, 1]` is good for both, and
`f (y + u) - f y` is the difference of two small increments. The multiplicative statements follow
by applying the additive ones to `y ↦ log (U (exp y))`. Measurability enters the power theorem
through the description of the measurable multiplicative functions on `(0, ∞)` as powers
(`TauCeti.exists_eq_rpow_of_map_mul_Ioi`).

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

/-- The logarithm is slowly varying, that is, regularly varying with index `0`. -/
theorem isRegularlyVarying_log : IsRegularlyVarying 0 Real.log where
  eventually_pos := (eventually_gt_atTop 1).mono fun _ ↦ Real.log_pos
  tendsto_div x hx := by
    have h := ((tendsto_const_nhds (x := Real.log x)).div_atTop Real.tendsto_log_atTop).const_add 1
    rw [add_zero] at h
    rw [Real.rpow_zero]
    refine h.congr' ((eventually_gt_atTop 1).mono fun t ht ↦ ?_)
    dsimp only
    rw [Real.log_mul (one_pos.trans ht).ne' hx.ne', add_div, div_self (Real.log_pos ht).ne']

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

/-- A real power of a regularly varying function is regularly varying, and the index is multiplied
by the exponent. -/
theorem IsRegularlyVarying.rpow {ρ : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U) (s : ℝ) :
    IsRegularlyVarying (ρ * s) (fun t ↦ U t ^ s) where
  eventually_pos := h.eventually_pos.mono fun _ ht ↦ Real.rpow_pos_of_pos ht s
  tendsto_div x hx := by
    rw [Real.rpow_mul hx.le]
    refine ((h.tendsto_div x hx).rpow_const (.inl (Real.rpow_pos_of_pos hx ρ).ne')).congr' ?_
    filter_upwards [h.eventually_pos, eventually_comp_mul h.eventually_pos hx] with t ht htx
    exact Real.div_rpow htx.le ht.le s

/-- The function `x ^ α * log x ^ β` is regularly varying with index `α`, for all real `α`
and `β`. -/
theorem isRegularlyVarying_rpow_mul_log_rpow (α β : ℝ) :
    IsRegularlyVarying α fun x ↦ x ^ α * Real.log x ^ β := by
  simpa only [zero_mul, add_zero] using
    (isRegularlyVarying_rpow α).mul (isRegularlyVarying_log.rpow β)

/-- The reciprocal of a function regularly varying with index `ρ` is regularly varying with
index `-ρ`. -/
theorem IsRegularlyVarying.inv {ρ : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U) :
    IsRegularlyVarying (-ρ) (fun t ↦ (U t)⁻¹) := by
  simpa only [Real.rpow_neg_one, mul_neg_one] using h.rpow (-1)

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

/-- A nonincreasing regularly varying function is positive everywhere. -/
theorem IsRegularlyVarying.pos_of_antitone {ρ : ℝ} {U : ℝ → ℝ} (h : IsRegularlyVarying ρ U)
    (hU : Antitone U) (x : ℝ) : 0 < U x := by
  obtain ⟨y, hy, hxy⟩ := (h.eventually_pos.and (eventually_ge_atTop x)).exists
  exact hy.trans_le (hU hxy)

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

/-- A regularly varying function that tends to zero at infinity has nonpositive index. The function
need not be measurable. -/
theorem IsRegularlyVarying.index_nonpos_of_tendsto_zero {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : Tendsto U atTop (𝓝 0)) : ρ ≤ 0 := by
  by_contra! hρ
  obtain ⟨x, ⟨hpos, hbound⟩, hx, hx0⟩ :=
    ((h.inv.eventually_le_pow_mul one_le_two
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hρ))).and
      (h.eventually_pos.and (eventually_gt_atTop (0 : ℝ)))).exists
  have hseq : Tendsto (fun k : ℕ ↦ x * 2 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).const_mul_atTop hx0
  obtain ⟨k, hk⟩ := ((hU.comp hseq).eventually (gt_mem_nhds hx)).exists
  have hb : (U (x * 2 ^ k))⁻¹ ≤ (U x)⁻¹ := by
    simpa only [one_pow, one_mul] using hbound k
  have hle : U x ≤ U (x * 2 ^ k) :=
    (inv_le_inv₀ (inv_pos.1 (hpos k)) hx).1 hb
  exact (not_le_of_gt hk) hle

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

/-- **The limit of the ratios is a power.** If `U` is measurable and eventually positive and
`U (t x) / U t → h x` as `t → ∞` for every `x > 0`, then `h x = x ^ ρ` on `(0, ∞)` for some
`ρ`. -/
theorem exists_rpow_of_tendsto_div {U h : ℝ → ℝ} (hU : Measurable U)
    (hpos : ∀ᶠ t in atTop, 0 < U t)
    (hlim : ∀ x > 0, Tendsto (fun t ↦ U (t * x) / U t) atTop (𝓝 (h x))) :
    ∃ ρ : ℝ, ∀ x > 0, h x = x ^ ρ := by
  refine exists_eq_rpow_of_map_mul_Ioi ?_
    (fun x hx y hy ↦ limit_mul_of_tendsto_div hpos hlim hx hy) (ne_of_eq_of_ne ?_ one_ne_zero)
  · -- `h` is measurable on `(0, ∞)`, as the pointwise limit of `x ↦ U (n x) / U n`.
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (x : Ioi (0 : ℝ)) ↦
      U (n * x) / U n) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ ?_)
    · exact (hU.comp (measurable_subtypeVal.const_mul _)).div_const _
    · exact (hlim x x.property).comp tendsto_natCast_atTop_atTop
  · refine tendsto_nhds_unique (hlim 1 one_pos) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos] with t ht
    rw [mul_one, div_self ht.ne']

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

/-- **Ratios at asymptotically proportional arguments.** If `U` is measurable on a tail and
regularly varying with index `ρ`, then `U (g i) / U (f i) → x ^ ρ` along any filter on which
`f i → ∞` and `g i / f i → x`, for `x > 0`. -/
theorem IsRegularlyVarying.tendsto_comp_div_of_tendsto_div {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : ∃ b : ℝ, Measurable fun t : Ici b ↦ U t)
    {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : Tendsto f l atTop) (hgf : Tendsto (fun i ↦ g i / f i) l (𝓝 x)) :
    Tendsto (fun i ↦ U (g i) / U (f i)) l (𝓝 (x ^ ρ)) := by
  obtain ⟨b, hb⟩ := hU
  obtain ⟨V, hV, hEq⟩ :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ici).exists_measurable_extend hb (fun _ ↦ ⟨0⟩)
  have he : U =ᶠ[atTop] V :=
    eventuallyEq_of_mem (Ici_mem_atTop b) fun t ht ↦ (congrFun hEq ⟨t, ht⟩).symm
  have hg : Tendsto g l atTop := by
    refine (hgf.pos_mul_atTop hx hf).congr' ?_
    filter_upwards [hf.eventually_gt_atTop 0] with i hi using div_mul_cancel₀ _ hi.ne'
  have hunif := (h.congr he).tendstoUniformlyOn hV (half_pos hx) (b := 2 * x)
  have hx' : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (half_lt_self hx) (by linarith)
  refine ((hunif.comp_tendsto hf).tendsto_comp
    (Real.continuousAt_rpow_const x ρ (Or.inl hx.ne')).continuousWithinAt
    (by rwa [nhdsWithin_eq_nhds.2 hx'])).congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0, hf.eventually he, hg.eventually he] with i hi hfi hgi
  simp [mul_div_cancel₀ _ hi.ne', hfi, hgi]

/-- **Bounded shifts of the argument.** If `U` is measurable on a tail and regularly varying, then
`U (t + c) / U t → 1` as `t → ∞`, for every `c`. -/
theorem IsRegularlyVarying.tendsto_comp_add_div {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : ∃ b : ℝ, Measurable fun t : Ici b ↦ U t) (c : ℝ) :
    Tendsto (fun t ↦ U (t + c) / U t) atTop (𝓝 1) := by
  have hratio : Tendsto (fun t : ℝ ↦ (t + c) / t) atTop (𝓝 1) := by
    simpa using tendsto_add_div_add_atTop c 0
  simpa only [Real.one_rpow, id] using
    h.tendsto_comp_div_of_tendsto_div hU one_pos tendsto_id hratio

/-- **Composition with an asymptotically linear function.** If `U` is measurable and regularly
varying with index `ρ`, and `g t / t → c` as `t → ∞` for some `c > 0`, then `t ↦ U (g t)` is
regularly varying with index `ρ`. No measurability of `g` is needed. -/
theorem IsRegularlyVarying.comp_of_tendsto_div {ρ c : ℝ} {U g : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : Measurable U) (hc : 0 < c)
    (hg : Tendsto (fun t ↦ g t / t) atTop (𝓝 c)) : IsRegularlyVarying ρ fun t ↦ U (g t) :=
  h.of_tendsto_div
    (h.tendsto_comp_div_of_tendsto_div ⟨0, hU.comp measurable_subtypeVal⟩ hc tendsto_id hg)
    (Real.rpow_pos_of_pos hc ρ)

/-- A measurable regularly varying function is comparable to itself on bounded ratios: for
`0 < a` there is `C > 0` such that eventually `U (t x) ≤ C U t` for all `x ∈ [a, b]`. -/
theorem IsRegularlyVarying.exists_pos_eventually_forall_mem_Icc_le_mul {ρ : ℝ} {U : ℝ → ℝ}
    (h : IsRegularlyVarying ρ U) (hU : Measurable U) {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b, U (t * x) ≤ C * U t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx.1).ne' : ContinuousOn
      (fun x : ℝ ↦ x ^ ρ) (Icc a b))
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h.tendstoUniformlyOn hU (b := b) ha) 1 one_pos,
    h.eventually_pos] with t ht hUt x hx
  have h1 := (abs_lt.1 (Real.dist_eq _ _ ▸ ht x hx)).1
  have h2 : x ^ ρ ≤ |M| := (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))
  rw [← div_le_iff₀ hUt]
  linarith

end TauCeti
