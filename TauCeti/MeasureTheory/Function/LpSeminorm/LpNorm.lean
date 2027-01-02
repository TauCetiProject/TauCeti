/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Bounds for the real-valued `Lᵖ` norm

A pointwise bound `‖f x‖ ≤ c ‖g x‖` almost everywhere bounds the real-valued `Lᵖ` norm:
`lpNorm f p μ ≤ c * lpNorm g p μ` (`MeasureTheory.lpNorm_le_mul_lpNorm_of_ae_le_mul`). This is
the `lpNorm` form of Mathlib's `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`. Since
`lpNorm` is `0` off `Lᵖ`, the hypothesis `g ∈ Lᵖ(μ)` is needed. It is the estimate for
multiplication by a bounded measurable coefficient, as for the lower-order terms of a
differential operator.

A pointwise bound `‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖` by functions dominated by `f` bounds the `Lᵖ` norm by
a sum for `1 ≤ p`, `lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ`
(`MeasureTheory.lpNorm_le_sum_lpNorm_of_ae_le_sum`, and
`MeasureTheory.lpNorm_le_sum_lpNorm_of_memLp_imp` for summands which are in `Lᵖ` when the function
is).

Scaling by a constant `c ≥ 0` multiplies the `Lᵖ` norm by `c`
(`MeasureTheory.lpNorm_const_smul_of_nonneg`). More generally, scalar multiplication by a function
bounded by `c` multiplies the `Lᵖ` norm by at most `c`
(`MeasureTheory.lpNorm_smul_le_mul_lpNorm_of_ae_le`), and keeps an `Lᵖ` function in `Lᵖ` when it
is measurable (`MeasureTheory.memLp_smul_and_lpNorm_smul_le_of_ae_le`). In particular, a cutoff
with values in `[0, 1]` does not increase the `Lᵖ` norm
(`MeasureTheory.lpNorm_smul_le_of_range_subset_Icc`). For `1 ≤ p`, the lower-order terms
`⟪b, G⟫ + c V` of a second-order operator over `ℝ` or `ℂ`, with `‖b‖ ≤ β` and `‖c‖ ≤ γ`, lie in
`Lᵖ` with norm at most `β ‖G‖ + γ ‖V‖` (`MeasureTheory.memLp_inner_add_mul_and_lpNorm_le`), so
they can be moved to the right-hand side of an equation
(`MeasureTheory.Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq`).

For a natural exponent `n ≠ 0`, the `n`-th power of the `Lⁿ` norm of an almost everywhere
strongly measurable function is the integral of `‖f‖ⁿ`
(`MeasureTheory.lpNorm_natCast_pow_eq_integral_norm_pow`); for `n = 2` this is the squared `L²`
norm as the integral of the squared pointwise norm, the analogue of Mathlib's
`MeasureTheory.lpNorm_one_eq_integral_norm`.

For `p ≠ 0`, a function in `Lᵖ` that is nonzero on a set of positive measure has a positive `Lᵖ`
norm (`MeasureTheory.MemLp.lpNorm_pos_of_frequently_ne_zero`). For positive real-valued norms,
comparing their logarithms is the same as comparing the extended norms `eLpNorm`
(`MeasureTheory.log_lpNorm_le_log_lpNorm_iff`). The two functions may live on different measure
spaces and have different exponents.

For a natural number `k` and `g, h ∈ Lᵏ⁺¹`, Hölder's inequality reads `∫ ‖g‖ᵏ ‖h‖ ≤ ‖g‖ᵏ ‖h‖` with
the `Lᵏ⁺¹` norms on the right (`MeasureTheory.MemLp.integral_norm_pow_mul_norm_le`). For
`f, g ∈ Lᵏ` it bounds the integral of `(‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖`, which controls the difference of the
values of a `k`-homogeneous polynomial at `f` and at `g`
(`MeasureTheory.MemLp.integral_norm_add_norm_pow_mul_norm_sub_le`).

For a right-invariant measure on an additive group, translation does not change the `Lᵖ` norm
(`MeasureTheory.lpNorm_comp_sub_right`).

On a finite type with measurable singletons and a finite measure, the `Lᵖ` norm for `0 < p < ∞`
is the finite sum `(∑ x, μ {x} ‖f x‖ ^ p) ^ (1 / p)`
(`MeasureTheory.lpNorm_eq_sum_norm_rpow_toReal`).
The `Lᵖ` norm of a point mass `Pi.single x a` for `0 < p < ∞` is `‖a‖ * μ {x} ^ (1 / p)`
(`MeasureTheory.lpNorm_single`).
For a probability measure, `lpNorm f p μ` is monotone in `p` up to any exponent at which `f` is
in `Lᵖ` (`MeasureTheory.lpNorm_le_lpNorm_of_exponent_le`).

Additional helpers convert `eLpNorm` estimates into bounds for the Bochner `L¹` integral
`∫ x, ‖f x‖ ∂μ`:
* `MeasureTheory.Integrable.integral_norm_le_integral_norm_of_eLpNorm_one_le` — transfers
  `eLpNorm f 1 μ ≤ eLpNorm g 1 μ` to `∫ x, ‖f x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ` when `g` is integrable.
* `MeasureTheory.integral_norm_lt_of_eLpNorm_one_lt_ofReal` — transfers
  `eLpNorm f 1 μ < ENNReal.ofReal η` to `∫ x, ‖f x‖ ∂μ < η` with no extra hypotheses.

Convergence of scalar integrals of powers of pointwise norms gives convergence of the `Lᵖ`
norm of scalar multiples of composed functions
(`MeasureTheory.tendsto_lpNorm_smul_comp_of_tendsto_integral`). This applies to arbitrary
measures and index filters and requires only eventual strong measurability of the products.

An `eLpNorm` bound by a finite constant `C` gives both `f ∈ Lᵖ(μ)` and
`lpNorm f p μ ≤ C.toReal` (`MeasureTheory.memLp_and_lpNorm_le_of_eLpNorm_le`).

An almost everywhere bound `‖g x‖ ≤ β` bounds the real `L^∞` norm,
`(eLpNorm g ⊤ μ).toReal ≤ max β 0` (`MeasureTheory.toReal_eLpNorm_top_le_max_of_ae_bound`). For
`0 ≤ β` it gives `g ∈ L^∞(μ)` with real norm at most `β`
(`MeasureTheory.memLp_top_and_toReal_eLpNorm_top_le_of_ae_bound`). So a function within `S` of
an essentially bounded `g` is essentially bounded, with `L^∞` norm at most `S + ‖g‖_∞`
(`MeasureTheory.memLp_top_and_toReal_eLpNorm_top_le_of_ae_norm_sub_le`). On a finite measure
space, for `f ∈ L^q`, `1 ≤ q`, a scalar coefficient `‖c‖ ≤ Γ` and an essentially bounded
`u`, `‖f - c • u‖_q ≤ ‖f‖_q + Γ μ(X)^{1/q} ‖u‖_∞`
(`MeasureTheory.memLp_sub_smul_and_toReal_eLpNorm_le`).
-/

public section

open Filter
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

variable {α F G : Type*} {m : MeasurableSpace α} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {p : ℝ≥0∞} {μ : Measure α}

/-- An `eLpNorm` bound by a finite constant `C` puts `f` in `Lᵖ(μ)`, for `p ≠ 0`, and bounds its
real-valued norm: `lpNorm f p μ ≤ C.toReal`. -/
theorem memLp_and_lpNorm_le_of_eLpNorm_le {f : α → F} {C : ℝ≥0∞} (hp : p ≠ 0) (hC : C ≠ ⊤)
    (hf : eLpNorm f p μ ≤ C) : MemLp f p μ ∧ lpNorm f p μ ≤ C.toReal := by
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2 (hf.trans_lt hC.lt_top), ?_⟩
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_mono hC hf

/-- **A pointwise bound bounds `lpNorm`.** If `g ∈ Lᵖ(μ)` and `‖f x‖ ≤ c ‖g x‖` for almost every
`x`, then `lpNorm f p μ ≤ c * lpNorm g p μ`. -/
theorem lpNorm_le_mul_lpNorm_of_ae_le_mul {f : α → F} {g : α → G} {c : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    lpNorm f p μ ≤ c * lpNorm g p μ := by
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` the bound forces `f = 0` and `g = 0` almost everywhere.
    obtain ⟨hf0, hg0⟩ := eLpNorm_eq_zero_and_zero_of_ae_le_mul_neg h hc p
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, hf0, hg0, ENNReal.toReal_zero, mul_zero]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p)

/-- **A pointwise bound by a sum bounds `lpNorm` by a sum**, for summands which are in `Lᵖ(μ)`
when `f` is. For `1 ≤ p`, if `‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖` for almost every `x` and `f ∈ Lᵖ(μ)`
implies `g i ∈ Lᵖ(μ)`, then `lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ`. If `f` is not in
`Lᵖ(μ)`, its norm is `0`. -/
theorem lpNorm_le_sum_lpNorm_of_memLp_imp (hp : 1 ≤ p) {ι : Type*} {s : Finset ι} {f : α → F}
    {g : ι → α → G} (hgm : MemLp f p μ → ∀ i ∈ s, MemLp (g i) p μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ := by
  by_cases hf : MemLp f p μ
  · replace hgm := hgm hf
    calc lpNorm f p μ ≤ 1 * lpNorm (∑ i ∈ s, fun x ↦ ‖g i x‖) p μ :=
          lpNorm_le_mul_lpNorm_of_ae_le_mul hf.aestronglyMeasurable
            (memLp_finsetSum' _ fun i hi ↦ (hgm i hi).norm) <| hfg.mono fun x hx ↦ by
              rwa [one_mul, Finset.sum_apply,
                Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ∑ i ∈ s, lpNorm (fun x ↦ ‖g i x‖) p μ := by
          rw [one_mul]
          exact lpNorm_sum_le (fun i hi ↦ (hgm i hi).norm) hp
      _ = ∑ i ∈ s, lpNorm (g i) p μ :=
          Finset.sum_congr rfl fun i hi ↦ lpNorm_norm (hgm i hi).aestronglyMeasurable p
  · rw [lpNorm_of_not_memLp hf]
    exact Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg

/-- **A pointwise bound by a sum bounds `lpNorm` by a sum.** For `1 ≤ p`, if
`‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖` and each `g i` is almost everywhere strongly measurable with
`‖g i x‖ ≤ ‖f x‖`, both for almost every `x`, then
`lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ`. No integrability is assumed: if `f` is not in
`Lᵖ(μ)`, its norm is `0`. -/
theorem lpNorm_le_sum_lpNorm_of_ae_le_sum (hp : 1 ≤ p) {ι : Type*} {s : Finset ι} {f : α → F}
    {g : ι → α → G} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ)
    (hgf : ∀ i ∈ s, ∀ᵐ x ∂μ, ‖g i x‖ ≤ ‖f x‖) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ :=
  lpNorm_le_sum_lpNorm_of_memLp_imp hp (fun hf i hi ↦ hf.of_le (hg i hi) (hgf i hi)) hfg

/-- If `g` is integrable and `eLpNorm f 1 μ ≤ eLpNorm g 1 μ`, then
`∫ x, ‖f x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ`. No measurability hypothesis on `f` is needed: finiteness of
`eLpNorm f 1 μ` follows from the inequality. -/
theorem Integrable.integral_norm_le_integral_norm_of_eLpNorm_one_le {f : α → F} {g : α → G}
    (hg : Integrable g μ) (h : eLpNorm f 1 μ ≤ eLpNorm g 1 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ := by
  have hg1 : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hg1.eLpNorm_ne_top h)
  rw [← lpNorm_one_eq_integral_norm hf, ← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable,
    ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg1.eLpNorm_ne_top h

/-- If `eLpNorm f 1 μ < ENNReal.ofReal η`, then `∫ x, ‖f x‖ ∂μ < η`. Neither integrability of `f`
nor `0 ≤ η` is needed: both follow from the strict inequality. -/
theorem integral_norm_lt_of_eLpNorm_one_lt_ofReal {f : α → F} {η : ℝ}
    (h : eLpNorm f 1 μ < ENNReal.ofReal η) :
    ∫ x, ‖f x‖ ∂μ < η := by
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_lt h)
  rw [← lpNorm_one_eq_integral_norm hf, ← toReal_eLpNorm]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- An almost everywhere bound `‖g x‖ ≤ β` bounds the real `L^∞` norm of `g` by `max β 0`. The
`max` is needed because `β` may be negative, which forces `μ = 0`. -/
theorem toReal_eLpNorm_top_le_max_of_ae_bound {g : α → F} (hg : AEStronglyMeasurable g μ)
    {β : ℝ} (hgβ : ∀ᵐ x ∂μ, ‖g x‖ ≤ β) : (eLpNorm g ⊤ μ).toReal ≤ max β 0 := by
  rw [eLpNorm_exponent_top hg]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    ((eLpNormEssSup_le_of_ae_bound hgβ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- An almost everywhere strongly measurable function with `‖g x‖ ≤ β` almost everywhere, `0 ≤ β`,
lies in `L^∞(μ)`, with real norm at most `β`. -/
theorem memLp_top_and_toReal_eLpNorm_top_le_of_ae_bound {g : α → F}
    (hg : AEStronglyMeasurable g μ) {β : ℝ} (hβ : 0 ≤ β) (hgβ : ∀ᵐ x ∂μ, ‖g x‖ ≤ β) :
    MemLp g ⊤ μ ∧ (eLpNorm g ⊤ μ).toReal ≤ β :=
  ⟨memLp_top_of_bound hg β hgβ,
    (toReal_eLpNorm_top_le_max_of_ae_bound hg hgβ).trans_eq (max_eq_left hβ)⟩

/-- A function within `S` of an essentially bounded function is essentially bounded: if
`g ∈ L^∞(μ)` and `‖u x - g x‖ ≤ S` almost everywhere, with `0 ≤ S`, then `u ∈ L^∞(μ)` and
`‖u‖_∞ ≤ S + ‖g‖_∞`. -/
theorem memLp_top_and_toReal_eLpNorm_top_le_of_ae_norm_sub_le {u g : α → F} {S : ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : MemLp g ⊤ μ) (hS : 0 ≤ S)
    (h : ∀ᵐ x ∂μ, ‖u x - g x‖ ≤ S) :
    MemLp u ⊤ μ ∧ (eLpNorm u ⊤ μ).toReal ≤ S + (eLpNorm g ⊤ μ).toReal := by
  have hub : ∀ᵐ x ∂μ, ‖u x‖ ≤ S + (eLpNorm g ⊤ μ).toReal := by
    filter_upwards [h, ae_le_lpNorm_exponent_top hg] with x hx hgx
    rw [← toReal_eLpNorm] at hgx
    linarith [norm_sub_norm_le (u x) (g x)]
  exact memLp_top_and_toReal_eLpNorm_top_le_of_ae_bound hu (by positivity) hub

/-- **Multiplication by a bounded coefficient.** On a finite measure space, if `f ∈ L^q`, `1 ≤ q`,
the scalar coefficient `c` is measurable with `‖c‖ ≤ Γ` almost everywhere and `u` is essentially
bounded, then `f - c • u ∈ L^q` with `‖f - c • u‖_q ≤ ‖f‖_q + Γ μ(X)^{1/q} ‖u‖_∞`. -/
theorem memLp_sub_smul_and_toReal_eLpNorm_le [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F] {c : α → 𝕜}
    {f u : α → F} {Γ : ℝ} (hf : MemLp f q μ) (hc : AEStronglyMeasurable c μ)
    (hcΓ : ∀ᵐ x ∂μ, ‖c x‖ ≤ Γ) (hu : MemLp u ⊤ μ) :
    MemLp (fun x => f x - c x • u x) q μ ∧
      (eLpNorm (fun x => f x - c x • u x) q μ).toReal ≤
        (eLpNorm f q μ).toReal + Γ * (μ Set.univ).toReal ^ q.toReal⁻¹ * (eLpNorm u ⊤ μ).toReal := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hΓ : 0 ≤ Γ := by
    obtain ⟨x, hx⟩ := hcΓ.exists
    exact (norm_nonneg _).trans hx
  set U := (eLpNorm u ⊤ μ).toReal
  -- `‖c • u‖ ≤ Γ ‖u‖_∞` almost everywhere.
  have hcu : ∀ᵐ x ∂μ, ‖c x • u x‖ ≤ Γ * U := by
    filter_upwards [hcΓ, ae_le_lpNorm_exponent_top hu] with x hcx hux
    rw [← toReal_eLpNorm] at hux
    exact (norm_smul_le _ _).trans (mul_le_mul hcx hux (norm_nonneg _) hΓ)
  have hcum : AEStronglyMeasurable (fun x => c x • u x) μ := hc.smul hu.aestronglyMeasurable
  refine ⟨hf.sub (MemLp.of_bound hcum _ hcu), ?_⟩
  have hle := (eLpNorm_sub_le (f := f) (g := fun x => c x • u x) hq).trans
    (add_le_add le_rfl (eLpNorm_le_of_ae_bound (p := q) hcum hcu))
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top (by finiteness), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Scaling by a nonnegative real `c` multiplies `lpNorm` by `c`: the form of Mathlib's
`MeasureTheory.lpNorm_const_smul` without the norm of the scalar. -/
theorem lpNorm_const_smul_of_nonneg [Module ℝ F] [NormSMulClass ℝ F] {c : ℝ} (hc : 0 ≤ c)
    (f : α → F) : lpNorm (c • f) p μ = c * lpNorm f p μ := by
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

/-- **Multiplying by a bounded function.** If `f ∈ Lᵖ(μ)` and `‖ψ x‖ ≤ c` for almost every `x`,
then `lpNorm (ψ • f) p μ ≤ c * lpNorm f p μ`. -/
theorem lpNorm_smul_le_mul_lpNorm_of_ae_le {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {ψ : α → 𝕜} {f : α → F} {c : ℝ} (hf : MemLp f p μ)
    (h : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ c) : lpNorm (fun x => ψ x • f x) p μ ≤ c * lpNorm f p μ := by
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` the bound `‖ψ x‖ ≤ c` forces `μ = 0`.
    obtain rfl : μ = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1
      (h.mono fun x hx => (norm_nonneg (ψ x)).not_gt (hx.trans_lt hc)))
    simp
  by_cases hm : AEStronglyMeasurable (fun x => ψ x • f x) μ
  · exact lpNorm_le_mul_lpNorm_of_ae_le_mul hm hf (h.mono fun _ hx =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  rw [lpNorm_of_not_aestronglyMeasurable hm]
  exact mul_nonneg hc lpNorm_nonneg

/-- **Multiplying by a bounded measurable function stays in `Lᵖ`.** If `f ∈ Lᵖ(μ)` and `ψ` is
almost everywhere strongly measurable with `‖ψ x‖ ≤ c` for almost every `x`, then `ψ • f ∈ Lᵖ(μ)`
and `lpNorm (ψ • f) p μ ≤ c * lpNorm f p μ`. -/
theorem memLp_smul_and_lpNorm_smul_le_of_ae_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F] {ψ : α → 𝕜} {f : α → F} {c : ℝ} (hf : MemLp f p μ)
    (hψ : AEStronglyMeasurable ψ μ) (h : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ c) :
    MemLp (fun x => ψ x • f x) p μ ∧ lpNorm (fun x => ψ x • f x) p μ ≤ c * lpNorm f p μ :=
  ⟨hf.of_le_mul (hψ.smul hf.aestronglyMeasurable) (h.mono fun _ hx =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))),
    lpNorm_smul_le_mul_lpNorm_of_ae_le hf h⟩

/-- **Multiplying by a cutoff.** Scalar multiplication by a real function with values in `[0, 1]`
does not increase the `Lᵖ` norm of an `Lᵖ` function. -/
theorem lpNorm_smul_le_of_range_subset_Icc [SMulZeroClass ℝ F] [IsBoundedSMul ℝ F] {ζ : α → ℝ}
    {f : α → F} (hζ : Set.range ζ ⊆ Set.Icc 0 1) (hf : MemLp f p μ) :
    lpNorm (fun x => ζ x • f x) p μ ≤ lpNorm f p μ := by
  refine (lpNorm_smul_le_mul_lpNorm_of_ae_le hf (c := 1)
    (Eventually.of_forall fun x => ?_)).trans_eq (one_mul _)
  rw [Real.norm_of_nonneg (hζ ⟨x, rfl⟩).1]
  exact (hζ ⟨x, rfl⟩).2

/-- **The lower-order terms lie in `Lᵖ`.** For `1 ≤ p`, let `G ∈ Lᵖ(μ)` take values in an inner
product space over `𝕜 = ℝ` or `ℂ` and `V ∈ Lᵖ(μ)` be `𝕜`-valued, and let `b` and `c` be
measurable with `‖b‖ ≤ β` and `‖c‖ ≤ γ` almost everywhere. Then `⟪b, G⟫ + c V` lies in `Lᵖ(μ)`,
with `Lᵖ` norm at most `β ‖G‖ + γ ‖V‖`. -/
theorem memLp_inner_add_mul_and_lpNorm_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hp : 1 ≤ p) {b G : α → E} {c V : α → 𝕜} {β γ : ℝ}
    (hb : AEStronglyMeasurable b μ) (hbβ : ∀ᵐ x ∂μ, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c μ)
    (hcγ : ∀ᵐ x ∂μ, ‖c x‖ ≤ γ) (hG : MemLp G p μ) (hV : MemLp V p μ) :
    MemLp (fun x => ⟪b x, G x⟫_𝕜 + c x * V x) p μ ∧
      lpNorm (fun x => ⟪b x, G x⟫_𝕜 + c x * V x) p μ ≤ β * lpNorm G p μ + γ * lpNorm V p μ := by
  have hdm : AEStronglyMeasurable (fun x => ⟪b x, G x⟫_𝕜) μ := hb.inner hG.aestronglyMeasurable
  have hdle : ∀ᵐ x ∂μ, ‖⟪b x, G x⟫_𝕜‖ ≤ β * ‖G x‖ := hbβ.mono fun x hx =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hzle : ∀ᵐ x ∂μ, ‖c x * V x‖ ≤ γ * ‖V x‖ := hcγ.mono fun x hx =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hd : MemLp (fun x => ⟪b x, G x⟫_𝕜) p μ := hG.of_le_mul hdm hdle
  refine ⟨hd.add (hV.of_le_mul (hc.mul hV.aestronglyMeasurable) hzle),
    (lpNorm_add_le hd hp).trans ?_⟩
  refine add_le_add (lpNorm_le_mul_lpNorm_of_ae_le_mul hdm hG hdle) ?_
  simpa only [smul_eq_mul] using lpNorm_smul_le_mul_lpNorm_of_ae_le hV hcγ

/-- **Moving the lower-order terms to the right-hand side.** For `1 ≤ p` and `𝕜 = ℝ` or `ℂ`, if
`P + ⟪b, G⟫ + c V = f` almost everywhere, where `f`, `G` and `V` lie in `Lᵖ(μ)` and `‖b‖ ≤ β`,
`‖c‖ ≤ γ` almost everywhere, then `P` agrees almost everywhere with some `g ∈ Lᵖ(μ)` with
`‖g‖ ≤ ‖f‖ + β ‖G‖ + γ ‖V‖`. -/
theorem Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fact (1 ≤ p)] {P : α → 𝕜} {b : α → E}
    {c : α → 𝕜} {β γ : ℝ} (hb : AEStronglyMeasurable b μ) (hbβ : ∀ᵐ x ∂μ, ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c μ) (hcγ : ∀ᵐ x ∂μ, ‖c x‖ ≤ γ) (G : Lp E p μ) (V : Lp 𝕜 p μ)
    (f : Lp 𝕜 p μ) (heq : ∀ᵐ x ∂μ, P x + ⟪b x, G x⟫_𝕜 + c x * V x = f x) :
    ∃ g : Lp 𝕜 p μ, P =ᵐ[μ] g ∧ ‖g‖ ≤ ‖f‖ + β * ‖G‖ + γ * ‖V‖ := by
  obtain ⟨hL, hLle⟩ :=
    memLp_inner_add_mul_and_lpNorm_le Fact.out hb hbβ hc hcγ (Lp.memLp G) (Lp.memLp V)
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hL.coeFn_toLp, ← Lp.norm_eq_lpNorm_of_ae_eq (f := G) .rfl,
    ← Lp.norm_eq_lpNorm_of_ae_eq (f := V) .rfl] at hLle
  refine ⟨f - hL.toLp _, ?_, by linarith [norm_sub_le f (hL.toLp _)]⟩
  filter_upwards [heq, Lp.coeFn_sub f (hL.toLp _), hL.coeFn_toLp] with x hx h1 h2
  rw [h1, Pi.sub_apply, h2, ← hx]
  ring

/-- **The `n`-th power of the `Lⁿ` norm as an integral.** For a natural exponent `n ≠ 0`, the
`n`-th power of the `Lⁿ` norm of an almost everywhere strongly measurable function is the integral
of the `n`-th power of its pointwise norm. -/
theorem lpNorm_natCast_pow_eq_integral_norm_pow {f : α → F} (hf : AEStronglyMeasurable f μ)
    {n : ℕ} (hn : n ≠ 0) : lpNorm f n μ ^ n = ∫ x, ‖f x‖ ^ n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n) hf,
    ENNReal.toReal_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_one]
  simp only [Real.rpow_natCast]

/-- **The `L²` norm as the square root of the integral.** -/
theorem lpNorm_two_eq_sqrt_integral_norm_sq {f : α → F} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_num

/-- For a positive finite exponent, the logarithm of the norm is the logarithm of its moment
divided by the exponent. The identity also respects the zero and nonintegrable conventions for
the real-valued norm and the Bochner integral. -/
theorem log_lpNorm_eq_log_integral_norm_rpow_div {f : α → F}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    Real.log (lpNorm f (.ofReal p) μ) = Real.log (∫ x, ‖f x‖ ^ p ∂μ) / p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ ↦ by positivity
  rcases hnonneg.eq_or_lt with hzero | hpos
  · simp [← hzero, hp.ne']
  · rw [Real.log_rpow hpos]
    ring

/-- For `p ≠ 0`, a function in `Lᵖ` that is nonzero on a set of positive measure has a positive
real-valued `Lᵖ` norm. If `f` vanishes nowhere and the measure is nonzero, the hypothesis follows
from `Filter.Frequently.of_forall`. -/
theorem MemLp.lpNorm_pos_of_frequently_ne_zero {f : α → F} (hf : MemLp f p μ) (hp : p ≠ 0)
    (hf0 : ∃ᵐ x ∂μ, f x ≠ 0) : 0 < lpNorm f p μ :=
  lpNorm_nonneg.lt_of_ne' fun h ↦
    hf0 (((lpNorm_eq_zero hf hp).mp h).mono fun _ hx ↦ not_not.mpr hx)

/-- If the real-valued norms of `f` and `g` are positive, their logarithms compare in the same way
as the extended norms. The functions may have different domains, codomains and exponents. Positivity
makes both extended norms finite, so no `Lᵖ` hypothesis is needed. -/
theorem log_lpNorm_le_log_lpNorm_iff {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}
    {q : ℝ≥0∞} {f : α → F} {g : β → G} (hf : 0 < lpNorm f p μ) (hg : 0 < lpNorm g q ν) :
    Real.log (lpNorm f p μ) ≤ Real.log (lpNorm g q ν) ↔ eLpNorm f p μ ≤ eLpNorm g q ν := by
  rw [Real.log_le_log_iff hf hg]
  rw [← toReal_eLpNorm] at hf hg ⊢
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_le_toReal (ENNReal.toReal_pos_iff.mp hf).2.ne
    (ENNReal.toReal_pos_iff.mp hg).2.ne

/-- **Cauchy–Schwarz for pointwise norms.** The integral of the product of the norms of two
square-integrable functions is bounded by the product of their `L²` norms. -/
theorem MemLp.integral_norm_mul_norm_le_lpNorm_mul_lpNorm {f : α → F} {g : α → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h := Lp.integral_norm_mul_norm_le (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

section NormPow

variable {k : ℕ} {f g : α → F} {h : α → G}

/-- If `g` and `h` are in `Lᵏ⁺¹`, then `‖g‖ᵏ ‖h‖` is integrable. -/
theorem MemLp.integrable_norm_pow_mul_norm (hg : MemLp g (k + 1 : ℕ) μ)
    (hh : MemLp h (k + 1 : ℕ) μ) : Integrable (fun x ↦ ‖g x‖ ^ k * ‖h x‖) μ := by
  refine ((hg.integrable_norm_pow k.succ_ne_zero).add
    (hh.integrable_norm_pow k.succ_ne_zero)).mono'
    ((hg.aestronglyMeasurable.norm.pow k).mul hh.aestronglyMeasurable.norm)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  rcases le_total ‖g x‖ ‖h x‖ with hx | hx
  · calc ‖g x‖ ^ k * ‖h x‖ ≤ ‖h x‖ ^ k * ‖h x‖ := by gcongr
      _ ≤ _ := by rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity)
  · calc ‖g x‖ ^ k * ‖h x‖ ≤ ‖g x‖ ^ k * ‖g x‖ := by gcongr
      _ ≤ _ := by rw [← pow_succ]; exact le_add_of_nonneg_right (by positivity)

/-- **Hölder's inequality for a power and one more factor**: `∫ ‖g‖ᵏ ‖h‖ ≤ ‖g‖ᵏ ‖h‖`, with the
`Lᵏ⁺¹` norms of `g` and `h` on the right. -/
theorem MemLp.integral_norm_pow_mul_norm_le (hg : MemLp g (k + 1 : ℕ) μ)
    (hh : MemLp h (k + 1 : ℕ) μ) :
    ∫ x, ‖g x‖ ^ k * ‖h x‖ ∂μ ≤ lpNorm g (k + 1 : ℕ) μ ^ k * lpNorm h (k + 1 : ℕ) μ := by
  have hroot (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : (t ^ (k + 1)) ^ (j / (k + 1 : ℕ) : ℝ) = t ^ j := by
    rw [← Real.rpow_natCast_mul ht, mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
  have H := TauCeti.integral_rpow_mul_rpow_le (.of_forall fun x ↦ by positivity)
    (.of_forall fun x ↦ by positivity) (hg.integrable_norm_pow k.succ_ne_zero)
    (hh.integrable_norm_pow k.succ_ne_zero) (p := k / (k + 1 : ℕ)) (q := (1 : ℕ) / (k + 1 : ℕ))
    (by positivity) (by positivity) (by push_cast; field_simp)
  rw [← lpNorm_natCast_pow_eq_integral_norm_pow hg.aestronglyMeasurable k.succ_ne_zero,
    ← lpNorm_natCast_pow_eq_integral_norm_pow hh.aestronglyMeasurable k.succ_ne_zero] at H
  simpa only [hroot _ (norm_nonneg _), hroot _ lpNorm_nonneg, pow_one] using H

/-- If `f` and `g` are in `Lᵏ`, then `(‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖` is integrable. -/
theorem MemLp.integrable_norm_add_norm_pow_mul_norm_sub (hf : MemLp f k μ) (hg : MemLp g k μ)
    (hk : k ≠ 0) : Integrable (fun x ↦ (‖f x‖ + ‖g x‖) ^ (k - 1) * ‖f x - g x‖) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ((hf.norm.add hg.norm).integrable_norm_pow_mul_norm (hf.sub hg)).congr
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Real.norm_of_nonneg (by positivity)]

/-- **Hölder's inequality for the difference of `k`-homogeneous densities**: for `f` and `g` in
`Lᵏ`, `∫ (‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖ ≤ (‖f‖ + ‖g‖)ᵏ⁻¹ ‖f - g‖`, with the `Lᵏ` norms on the right. -/
theorem MemLp.integral_norm_add_norm_pow_mul_norm_sub_le (hf : MemLp f k μ) (hg : MemLp g k μ)
    (hk : k ≠ 0) :
    ∫ x, (‖f x‖ + ‖g x‖) ^ (k - 1) * ‖f x - g x‖ ∂μ ≤
      (lpNorm f k μ + lpNorm g k μ) ^ (k - 1) * lpNorm (f - g) k μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hle := lpNorm_add_le hf.norm (g := fun x ↦ ‖g x‖) (by exact_mod_cast Nat.le_add_left 1 m)
  rw [lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable] at hle
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hle ⊢
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans_le
    (((hf.norm.add hg.norm).integral_norm_pow_mul_norm_le (hf.sub hg)).trans ?_)
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [Real.norm_of_nonneg (by positivity)]
  · gcongr <;> exact lpNorm_nonneg

end NormPow

/-- **The `L²` Minkowski triangle inequality** in square-root-of-integral form. -/
theorem MemLp.sqrt_integral_norm_add_sq_le {f g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ x, ‖(f + g) x‖ ^ 2 ∂μ) ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) + √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := lpNorm_add_le hf one_le_two (g := g)
  rwa [lpNorm_two_eq_sqrt_integral_norm_sq (hf.add hg).aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral_norm_sq hf.aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral_norm_sq hg.aestronglyMeasurable] at h

/-- **Translation invariance of `lpNorm`.** For a right-invariant measure on an additive group,
translating a function does not change its `Lᵖ` norm: `‖u (· - c)‖_p = ‖u‖_p`. -/
theorem lpNorm_comp_sub_right [AddGroup α] [MeasurableAdd α] [μ.IsAddRightInvariant] (u : α → F)
    (c : α) : lpNorm (fun x ↦ u (x - c)) p μ = lpNorm u p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  conv_rhs => rw [← (measurePreserving_sub_right μ c).map_eq]
  rw [(measurableEmbedding_subRight c).eLpNorm_map_measure, Function.comp_def]

/-- **`lpNorm` on a finite space.** On a finite type with measurable singletons and a finite
measure, the `Lᵖ` norm for `0 < p < ∞` is the finite sum
`(∑ x, μ {x} ‖f x‖ ^ p) ^ (1 / p)`. -/
theorem lpNorm_eq_sum_norm_rpow_toReal [Fintype α] [MeasurableSingletonClass α]
    [IsFiniteMeasure μ] (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : α → F) :
    lpNorm f p μ = (∑ x, μ.real {x} * ‖f x‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp .of_discrete, integral_fintype .of_finite]
  simp only [smul_eq_mul]

/-- **`lpNorm` of a point mass.** For `0 < p < ∞`, the function with value `a` at `x` and `0`
elsewhere has `Lᵖ` norm `‖a‖ * μ {x} ^ (1 / p)`. If `μ {x} = ∞`, both sides are `0`. -/
theorem lpNorm_single [DecidableEq α] [MeasurableSingletonClass α] (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (x : α) (a : F) : lpNorm (Pi.single x a) p μ = ‖a‖ * μ.real {x} ^ p.toReal⁻¹ := by
  rw [← Set.indicator_singleton x fun _ => a, ← toReal_eLpNorm,
    eLpNorm_indicator_const (measurableSet_singleton x).nullMeasurableSet hp₀ hp,
    ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, measureReal_def, one_div]

/-- For a probability measure, `lpNorm f p μ` is monotone in the exponent `p` up to an exponent
`q` with `f ∈ L^q(μ)`: the real-valued form of `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`.
The hypothesis `f ∈ L^q(μ)` is needed because `lpNorm f q μ` is `0` off `L^q`. -/
theorem lpNorm_le_lpNorm_of_exponent_le [IsProbabilityMeasure μ] {f : α → F} {q : ℝ≥0∞}
    (hpq : p ≤ q) (hf : MemLp f q μ) : lpNorm f p μ ≤ lpNorm f q μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Convergence of scalar norm-power integrals to the product of the factor integrals gives
convergence of the `Lᵖ` norm of a scalar multiple of a composed function to the product of the
factor norms. Only eventual strong measurability of the products is required. -/
theorem tendsto_lpNorm_smul_comp_of_tendsto_integral {α β ι 𝕜 X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {μ : Measure α} {ν : Measure β} {l : Filter ι}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {w : α → 𝕜} {f : β → X} {φ : ι → α → β}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f ν)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ w x • f (φ i x)) μ)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖w x‖ ^ p.toReal * ‖f (φ i x)‖ ^ p.toReal ∂μ) l
      (𝓝 ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ))) :
    Tendsto (fun i ↦ lpNorm (fun x ↦ w x • f (φ i x)) p μ) l
      (𝓝 (lpNorm w p μ * lpNorm f p ν)) := by
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) |>.comp hlim
  have hvalue : ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ =
      lpNorm w p μ * lpNorm f p ν := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf,
      Real.mul_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_comm _ _
  rw [hvalue] at hroot
  apply hroot.congr'
  filter_upwards [hm] with i hi
  simp only [Function.comp_apply]
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hi]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

end MeasureTheory
