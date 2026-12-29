/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# `Lᵖ` norm bounds from pointwise bounds with a constant on a set of finite measure

If `‖f‖ ≤ ε (‖g‖ + c 1_s)` almost everywhere for `f, g ∈ Lᵖ` and a set `s` of finite measure, then
`‖f‖_p ≤ ε (‖g‖_p + c μ(s) ^ (1 / p))` (`TauCeti.norm_le_mul_add_of_ae_norm_le_indicator`). Mathlib
has the case `c = 0`, `MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul`.

Consequently an injective operator `T : S × P → Lᵖ` with closed range, on a subspace `S` of `Lᵖ`
stabilized by a Banach space `P`, has no small approximate kernel: if
`‖T (x, m)‖ ≤ ε (‖x‖ + ‖m‖ 1_s)` almost everywhere, for a small `ε` that depends only on `T` and
`s`, then `x = 0` and `m = 0`
(`TauCeti.exists_pos_forall_eq_zero_of_ae_norm_le_indicator`). Isolation theorems for solutions of
elliptic equations in families apply this to the linearized equation on jets.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A pointwise bound by a multiple of the norm of an `Lᵖ` function plus a constant on a set of
finite measure is a bound of the `Lᵖ` norm: if `‖f‖ ≤ ε (‖g‖ + c 1_s)` almost everywhere, then
`‖f‖_p ≤ ε (‖g‖_p + c μ(s) ^ (1 / p))`. For `p = ∞` the last factor is `1`. -/
theorem norm_le_mul_add_of_ae_norm_le_indicator {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {f : Lp F p μ} {g : Lp E p μ} {ε c : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ε * (‖g x‖ + s.indicator (fun _ ↦ c) x)) :
    ‖f‖ ≤ ε * (‖g‖ + c * μ.real s ^ (1 / p.toReal)) := by
  set N : Lp ℝ p μ := (Lp.memLp g).norm.toLp _
  have hN : ‖N‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), Lp.norm_def]
  have hG := norm_indicatorConstLp_le (p := p) (hs := hs) (hμs := hμs) (c := c)
  rw [Real.norm_of_nonneg hc] at hG
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := N + indicatorConstLp p hs hμs c) ?_).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hN.le hG)) hε)
  filter_upwards [h, (Lp.memLp g).norm.coeFn_toLp, Lp.coeFn_add N (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply, h₂, h₄]
  exact h₁.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)

/-- **A stabilized operator that is bounded below has no small approximate kernel.** Let `S` be a
complete subspace of `Lᵖ(E)` and `P` a Banach space, let `T : S × P → Lᵖ(F)` be injective with
closed range, and let `s` be a set of finite measure. There is `ε > 0` such that `x = 0` and `m = 0`
whenever `‖T (x, m)‖ ≤ ε (‖x‖ + ‖m‖ 1_s)` almost everywhere. -/
theorem exists_pos_forall_eq_zero_of_ae_norm_le_indicator {α 𝕜 E F P : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
    {S : Submodule 𝕜 (Lp E p μ)} [CompleteSpace S] {T : S × P →L[𝕜] Lp F p μ}
    (hinj : Function.Injective T) (hclosed : IsClosed (Set.range T)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∃ ε > 0, ∀ (x : S) (m : P),
      (∀ᵐ a ∂μ, ‖T (x, m) a‖ ≤ ε * (‖(x : Lp E p μ) a‖ + s.indicator (fun _ ↦ ‖m‖) a)) →
        x = 0 ∧ m = 0 := by
  obtain ⟨C, hC⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  set c : ℝ := μ.real s ^ (1 / p.toReal)
  have hc : 0 ≤ c := by positivity
  refine ⟨1 / (C * (1 + c) + 1), by positivity, fun x m h ↦ Prod.mk_eq_zero.1 ?_⟩
  -- `‖(x, m)‖ ≤ C ‖T (x, m)‖ ≤ θ ‖(x, m)‖` for `θ = C (1 + c) / (C (1 + c) + 1) < 1`.
  have hT := norm_le_mul_add_of_ae_norm_le_indicator hs hμs (by positivity) (norm_nonneg m) h
  have hsum : ‖(x : Lp E p μ)‖ + ‖m‖ * c ≤ (1 + c) * ‖(x, m)‖ := by
    have h₁ : ‖(x : Lp E p μ)‖ ≤ ‖(x, m)‖ := norm_fst_le (x, m)
    nlinarith [norm_snd_le (x, m)]
  have hθ : C * (1 / (C * (1 + c) + 1) * ((1 + c) * ‖(x, m)‖)) =
      C * (1 + c) / (C * (1 + c) + 1) * ‖(x, m)‖ := by ring
  have hθ₁ : C * (1 + c) / (C * (1 + c) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_add_one _
  have hle : ‖(x, m)‖ ≤ C * (1 / (C * (1 + c) + 1) * ((1 + c) * ‖(x, m)‖)) :=
    (hC.le_mul_norm (map_zero _) (x, m)).trans (by gcongr; exact hT.trans (by gcongr))
  exact norm_le_zero_iff.1 (by nlinarith)

end TauCeti
