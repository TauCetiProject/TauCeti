/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality.L2
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Square functions of families of operators

This file proves general facts about the square function `S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` of a countable
family of bounded operators: the reverse square function inequality by duality, the extension of
both square function inequalities from a dense subset, and the failure of the reverse inequality at
`p = ∞` for lacunary data.

## Reverse inequalities by duality

Let `F` be an inner product space over `𝕜 = ℝ` or `ℂ`, let `Bᵢ` be bounded operators on
`L²(μ, F)` over any measure space, and let `S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` be their square function.
Suppose that every `Bᵢ f` only sees the operators `Bₖ` with `k` in a finite window
`W i`, in the sense that `⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`, that the windows have bounded
overlap, and that partial sums `∑_{i ∈ t N} Bᵢ f` tend to `f`. Then a square function inequality
`‖S g‖_q ≤ C ‖g‖_q` at an exponent `q` gives the reverse inequality `‖f‖_p ≤ L C ‖S f‖_p` at
the conjugate exponent `p`, where `L` bounds the window sizes and overlaps
(`TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`).

The proof pairs `f` with functions `g ∈ L²` in the unit ball of `L^q`, which norm `f` in `Lᵖ`
(`MeasureTheory.Lp.exists_eLpNorm_le_one_and_lt_re_inner`): the window identity and
Cauchy–Schwarz for the banded double sum bound `|⟪∑_{i ∈ t N} Bᵢ f, g⟫|` by `L ∫ S f · S g`
(`TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`), and Hölder's inequality and the
square function inequality for `g` bound this by `L C ‖S f‖_p ‖g‖_q`.

This is the duality step of the Littlewood–Paley theorem, used both for Fourier multipliers on
`ℝᵈ` and for the periodic blocks on the torus.

## Extension from a dense subset

Let now `Bᵢ` be bounded operators from a normed space `X`, such as `Lᵖ`, to `Lᵖ(μ, G)`. If
`‖S f‖_p ≤ C ‖f‖` holds on a dense subset of `X`, then it holds on `X`, because each truncation of
`S` is the norm of an operator with values in `Lᵖ(μ, ℓ²)`. If moreover `‖f‖ ≤ K ‖S f‖_p` holds on a
dense subset, then it holds on `X`, because `S` is subadditive.

## Failure at `p = ∞`

At `p = ∞` the reverse inequality can fail. If pieces `gᵢ` have partial sums growing linearly in
`L^∞`, while each `Bⱼ gᵢ` vanishes off a window `s i` of bounded size, the windows are disjoint and
`‖Bⱼ gᵢ‖_∞` is bounded, then the square function of `∑_{i < N} gᵢ` only grows like `√N`, and no
constant `C` gives `‖f‖_∞ ≤ C ‖S f‖_∞`. For Littlewood–Paley blocks such pieces are a lacunary
sum of functions peaking at one point.

## Main results

* `TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup`: the `Lᵖ` seminorm of a square function is the
  supremum of those of its truncations to finitely many terms.
  `TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup_finset` is the version for any countable index type,
  with the supremum over all finite sets of indices.
* `TauCeti.eLpNorm_tsum_enorm_sq_rpow_congr`: the square function only depends on the almost
  everywhere class of each function.
* `TauCeti.eLpNorm_tsum_enorm_sq_rpow_add_le`: the square function is subadditive in `Lᵖ`.
* `TauCeti.eLpNorm_sum_enorm_sq_rpow_eq_eLpNorm_lpPi`: a truncated square function of operators is
  the pointwise norm of an operator with values in `Lᵖ(μ, ℓ²)`.
* `TauCeti.eLpNorm_tsum_enorm_sq_rpow_le_of_dense` and
  `TauCeti.enorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_dense`: the square function inequality and its
  reverse extend from a dense subset.
* `TauCeti.eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le`: the duality step, from any bound
  `|⟪f, g⟫| ≤ K ∫ S f · S' g` with `‖S' g‖_q ≤ C ‖g‖_q`.
* `TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`: the pairing bound.
* `TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`: the reverse square function inequality.
* `TauCeti.enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul`: the pairing bound for two finite
  families of `L²` functions, by Cauchy–Schwarz at every point.
* `TauCeti.enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul` and
  `TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto`: the same for two families `Bᵢ`,
  `B'ᵢ` with `⟪f, g⟫ = ∑ᵢ ⟪Bᵢ f, B'ᵢ g⟫`, which allows weighted blocks.
* `TauCeti.eLpNorm_top_tsum_enorm_sq_rpow_sum_le`: the `L^∞` bound for the square function of a
  sum of lacunary pieces.
* `TauCeti.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow`: lacunary pieces defeat
  the reverse inequality at `p = ∞`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 6.1 (the reverse Littlewood–Paley inequality by duality).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {α ι 𝕜 F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Truncation of the square function.** The square function `(∑ⱼ ‖gⱼ‖²)^{1/2}` of a sequence
of almost everywhere strongly measurable functions is the increasing limit of its truncations
`(∑_{j < J} ‖gⱼ‖²)^{1/2}`, so its `Lᵖ` seminorm is the supremum of theirs. -/
theorem eLpNorm_tsum_enorm_sq_rpow_eq_iSup {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {g : ℕ → α → ε} (hg : ∀ j, AEStronglyMeasurable (g j) μ) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ =
      ⨆ J, eLpNorm (fun x ↦ (∑ j ∈ Finset.range J, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  simp_rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  exact eLpNorm_iSup_eq_iSup_eLpNorm
    (fun J ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hg j).eNorm.pow_const 2).pow_const _)
    (.of_forall fun x a b hab ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)) (by norm_num))

/-- **Truncation of the square function to finite sets of indices.** The `Lᵖ` seminorm of the square
function `(∑ᵢ ‖gᵢ‖²)^{1/2}` of a countable family of almost everywhere strongly measurable functions
is the supremum of the seminorms of its truncations `(∑_{i ∈ s} ‖gᵢ‖²)^{1/2}` to finite sets `s`. -/
theorem eLpNorm_tsum_enorm_sq_rpow_eq_iSup_finset [Countable ι] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {g : ι → α → ε} (hg : ∀ i, AEStronglyMeasurable (g i) μ) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ =
      ⨆ s : Finset ι, eLpNorm (fun x ↦ (∑ i ∈ s, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hmeas (s : Finset ι) : AEMeasurable (fun x ↦ (∑ i ∈ s, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hg i).eNorm.pow_const 2).pow_const _
  refine le_antisymm ?_ (iSup_le fun s ↦ eLpNorm_mono_eNorm (hmeas s).aestronglyMeasurable
    fun x ↦ ?_)
  · -- The square function is the increasing limit along a sequence of finite sets.
    obtain ⟨t, ht, ht'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
    simp_rw [_root_.tsum_eq_iSup_sum' t fun s ↦ (ht'.eventually_ge_atTop s).exists,
      ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ hmeas (t n)) (.of_forall fun x a b hab ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (ht hab)) (by norm_num))]
    exact iSup_le fun n ↦ le_iSup_of_le (t n) le_rfl
  · simp only [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (_root_.sum_le_tsum s) (by norm_num)

/-- The square functions of two countable families of functions that agree almost everywhere have
the same `Lᵖ` seminorm. -/
theorem eLpNorm_tsum_enorm_sq_rpow_congr [Countable ι] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {g h : ι → α → ε} (hgh : ∀ i, g i =ᵐ[μ] h i) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ =
      eLpNorm (fun x ↦ (∑' i, ‖h i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ :=
  eLpNorm_congr_ae <| (ae_all_iff.2 hgh).mono fun x hx ↦ by simp only [hx]

/-- **The square function is subadditive**: `‖S (g + h)‖_p ≤ ‖S g‖_p + ‖S h‖_p` for the square
function `S g = (∑ᵢ ‖gᵢ‖²)^{1/2}` of countable families of almost everywhere strongly measurable
functions and `1 ≤ p`, by Minkowski's inequality in `ℓ²` and in `Lᵖ`. -/
theorem eLpNorm_tsum_enorm_sq_rpow_add_le [Countable ι] {G : Type*} [NormedAddCommGroup G]
    {g h : ι → α → G} (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hh : ∀ i, AEStronglyMeasurable (h i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ (∑' i, ‖g i x + h i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤
      eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ +
        eLpNorm (fun x ↦ (∑' i, ‖h i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  refine (eLpNorm_mono_eNorm (g := (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) +
      fun x ↦ (∑' i, ‖h i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
    ((AEMeasurable.tsum fun i ↦ ((hg i).add (hh i)).eNorm.pow_const 2).pow_const
      _).aestronglyMeasurable fun x ↦ ?_).trans (eLpNorm_add_le hp)
  have hx := ENNReal.Lp_add_le_tsum (fun i ↦ ‖g i x‖ₑ) (fun i ↦ ‖h i x‖ₑ) one_le_two
  simp only [ENNReal.rpow_two, one_div] at hx
  simp only [eNorm_eq_self, Pi.add_apply]
  refine le_trans ?_ hx
  gcongr with i
  exact eNorm_add_le _ _

/-! ### Extension from a dense subset -/

section Dense

variable {𝕂 X G : Type*} [NontriviallyNormedField 𝕂] [SeminormedAddCommGroup X] [NormedSpace 𝕂 X]
  [NormedAddCommGroup G] [NormedSpace 𝕂 G] [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {B : ι → X →L[𝕂] Lp G p μ} {D : Set X}

omit [Countable ι] in
/-- **A truncated square function is the norm of an `ℓ²`-valued function.** For operators `Bᵢ`
from `X` to `Lᵖ(μ, G)`, a finite set `s` of indices and every exponent `q`, the truncated square
function `(∑_{i ∈ s} ‖Bᵢ u‖²)^{1/2}` has the same `L^q` seminorm as `(Bᵢ u)_{i ∈ s}`, as a function
with values in `ℓ²` (`MeasureTheory.Lp.lpPi`). -/
theorem eLpNorm_sum_enorm_sq_rpow_eq_eLpNorm_lpPi [DecidableEq ι] (B : ι → X →L[𝕂] Lp G p μ)
    (s : Finset ι) (u : X) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ (∑ i ∈ s, ‖B i u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q μ =
      eLpNorm (Lp.lpPi 2 s B u) q μ := by
  rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_lpPi 2 s B u] with x hx
  rw [hx, lp.enorm_sum_single]

/-- **A square function inequality extends from a dense subset.** Let `Bᵢ` be countably many bounded
operators from `X` to `Lᵖ(μ, G)`. If `‖(∑ᵢ ‖Bᵢ f‖²)^{1/2}‖_p ≤ C ‖f‖` for every `f` in a dense
subset of `X`, then the inequality holds for every `f ∈ X`. -/
theorem eLpNorm_tsum_enorm_sq_rpow_le_of_dense (hD : Dense D) {C : ℝ≥0}
    (hC : ∀ f ∈ D, eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤ C * ‖f‖ₑ) (f : X) :
    eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤ C * ‖f‖ₑ := by
  classical
  -- The truncated square function is the norm of `(Bᵢ u)_{i ∈ s}` in `Lᵖ(μ, ℓ²)`.
  have hT (s : Finset ι) (u : X) :
      eLpNorm (fun x ↦ (∑ i ∈ s, ‖B i u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ = ‖Lp.lpPi 2 s B u‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_sum_enorm_sq_rpow_eq_eLpNorm_lpPi]
  have hS (u : X) := eLpNorm_tsum_enorm_sq_rpow_eq_iSup_finset (p := p) (μ := μ)
    (g := fun i ↦ B i u) fun i ↦ Lp.aestronglyMeasurable _
  rw [hS]
  refine iSup_le fun s ↦ ?_
  rw [hT]
  -- The truncated inequality is a closed condition on `f`.
  refine hD.induction (fun u hu ↦ ?_) (isClosed_le
    (continuous_eNorm.comp (Lp.lpPi 2 s B).continuous)
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp continuous_eNorm)) f
  rw [← hT]
  exact (le_iSup _ s).trans ((hS u).symm.trans_le (hC u hu))

/-- **A reverse square function inequality extends from a dense subset.** Let `Bᵢ` be countably many
bounded operators from `X` to `Lᵖ(μ, G)` whose square function satisfies
`‖(∑ᵢ ‖Bᵢ f‖²)^{1/2}‖_p ≤ C ‖f‖` for every `f ∈ X`. If `‖f‖ ≤ K ‖(∑ᵢ ‖Bᵢ f‖²)^{1/2}‖_p` for every
`f` in a dense subset of `X`, then this holds for every `f ∈ X`, with the same constant `K`. -/
theorem enorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_dense (hD : Dense D) {C K : ℝ≥0}
    (hC : ∀ f, eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤ C * ‖f‖ₑ)
    (hK : ∀ f ∈ D, ‖f‖ₑ ≤ K * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ) (f : X) :
    ‖f‖ₑ ≤ K * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  -- For `g` in the dense subset the inequality holds up to a multiple of `‖f - g‖`. This is a
  -- closed condition on `g`, so it holds at `g = f`.
  have h (g : X) : ‖f‖ₑ ≤ K * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ +
      (1 + K * C : ℝ≥0) * ‖f - g‖ₑ := by
    refine hD.induction (fun g hg ↦ ?_) (isClosed_le continuous_const
      (continuous_const.add ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_eNorm.comp (continuous_const.sub continuous_id))))) g
    calc ‖f‖ₑ = ‖(f - g) + g‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖f - g‖ₑ + ‖g‖ₑ := eNorm_add_le _ _
      _ ≤ ‖f - g‖ₑ + K * (eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ +
            C * ‖f - g‖ₑ) := by
          gcongr
          refine (hK g hg).trans ?_
          gcongr
          -- The square function is subadditive, since `Bᵢ g = Bᵢ f + Bᵢ (g - f)`.
          refine ((eLpNorm_tsum_enorm_sq_rpow_congr fun i ↦ ?_).trans_le
            (eLpNorm_tsum_enorm_sq_rpow_add_le (g := fun i ↦ B i f) (h := fun i ↦ B i (g - f))
              (fun i ↦ Lp.aestronglyMeasurable _) (fun i ↦ Lp.aestronglyMeasurable _)
              Fact.out)).trans ?_
          · rw [show B i g = B i f + B i (g - f) by rw [← map_add, add_sub_cancel]]
            exact Lp.coeFn_add _ _
          gcongr
          rw [eNorm_sub_rev f g]
          exact hC _
      _ = _ := by push_cast; ring
  simpa using h f

end Dense

/-- **The pairing bound.** Let `Bᵢ` be bounded operators on `L²(μ, F)` and let `W i` be finite
windows, each with at most `L` elements, such that every index lies in at most `L` of them and
`⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`. Then for every finite set `t` of indices,
`|⟪∑_{i ∈ t} Bᵢ f, g⟫| ≤ L ∫ S f · S g`, where `S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}`. -/
theorem enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow [DecidableEq ι]
    (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (W : ι → Finset ι) {L : ℕ} (hWL : ∀ i, (W i).card ≤ L)
    (hWL' : ∀ (s : Finset ι) (k : ι), (s.filter (k ∈ W ·)).card ≤ L)
    (hW : ∀ i f g, ⟪B i f, g⟫_𝕜 = ∑ k ∈ W i, ⟪B i f, B k g⟫_𝕜) (t : Finset ι)
    (f g : Lp F 2 μ) :
    ‖⟪∑ i ∈ t, B i f, g⟫_𝕜‖ₑ ≤
      L * ∫⁻ x, (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑' k, ‖B k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
  have hmeas : ∀ i k, AEMeasurable (fun x ↦ ‖B i f x‖ₑ * ‖B k g x‖ₑ) μ :=
    fun i k ↦ (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
  calc ‖⟪∑ i ∈ t, B i f, g⟫_𝕜‖ₑ
      = ‖∑ i ∈ t, ∑ k ∈ W i, ∫ x, ⟪B i f x, B k g x⟫_𝕜 ∂μ‖ₑ := by
        rw [sum_inner]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [hW]
        simp only [L2.inner_def]
    _ ≤ ∑ i ∈ t, ∑ k ∈ W i, ∫⁻ x, ‖B i f x‖ₑ * ‖B k g x‖ₑ ∂μ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)))
    _ = ∫⁻ x, ∑ i ∈ t, ∑ k ∈ W i, ‖B i f x‖ₑ * ‖B k g x‖ₑ ∂μ := by
        rw [lintegral_finsetSum' _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas i k]
        exact Finset.sum_congr rfl fun i _ ↦
          (lintegral_finsetSum' _ fun k _ ↦ hmeas i k).symm
    _ ≤ ∫⁻ x, L * ((∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' k, ‖B k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∂μ :=
        lintegral_mono fun x ↦ (_root_.sum_le_tsum _).trans
          (ENNReal.tsum_sum_mul_le_of_card_le W hWL hWL' _ _)
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

/-- **The reverse square function inequality by duality, for an abstract pairing bound.** On any
measure space, let `p` and `q` be Hölder conjugate, let `f ∈ L²(μ, F)`, and let `S f` and `S' g`,
for `g ∈ L²(μ, F)`, be a.e.-measurable functions with `‖S' g‖_q ≤ C ‖g‖_q`. If
`|⟪f, g⟫| ≤ K ∫ S f · S' g` for every `g ∈ L²`, then

`‖f‖_p ≤ K C ‖S f‖_p`.

Neither side is assumed finite. The pairing bound comes from a square function decomposition of
`⟪f, g⟫`, with one family of operators
(`TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`) or two
(`TauCeti.enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul`). -/
theorem eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f : Lp F 2 μ} {Sf : α → ℝ≥0∞} (S' : Lp F 2 μ → α → ℝ≥0∞) (hSf : AEMeasurable Sf μ)
    (hS' : ∀ g, AEMeasurable (S' g) μ) {C K : ℝ≥0∞}
    (hC : ∀ g, eLpNorm (S' g) q μ ≤ C * eLpNorm g q μ)
    (hpair : ∀ g, ‖⟪f, g⟫_𝕜‖ₑ ≤ K * ∫⁻ x, Sf x * S' g x ∂μ) :
    eLpNorm f p μ ≤ K * C * eLpNorm Sf p μ := by
  -- By duality, it suffices to bound `re ⟪f, g⟫` for `g ∈ L²` in the unit ball of `L^q`.
  by_contra! hlt
  obtain ⟨c, -, hXc, hcf⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨g, hg, hcg⟩ := Lp.exists_eLpNorm_le_one_and_lt_re_inner (𝕜 := 𝕜) (q' := q) f hcf
  -- Hölder's inequality and the bound on `S'` at the exponent `q` for `g`.
  have hHolder : ∫⁻ x, Sf x * S' g x ∂μ ≤ eLpNorm Sf p μ * eLpNorm (S' g) q μ := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (μ := μ) (p := p) (q := q)
      (r := 1) (fun a b : ℝ≥0∞ ↦ a * b) 1 (f := Sf) (g := S' g)
      (fun _ _ ↦ (hSf.mul (hS' g)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp) zero_lt_one
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ Sf x * S' g x)
      (hSf.mul (hS' g)).aestronglyMeasurable] at h
    simpa only [eNorm_eq_self, one_mul] using h
  refine hXc.not_ge ?_
  calc ENNReal.ofReal c ≤ ‖⟪f, g⟫_𝕜‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hcg.le.trans (RCLike.re_le_norm _))
    _ ≤ K * ∫⁻ x, Sf x * S' g x ∂μ := hpair g
    _ ≤ K * (eLpNorm Sf p μ * (C * 1)) := by
        gcongr
        exact hHolder.trans (by gcongr; exact (hC g).trans (by gcongr))
    _ = K * C * eLpNorm Sf p μ := by ring

/-- **The reverse square function inequality by duality.** On any measure space, let `Bᵢ` be
countably many bounded operators on `L²(μ, F)` with square function
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}`, and let `W i` be finite windows, each with at most `L` elements, such
that every index lies in at most `L` of them and `⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`. Let `p`
and `q` be Hölder conjugate. If `‖S g‖_q ≤ C ‖g‖_q` for every `g ∈ L²` and the partial sums
`∑_{i ∈ t N} Bᵢ f` tend to `f`, then

`‖f‖_p ≤ L C ‖S f‖_p`.

Neither side is assumed finite. -/
theorem eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow [DecidableEq ι] [Countable ι]
    (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (W : ι → Finset ι) {L : ℕ} (hWL : ∀ i, (W i).card ≤ L)
    (hWL' : ∀ (s : Finset ι) (k : ι), (s.filter (k ∈ W ·)).card ≤ L)
    (hW : ∀ i f g, ⟪B i f, g⟫_𝕜 = ∑ k ∈ W i, ⟪B i f, B k g⟫_𝕜) {p q : ℝ≥0∞}
    [p.HolderConjugate q] {C : ℝ≥0∞}
    (hC : ∀ g : Lp F 2 μ,
      eLpNorm (fun x ↦ (∑' i, ‖B i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q μ ≤ C * eLpNorm g q μ)
    {f : Lp F 2 μ} (t : ℕ → Finset ι)
    (ht : Tendsto (fun N ↦ ∑ i ∈ t N, B i f) atTop (𝓝 f)) :
    eLpNorm f p μ ≤ L * C * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hS : ∀ f : Lp F 2 μ, AEMeasurable (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    fun f ↦ (AEMeasurable.tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  -- The pairing is the limit of the pairings of the partial sums of `f`.
  exact eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le _ (hS f) hS hC fun g ↦
    le_of_tendsto' ((continuous_eNorm.tendsto _).comp (ht.inner tendsto_const_nhds))
      fun N ↦ enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow B W hWL hWL' hW (t N) f g

/-! ### Two families of operators -/

/-- **The pairing bound for two finite families.** For `uᵢ, vᵢ ∈ L²(μ, F)` and a finite set `t`
of indices, `|∑_{i ∈ t} ⟪uᵢ, vᵢ⟫| ≤ ∫ (∑_{i ∈ t} ‖uᵢ‖²)^{1/2} (∑_{i ∈ t} ‖vᵢ‖²)^{1/2}`. -/
theorem enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul (u v : ι → Lp F 2 μ) (t : Finset ι) :
    ‖∑ i ∈ t, ⟪u i, v i⟫_𝕜‖ₑ ≤
      ∫⁻ x, (∑ i ∈ t, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ t, ‖v i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
  have hmeas : ∀ i, AEMeasurable (fun x ↦ ‖u i x‖ₑ * ‖v i x‖ₑ) μ :=
    fun i ↦ (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
  calc ‖∑ i ∈ t, ⟪u i, v i⟫_𝕜‖ₑ
      ≤ ∑ i ∈ t, ∫⁻ x, ‖u i x‖ₑ * ‖v i x‖ₑ ∂μ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [L2.inner_def]
          exact (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _))
    _ = ∫⁻ x, ∑ i ∈ t, ‖u i x‖ₑ * ‖v i x‖ₑ ∂μ :=
        (lintegral_finsetSum' _ fun i _ ↦ hmeas i).symm
    _ ≤ _ := lintegral_mono fun x ↦ by
        -- Cauchy–Schwarz on `t` at every point.
        have h := ENNReal.inner_le_Lp_mul_Lq t (fun i ↦ ‖u i x‖ₑ) (fun i ↦ ‖v i x‖ₑ)
          Real.HolderConjugate.two_two
        simpa only [ENNReal.rpow_two, one_div] using h

/-- **The pairing bound for two families of operators.** For bounded operators `Bᵢ` and `B'ᵢ` on
`L²(μ, F)` and a finite set `t` of indices, `|∑_{i ∈ t} ⟪Bᵢ f, B'ᵢ g⟫| ≤ ∫ S f · S' g`, where
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` and `S' g = (∑ᵢ ‖B'ᵢ g‖²)^{1/2}`. -/
theorem enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul (B B' : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ)
    (t : Finset ι) (f g : Lp F 2 μ) :
    ‖∑ i ∈ t, ⟪B i f, B' i g⟫_𝕜‖ₑ ≤
      ∫⁻ x, (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑' i, ‖B' i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ :=
  -- Each finite sum of squares is at most the full series.
  (enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul (fun i ↦ B i f) (fun i ↦ B' i g) t).trans
    (lintegral_mono fun x ↦ by gcongr <;> exact _root_.sum_le_tsum t)

/-- **The reverse square function inequality by duality, for two families.** On any measure space,
let `Bᵢ` and `B'ᵢ` be countably many bounded operators on `L²(μ, F)`, with square functions
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` and `S' g = (∑ᵢ ‖B'ᵢ g‖²)^{1/2}`, and let `p` and `q` be Hölder
conjugate. If `‖S' g‖_q ≤ C ‖g‖_q` for every `g ∈ L²`, and the pairings `⟪f, g⟫` are the limits of
the partial sums `∑_{i ∈ t N} ⟪Bᵢ f, B'ᵢ g⟫`, as when `∑ᵢ B'ᵢ† Bᵢ = 1`, then

`‖f‖_p ≤ C ‖S f‖_p`.

Neither side is assumed finite. For `B' = B` with `∑ᵢ Bᵢ† Bᵢ = 1` this is the reverse square
function inequality; a second family allows weights on the blocks, as in the Littlewood–Paley
characterization of the Bessel-potential spaces. -/
theorem eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto [Countable ι]
    (B B' : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) {p q : ℝ≥0∞} [p.HolderConjugate q] {C : ℝ≥0∞}
    (hC : ∀ g : Lp F 2 μ,
      eLpNorm (fun x ↦ (∑' i, ‖B' i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q μ ≤ C * eLpNorm g q μ)
    {f : Lp F 2 μ} (t : ℕ → Finset ι)
    (ht : ∀ g : Lp F 2 μ,
      Tendsto (fun N ↦ ∑ i ∈ t N, ⟪B i f, B' i g⟫_𝕜) atTop (𝓝 ⟪f, g⟫_𝕜)) :
    eLpNorm f p μ ≤ C * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hS : ∀ (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (f : Lp F 2 μ),
      AEMeasurable (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    fun B f ↦ (AEMeasurable.tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  -- The pairing is the limit of the partial sums of the paired blocks.
  simpa only [one_mul] using eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le (K := 1) _ (hS B f)
    (hS B') hC fun g ↦ by
      rw [one_mul]
      exact le_of_tendsto' ((continuous_eNorm.tendsto _).comp (ht g))
        fun N ↦ enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul B B' (t N) f g

/-! ### Failure of the reverse inequality at `p = ∞` for lacunary data -/

section Lacunary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The square function of a sum of lacunary pieces `∑_{i < N} gᵢ` is bounded by
`(N M)^{1/2} b` in `L^∞`, when each piece only has nonzero `Bⱼ gᵢ` for `j` in a window `s i` of at
most `M` indices, the windows are disjoint, and `‖Bⱼ gᵢ‖_∞ ≤ b` there: at almost every point
at most `N M` terms of the square sum are nonzero, each of size at most `b`. -/
theorem eLpNorm_top_tsum_enorm_sq_rpow_sum_le [Countable ι] (B : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ)
    (g : ℕ → Lp E 2 μ) (s : ℕ → Finset ι) {M : ℕ} {b : ℝ≥0∞} (hsM : ∀ i, (s i).card ≤ M)
    (hs : Pairwise fun i i' ↦ Disjoint (s i) (s i'))
    (hB : ∀ i, ∀ j ∈ s i, eLpNorm (B j (g i)) ∞ μ ≤ b)
    (hB₀ : ∀ i j, j ∉ s i → B j (g i) = 0) (N : ℕ) :
    eLpNorm (fun x ↦ (∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ μ ≤
      (N * M * b ^ 2) ^ (2⁻¹ : ℝ) := by
  classical
  set T := (Finset.range N).biUnion s
  -- Each block of the sum is one block of one piece, or zero off the windows.
  have hj : ∀ j, ∀ᵐ x ∂μ, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ≤ if j ∈ T then b else 0 := by
    intro j
    by_cases hjT : j ∈ T
    · obtain ⟨i₀, hi₀, hji₀⟩ := Finset.mem_biUnion.1 hjT
      have hsum : B j (∑ i ∈ Finset.range N, g i) = B j (g i₀) := by
        rw [map_sum, Finset.sum_eq_single i₀ (fun i _ hne ↦ hB₀ i j fun hji ↦
          Finset.disjoint_left.1 (hs hne) hji hji₀) (fun h ↦ absurd hi₀ h)]
      simp only [hsum, hjT, ↓reduceIte]
      exact ae_le_eLpNormEssSup.mono fun x hx ↦
        hx.trans (eLpNormEssSup_le_eLpNorm_top.trans (hB i₀ j hji₀))
    · have hsum : B j (∑ i ∈ Finset.range N, g i) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun i hi ↦
          hB₀ i j fun hji ↦ hjT (Finset.mem_biUnion.2 ⟨i, hi, hji⟩)
      simp only [hsum, hjT, ↓reduceIte, nonpos_iff_eq_zero, eNorm_eq_zero]
      exact Lp.coeFn_zero E 2 μ
  have hT : (T.card : ℝ≥0∞) ≤ N * M := by
    exact_mod_cast (Finset.card_biUnion_le_card_mul _ s M fun i _ ↦ hsM i).trans_eq
      (by rw [Finset.card_range])
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    ((AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_all_iff.2 hj] with x hx
  rw [eNorm_eq_self]
  gcongr
  calc ∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2
      ≤ ∑' j, (if j ∈ T then b else 0) ^ 2 := tsum_le_tsum fun j ↦ by gcongr; exact hx j
    _ = ∑ j ∈ T, b ^ 2 := by
        rw [tsum_eq_sum (s := T) fun j hj ↦ by simp [hj]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    _ ≤ N * M * b ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr

/-- **Lacunary data defeat the reverse square function inequality at `p = ∞`.** Let `Bⱼ` be
bounded operators on `L²(μ, E)` and let `gᵢ ∈ L²`, `i ∈ ℕ`, be pieces such that

* the partial sums grow linearly in `L^∞`: `N c ≤ ‖∑_{i < N} gᵢ‖_∞` with `c > 0`;
* `Bⱼ gᵢ = 0` unless `j` lies in a window `s i` of at most `M` indices, the windows being
  pairwise disjoint;
* `‖Bⱼ gᵢ‖_∞ ≤ b < ∞` for `j ∈ s i`.

Then no constant `C` satisfies `‖f‖_∞ ≤ C ‖S f‖_∞` for all `f ∈ L²`, where
`S f = (∑ⱼ ‖Bⱼ f‖²)^{1/2}`: the square function of `∑_{i < N} gᵢ` only grows like `√N`
(`TauCeti.eLpNorm_top_tsum_enorm_sq_rpow_sum_le`). For Littlewood–Paley blocks the pieces are
functions of comparable size whose frequencies lie in well-separated dyadic shells and which all
peak at one point, as in a lacunary Fourier series. -/
theorem not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow [Countable ι]
    (B : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ) (g : ℕ → Lp E 2 μ) (s : ℕ → Finset ι) {M : ℕ}
    {c : ℝ≥0} (hc : 0 < c) {b : ℝ≥0∞} (hb : b ≠ ∞) (hsM : ∀ i, (s i).card ≤ M)
    (hs : Pairwise fun i i' ↦ Disjoint (s i) (s i'))
    (hg : ∀ N : ℕ, N * (c : ℝ≥0∞) ≤ eLpNorm (∑ i ∈ Finset.range N, g i : Lp E 2 μ) ∞ μ)
    (hB : ∀ i, ∀ j ∈ s i, eLpNorm (B j (g i)) ∞ μ ≤ b)
    (hB₀ : ∀ i j, j ∉ s i → B j (g i) = 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp E 2 μ,
      eLpNorm f ∞ μ ≤ C * eLpNorm (fun x ↦ (∑' j, ‖B j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ μ := by
  rintro ⟨C, hC⟩
  lift b to ℝ≥0 using hb
  -- For every `N`, `N c ≤ C (N M b²)^{1/2}`, which fails for large `N`.
  have key : ∀ N : ℕ, (N : ℝ) * c ≤ C * ((N : ℝ) * M * b ^ 2) ^ (2⁻¹ : ℝ) := by
    intro N
    have h := (hg N).trans ((hC _).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_top_tsum_enorm_sq_rpow_sum_le B g s hsM hs hB hB₀ N) zero_le))
    have h2 : ((N * c : ℝ≥0) : ℝ≥0∞) ≤ ((C * (N * M * b ^ 2) ^ (2⁻¹ : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      push_cast
      exact h
    exact_mod_cast NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) ^ 2 * M * b ^ 2 / (c : ℝ) ^ 2)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hk := key N
  have hsq : ((N : ℝ) * c) ^ 2 ≤ (C : ℝ) ^ 2 * (N * M * b ^ 2) := by
    calc ((N : ℝ) * c) ^ 2 ≤ (C * ((N : ℝ) * M * b ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 := by
          gcongr
      _ = (C : ℝ) ^ 2 * (N * M * b ^ 2) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (2⁻¹ : ℝ)), ← Real.rpow_mul (by positivity)]
          norm_num
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

end Lacunary

end TauCeti
