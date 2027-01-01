/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.RandomSums.CopyOfC0
import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Linfty.CopyOfC0
import TauCeti.MeasureTheory.Function.Lp.Rademacher
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Copies of `c₀` in Bochner spaces

A real or complex Banach space `X` contains a copy of `c₀` when it admits a bounded-below
continuous linear map `C₀(ℕ, 𝕜) →L[𝕜] X`. For `1 ≤ p < ∞` the Bochner space `Lᵖ(μ; X)` contains
such a copy only if `X` does, and conversely when `μ` has a set of positive finite measure:

* `TauCeti.Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith`: if `X`
  contains no copy of `c₀`, neither does `Lᵖ(μ; X)`, for every measure `μ`;
* `TauCeti.Probability.forall_not_antilipschitzWith_Lp_iff_forall_not_antilipschitzWith`: the
  equivalence, for a measure with a set of positive finite measure;
* `TauCeti.Probability.forall_not_antilipschitzWith_Lp_iff_of_not_finiteDimensional`: if the scalar
  space `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, is infinite-dimensional and `X ≠ 0`, then `Lᵖ(μ; X)` contains no copy
  of `c₀` exactly when `p < ∞` and `X` contains none.

Consequently, for `1 ≤ p < ∞`, a family in any complete subspace of `Lᵖ(μ; X)` with bounded finite
subsums is summable when `X` contains no copy of `c₀`
(`MeasureTheory.Lp.summable_of_bounded_subsums_of_forall_not_antilipschitzWith`).

For the first, let `fⱼ` be the images of the coordinate vectors under a bounded-below map `T` into
`Lᵖ`. Every signed sum of the `fⱼ` has norm at most `‖T‖`, so by Fubini's identity
`TauCeti.lintegral_ofReal_rademacherMoment_rpow` the `p`-th powers of the pointwise Rademacher
moments of `f₀(t), …, fₙ₋₁(t)` have integral at most `‖T‖ ^ p`. They increase with `n` by the
contraction principle, so their supremum is integrable and almost everywhere finite. At such `t`
Kwapień's sign test in its moment form
`TauCeti.Probability.tendsto_zero_of_bddAbove_rademacherMoment` gives `fⱼ(t) → 0`, and the supremum
dominates `‖fⱼ(t)‖ ^ p`. By dominated convergence `fⱼ → 0` in `Lᵖ`, whereas a bounded-below map
keeps the images of the coordinate vectors away from zero.

The exponent must be finite: if `(Aₙ)` is an infinite sequence of pairwise disjoint measurable sets
of positive measure, as exists for the Lebesgue measure on `[0, 1]`, then the closed linear span of
their indicators is a copy of `c₀` in the scalar space `L∞(μ)`. For a general measure,
`TauCeti.forall_not_antilipschitzWith_Lp_top_iff` characterizes the absence of `c₀` in `L∞(μ; X)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to Section 6.4, pp. 51–52.
* S. Kwapień, *On Banach spaces containing c₀*, Studia Math. 52 (1974), 187–188.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory ZeroAtInftyContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace TauCeti.Probability

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a Banach space without a copy of `c₀`, a sequence tends to zero, in the form
`‖yⱼ‖ ^ q → 0`, once the `q`-th powers of the Rademacher `q`-th moments of its initial segments
have a finite supremum. -/
private theorem tendsto_eNorm_rpow_zero_of_iSup_ne_top [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T) {q : ℝ} (hq : 0 < q)
    {y : ℕ → X}
    (hy : ⨆ n, ENNReal.ofReal (rademacherMoment q fun i : range n ↦ y i) ^ q ≠ ∞) :
    Tendsto (fun j ↦ ‖y j‖ₑ ^ q) atTop (𝓝 0) := by
  have hbdd : BddAbove (Set.range fun n ↦ rademacherMoment q fun i : range n ↦ y i) := by
    refine ⟨((⨆ n, ENNReal.ofReal (rademacherMoment q fun i : range n ↦ y i) ^ q) ^ q⁻¹).toReal,
      ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) hy),
      ENNReal.le_rpow_inv_iff hq]
    exact le_iSup (fun n ↦ ENNReal.ofReal (rademacherMoment q fun i : range n ↦ y i) ^ q) n
  simpa only [eNorm_zero, ENNReal.zero_rpow_of_pos hq] using
    (tendsto_zero_of_bddAbove_rademacherMoment hX hq hbdd).eNorm.ennrpow_const q

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a continuous linear map `T : C₀(ℕ, 𝕜) →L[𝕜] Lᵖ(μ; X)` with `p < ∞`, the `p`-th powers of
the pointwise Rademacher `p`-th moments of the images of finitely many coordinate vectors have
integral at most `‖T‖ ^ p`. -/
private theorem lintegral_rademacherMoment_rpow_le (hp : p ≠ ∞) (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X p μ)
    (s : Finset ℕ) :
    ∫⁻ t, ENNReal.ofReal (rademacherMoment p.toReal fun i : s ↦ T (single (i : ℕ) 1) t) ^
      p.toReal ∂μ ≤ ENNReal.ofReal ‖T‖ ^ p.toReal := by
  have hq : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lintegral_ofReal_rademacherMoment_rpow hp fun i : s ↦ T (single (i : ℕ) 1)]
  gcongr
  refine (rademacherMoment_map_le hq T T.le_opNorm (fun i : s ↦ single (i : ℕ) 1)).trans ?_
  have hcoord : rademacherMoment p.toReal (fun i : s ↦ (single (i : ℕ) 1 : C₀(ℕ, 𝕜))) ≤ 1 := by
    refine rademacherMoment_le_of_rpow_le hq zero_le_one (expect_le univ_nonempty fun ε _ ↦ ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_sum_units_smul_single_le_one s ε) hq.le
  simpa using mul_le_mul_of_nonneg_left hcoord (norm_nonneg T)

/-- **Copies of `c₀` in Bochner spaces.** For `1 ≤ p < ∞` and any measure `μ`, if a real or
complex Banach space `X` contains no copy of `c₀`, that is admits no bounded-below continuous
linear map from `C₀(ℕ, 𝕜)`, then neither does the Bochner space `Lᵖ(μ; X)`. -/
theorem forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith [CompleteSpace X]
    (hp : p ≠ ∞) (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X p μ) (K : ℝ≥0) : ¬AntilipschitzWith K T := by
  intro hK
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let f : ℕ → Lp X p μ := fun j ↦ T (single j 1)
  -- `F n t` is the `p`-th power of the Rademacher moment of `f₀(t), …, fₙ₋₁(t)`.
  let F : ℕ → α → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (rademacherMoment p.toReal fun i : range n ↦ f i t) ^ p.toReal
  have hFmeas (n : ℕ) : AEMeasurable (F n) μ :=
    aemeasurable_ofReal_rademacherMoment_rpow fun i : range n ↦ f i
  have hFmono (t : α) : Monotone fun n ↦ F n t := fun n n' hnn' ↦
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (rademacherMoment_subtype_monotone hq (fun i ↦ f i t) (range_mono hnn'))) hq0.le
  -- Their supremum `B` is integrable, hence finite almost everywhere.
  let B : α → ℝ≥0∞ := fun t ↦ ⨆ n, F n t
  have hBint : ∫⁻ t, B t ∂μ ≠ ∞ := by
    rw [lintegral_iSup' hFmeas (ae_of_all _ hFmono)]
    exact ne_top_of_le_ne_top (by finiteness)
      (iSup_le fun n ↦ lintegral_rademacherMoment_rpow_le hp T _)
  -- `B` dominates every `‖fⱼ(t)‖ ^ p`.
  have hdom (j : ℕ) (t : α) : ‖f j t‖ₑ ^ p.toReal ≤ B t := le_iSup_of_le (j + 1) <| by
    rw [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (norm_le_rademacherMoment hq
      (fun i : range (j + 1) ↦ f i t) ⟨j, mem_range.2 j.lt_succ_self⟩)) hq0.le
  -- Where `B` is finite, the sign test gives `fⱼ(t) → 0`.
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun j ↦ ‖f j t‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top' (AEMeasurable.iSup hFmeas) hBint] with t ht
    exact tendsto_eNorm_rpow_zero_of_iSup_ne_top hX hq0 ht.ne
  -- By dominated convergence `fⱼ → 0` in `Lᵖ`, contradicting the lower bound of `T`.
  have hint := tendsto_lintegral_of_dominated_convergence' B
    (fun j ↦ (Lp.aestronglyMeasurable (f j)).eNorm.pow_const _) (fun j ↦ ae_of_all _ (hdom j))
    hBint hlim
  have hf : Tendsto f atTop (𝓝 0) := by
    refine tendsto_zero_iff_eNorm_tendsto_zero.2 ?_
    have h := hint.ennrpow_const (1 / p.toReal)
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h
    refine h.congr fun j ↦ ?_
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp (Lp.aestronglyMeasurable _)]
  refine not_tendsto_single_cofinite (I := ℕ) (one_ne_zero (α := 𝕜)) ?_
  rw [(hK.isInducing T.continuous).tendsto_nhds_iff, Function.comp_def, map_zero,
    Nat.cofinite_eq_atTop]
  exact hf

/-- **Copies of `c₀` in Bochner spaces.** Let `1 ≤ p < ∞` and let `μ` be a measure with a
measurable set of positive finite measure. The Bochner space `Lᵖ(μ; X)` of a real or complex Banach
space `X` contains a copy of `c₀`, that is admits a bounded-below continuous linear map from
`C₀(ℕ, 𝕜)`, exactly when `X` does. -/
theorem forall_not_antilipschitzWith_Lp_iff_forall_not_antilipschitzWith [CompleteSpace X]
    (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s) (hμs₀ : μ s ≠ 0) (hμs : μ s ≠ ∞) :
    (∀ (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X p μ) (K : ℝ≥0), ¬AntilipschitzWith K T) ↔
      ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  refine ⟨fun h S K hS ↦ ?_, forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith hp⟩
  -- Constants on `s` embed `X` into `Lᵖ`, scaling norms by `μ(s) ^ (1 / p) > 0`.
  have hc : 0 < μ.real s ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hμs₀ hμs) _
  let J : X →L[𝕜] Lp X p μ := indicatorConstLpL 𝕜 p hs hμs
  have hJ : AntilipschitzWith (Real.toNNReal (μ.real s ^ (1 / p.toReal))⁻¹) J :=
    J.antilipschitz_of_bound fun x ↦ by
      rw [indicatorConstLpL_apply, norm_indicatorConstLp
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp, Real.coe_toNNReal _ (by positivity),
        mul_comm, mul_inv_cancel_right₀ hc.ne']
  exact h (J.comp S) _ (hJ.comp hS)

/-- **Copies of `c₀` in infinite-dimensional Bochner spaces.** Let `1 ≤ p ≤ ∞`, suppose that the
scalar space `Lᵖ(μ)` is infinite-dimensional, and let `X` be a nonzero real or complex Banach space.
The Bochner space `Lᵖ(μ; X)` contains no copy of `c₀`, that is admits no bounded-below continuous
linear map from `C₀(ℕ, 𝕜)`, exactly when `p < ∞` and `X` contains no copy of `c₀`. -/
theorem forall_not_antilipschitzWith_Lp_iff_of_not_finiteDimensional [CompleteSpace X]
    [Nontrivial X] (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 p μ)) :
    (∀ (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X p μ) (K : ℝ≥0), ¬AntilipschitzWith K T) ↔
      p ≠ ∞ ∧ ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain ⟨J⟩ := exists_linearIsometry_zeroAtInfty_Lp_top_of_not_finiteDimensional ℕ X h
    exact iff_of_false (fun hX ↦ hX J.toContinuousLinearMap 1 J.antilipschitzWith)
      fun hX ↦ hX.1 rfl
  · obtain ⟨s, hs, hμs₀, hμs, -⟩ :=
      (not_finiteDimensional_Lp_iff_exists_pairwise_disjoint hp).1 h
    rw [forall_not_antilipschitzWith_Lp_iff_forall_not_antilipschitzWith hp (hs 0) (hμs₀ 0) (hμs 0),
      and_iff_right hp]

end TauCeti.Probability

namespace MeasureTheory.Lp

/-- For finite `p ≥ 1` and a Banach space `E` containing no copy of `c₀`, every family in
a complete subspace of `Lᵖ(μ; E)` with uniformly bounded finite subsums is summable. -/
theorem summable_of_bounded_subsums_of_forall_not_antilipschitzWith
    {Ω κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {V : Submodule 𝕜 (Lp E p μ)} [CompleteSpace V]
    (hp : p ≠ ∞) (hE : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    {f : κ → V} (hf : ∃ C, ∀ s : Finset κ, ‖∑ i ∈ s, f i‖ ≤ C) : Summable f := by
  refine TauCeti.summable_of_forall_not_antilipschitzWith (𝕜 := 𝕜) (fun T K hT ↦ ?_) hf
  exact TauCeti.Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith hp hE
    (V.subtypeL.comp T) (K * 1) (V.subtypeₗᵢ.isometry.antilipschitzWith.comp hT)

end MeasureTheory.Lp
