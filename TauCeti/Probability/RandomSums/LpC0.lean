/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.RandomSums.CopyOfC0
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Rademacher

/-!
# Copies of `c₀` in Bochner spaces

A real or complex Banach space `X` contains a copy of `c₀` when it admits a bounded-below
continuous linear map `C₀(ℕ, 𝕜) →L[𝕜] X`. For `1 ≤ p < ∞` the Bochner space `Lᵖ(μ; X)` contains
such a copy only if `X` does, and conversely when `μ` has a set of positive finite measure:

* `TauCeti.Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith`: if `X`
  contains no copy of `c₀`, neither does `Lᵖ(μ; X)`, for every measure `μ`;
* `TauCeti.Probability.forall_not_antilipschitzWith_Lp_iff_forall_not_antilipschitzWith`: the
  equivalence, for a measure with a set of positive finite measure.

For the first, let `fⱼ` be the images of the coordinate vectors under a bounded-below map `T` into
`Lᵖ`. Every signed sum of the `fⱼ` has norm at most `‖T‖`, so by Fubini's identity
`TauCeti.lintegral_ofReal_rademacherMoment_rpow` the `p`-th powers of the pointwise Rademacher
moments of `f₀(t), …, fₙ₋₁(t)` have integral at most `‖T‖ ^ p`. They increase with `n` by the
contraction principle, so their supremum is integrable and almost everywhere finite. At such `t`
Kwapień's sign test in its moment form
`TauCeti.Probability.tendsto_zero_of_bddAbove_rademacherMoment` gives `fⱼ(t) → 0`, and the supremum
dominates `‖fⱼ(t)‖ ^ p`. By dominated convergence `fⱼ → 0` in `Lᵖ`, whereas a bounded-below map
keeps the images of the coordinate vectors away from zero.

The exponent must be finite: the indicators of disjoint intervals span a copy of `c₀` in the
scalar space `L∞[0, 1]`.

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
      ← ENNReal.rpow_rpow_inv hq.ne' (ENNReal.ofReal _)]
    exact ENNReal.rpow_le_rpow (le_iSup (fun n ↦ ENNReal.ofReal
      (rademacherMoment q fun i : range n ↦ y i) ^ q) n) (inv_nonneg.2 hq.le)
  have h : Tendsto (fun j ↦ ‖y j‖ₑ) atTop (𝓝 ‖(0 : X)‖ₑ) :=
    (continuous_eNorm.tendsto 0).comp (tendsto_zero_of_bddAbove_rademacherMoment hX hq hbdd)
  have h' : Tendsto (fun j ↦ ‖y j‖ₑ ^ q) atTop (𝓝 (‖(0 : X)‖ₑ ^ q)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp h
  rwa [eNorm_zero, ENNReal.zero_rpow_of_pos hq] at h'

/-- Signed sums of distinct coordinate vectors of `C₀(ℕ, 𝕜)` have norm at most one. -/
private theorem norm_sum_units_smul_single_le_one (s : Finset ℕ) (ε : s → ℤˣ) :
    ‖∑ i : s, ε i • (single (i : ℕ) (1 : 𝕜) : C₀(ℕ, 𝕜))‖ ≤ 1 := by
  let δ : ℕ → 𝕜 := fun j ↦ if h : j ∈ s then ((ε ⟨j, h⟩ : ℤ) : 𝕜) else 0
  have hsum : ∑ i : s, ε i • (single (i : ℕ) (1 : 𝕜) : C₀(ℕ, 𝕜)) = ∑ j ∈ s, single j (δ j) := by
    rw [← Finset.sum_coe_sort s fun j ↦ single j (δ j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Units.smul_def, ← single_smul, zsmul_one]
    simp [δ]
  rw [hsum, ← coe_nnNorm, nnnorm_sum_single, NNReal.coe_le_one]
  refine Finset.sup_le fun j hj ↦ ?_
  rcases Int.units_eq_one_or (ε ⟨j, hj⟩) with h | h <;> simp [δ, hj, h]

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
  refine rademacherMoment_le_of_rpow_le hq (norm_nonneg T) (expect_le univ_nonempty fun ε _ ↦ ?_)
  gcongr
  calc ‖∑ i, ε i • T (single (i : ℕ) 1)‖ = ‖T (∑ i, ε i • single (i : ℕ) (1 : 𝕜))‖ := by
        simp [map_sum, Units.smul_def, map_zsmul]
    _ ≤ ‖T‖ * ‖∑ i, ε i • (single (i : ℕ) (1 : 𝕜) : C₀(ℕ, 𝕜))‖ := T.le_opNorm _
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg T) (norm_sum_units_smul_single_le_one s ε)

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
    have h := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _ |>.comp hint
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply]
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

end TauCeti.Probability
