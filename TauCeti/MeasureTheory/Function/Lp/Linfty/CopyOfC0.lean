/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
import TauCeti.MeasureTheory.Function.Lp.AeConvergence
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Copies of `c₀` in `L∞` Bochner spaces

A real or complex Banach space contains a copy of `c₀` when it admits a bounded-below continuous
linear map from `C₀(ℕ, 𝕜)`. For a nonzero Banach space `X` and a nonzero measure `μ`, the space
`L∞(μ; X)` contains no copy of `c₀` exactly when `X` contains none and the scalar space `L∞(μ)` is
finite-dimensional (`TauCeti.forall_not_antilipschitzWith_Lp_top_iff`). The measure is arbitrary.
For finite exponents the second condition is absent: whether `Lᵖ(μ; X)` contains `c₀` depends
only on `X`, as soon as `μ` has a set of positive finite measure.

If `L∞(μ)` is infinite-dimensional, then `μ` has infinitely many pairwise disjoint sets of positive
measure, and placing the coordinates of a null sequence on them embeds `c₀` isometrically. If
`L∞(μ)` is finite-dimensional, consider a series in `L∞(μ; X)` whose finite subsums are bounded. At
almost every point its values have bounded subsums in `X`, so they are unconditionally summable if
`X` contains no copy of `c₀`. By `TauCeti.tendsto_Lp_of_ae_tendsto_of_finiteDimensional` the series
then converges unconditionally in `L∞(μ; X)`, and the theorem of Bessaga and Pełczyński rules out a
copy of `c₀`.

## Main results

* `TauCeti.exists_linearIsometry_zeroAtInfty_Lp_top_of_not_finiteDimensional`: an isometric copy of
  `c₀` in `L∞(μ; X)` for infinite-dimensional scalar `L∞(μ)` and `X ≠ 0`;
* `TauCeti.forall_not_antilipschitzWith_Lp_top_of_finiteDimensional`: no copy of `c₀` in
  `L∞(μ; X)` if `L∞(μ)` is finite-dimensional and `X` contains none;
* `TauCeti.forall_not_antilipschitzWith_Lp_top_iff`: the characterization.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to Section 6.4, pp. 51–52.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace TauCeti

variable {α 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {m : MeasurableSpace α} {μ : Measure α}

variable (X) in
/-- **Isometric copies of `c₀` in `L∞`.** If the scalar space `L∞(μ)` is infinite-dimensional and
`X` is a nonzero normed space, then `c₀` embeds isometrically into `L∞(μ; X)`. -/
theorem exists_linearIsometry_zeroAtInfty_Lp_top_of_not_finiteDimensional [Nontrivial X]
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 ∞ μ)) : Nonempty (C₀(ℕ, 𝕜) →ₗᵢ[𝕜] Lp X ∞ μ) := by
  obtain ⟨J⟩ := exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional ℕ X h
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨v, hv⟩ := exists_norm_eq X zero_le_one
  -- Multiplying a scalar null sequence by the unit vector `v` preserves its norm.
  let P : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, X) := ZeroAtInftyContinuousMap.compLeft
    (ContinuousLinearMap.toSpanSingleton 𝕜 v) ⟨1, fun c ↦ by simp [norm_smul, hv]⟩
  have hP (f : C₀(ℕ, 𝕜)) (n : ℕ) : ‖P f n‖ = ‖f n‖ := by simp [P, norm_smul, hv]
  refine ⟨⟨(J.comp (ZeroAtInftyContinuousMap.toLpInfty 𝕜)).toLinearMap ∘ₗ P.toLinearMap,
    fun f ↦ ?_⟩⟩
  refine ((J.comp (ZeroAtInftyContinuousMap.toLpInfty 𝕜)).norm_map (P f)).trans (le_antisymm ?_ ?_)
  · exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun n ↦
      (hP f n).trans_le (ZeroAtInftyContinuousMap.norm_coe_le_norm f n)
  · exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (P f))).2 fun n ↦
      (hP f n).symm.trans_le (ZeroAtInftyContinuousMap.norm_coe_le_norm (P f) n)

/-- If the scalar space `L∞(μ)` is finite-dimensional and the Banach space `X` contains no copy of
`c₀`, that is admits no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, then `L∞(μ; X)`
contains no copy of `c₀` either. -/
theorem forall_not_antilipschitzWith_Lp_top_of_finiteDimensional [CompleteSpace X]
    [FiniteDimensional 𝕜 (Lp 𝕜 ∞ μ)]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T) :
    ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X ∞ μ) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  refine forall_summable_of_bounded_subsums_iff_forall_not_antilipschitzWith.1 fun x ⟨C, hC⟩ ↦ ?_
  have hsum : ∀ᵐ t ∂μ, ∀ s : Finset ℕ, (∑ i ∈ s, x i : Lp X ∞ μ) t = ∑ i ∈ s, x i t :=
    ae_all_iff.2 fun s ↦ Lp.coeFn_fun_finsetSum s x
  have hbdd : ∀ᵐ t ∂μ, ∀ s : Finset ℕ, ‖∑ i ∈ s, x i t‖ ≤ C := by
    filter_upwards [hsum,
      ae_all_iff.2 fun s : Finset ℕ ↦ Lp.ae_norm_le_norm_top (∑ i ∈ s, x i)] with t ht hle s
    exact ht s ▸ (hle s).trans (hC s)
  -- At almost every point the series converges unconditionally in `X`, to a bounded function.
  have hs : ∀ᵐ t ∂μ, HasSum (fun i ↦ x i t) (∑' i, x i t) :=
    hbdd.mono fun t ht ↦ (summable_of_forall_not_antilipschitzWith hX ⟨C, ht⟩).hasSum
  have hg : MemLp (fun t ↦ ∑' i, x i t) ∞ μ := by
    refine memLp_top_of_bound
      (aestronglyMeasurable_of_ae_hasSum (fun i ↦ Lp.aestronglyMeasurable (x i)) hs) C ?_
    filter_upwards [hbdd, hs] with t ht hst
    exact le_of_tendsto (Tendsto.norm hst) (.of_forall ht)
  refine ⟨hg.toLp _, tendsto_Lp_of_ae_tendsto_of_finiteDimensional 𝕜 ?_⟩
  filter_upwards [hsum, hs, hg.coeFn_toLp] with t ht hst hgt
  rw [hgt]
  exact Tendsto.congr (fun s ↦ (ht s).symm) hst

/-- **Copies of `c₀` in `L∞` Bochner spaces.** Let `X` be a nonzero real or complex Banach space and
`μ` a nonzero measure. Then `L∞(μ; X)` contains no copy of `c₀`, that is admits no bounded-below
continuous linear map from `C₀(ℕ, 𝕜)`, exactly when `X` contains no copy of `c₀` and the scalar
space `L∞(μ)` is finite-dimensional. -/
theorem forall_not_antilipschitzWith_Lp_top_iff [CompleteSpace X] [Nontrivial X] [NeZero μ] :
    (∀ (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X ∞ μ) (K : ℝ≥0), ¬AntilipschitzWith K T) ↔
      (∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T) ∧
        FiniteDimensional 𝕜 (Lp 𝕜 ∞ μ) := by
  refine ⟨fun h ↦ ⟨fun S K hS ↦ ?_, ?_⟩, fun ⟨hX, _⟩ ↦
    forall_not_antilipschitzWith_Lp_top_of_finiteDimensional hX⟩
  · -- The constant functions embed `X` isometrically into `L∞(μ; X)`.
    let J := linftyDisjointIndicatorₗᵢ (ι := Unit) (E := X) (μ := μ) 𝕜 (s := fun _ ↦ univ)
      (fun _ ↦ .univ) (fun _ ↦ Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
      (Subsingleton.pairwise (r := Disjoint on fun _ : Unit ↦ (univ : Set α)))
    exact h ((J.toContinuousLinearMap.comp
      (lp.singleContinuousLinearMap 𝕜 (fun _ : Unit ↦ X) ∞ ())).comp S) _
      ((J.isometry.comp (lp.isometry_single ())).antilipschitzWith.comp hS)
  · by_contra hfin
    obtain ⟨J⟩ := exists_linearIsometry_zeroAtInfty_Lp_top_of_not_finiteDimensional X hfin
    exact h J.toContinuousLinearMap 1 J.antilipschitzWith

end TauCeti
