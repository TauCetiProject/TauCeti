/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Ergodic.FixedSpace
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Mean ergodic projection for measure-preserving maps

This file defines the orthogonal projection from vector-valued `L²` onto the fixed space of the
composition operator associated to a measure-preserving endomorphism. It characterizes the
projection by membership, fixed points, its range, and the orthogonal error.

The main theorem, `birkhoffAverage_tendsto_metProjection`, says that the Birkhoff averages of the
composition operator converge in `L²` to this projection. It specializes Mathlib's von Neumann
mean ergodic theorem
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` to the `L²` composition
isometry. When `T` is ergodic on a probability space, `metProjection_eq_const_integral` identifies
the projection with the constant class of the integral, giving the Cesàro correlation
characterization of ergodicity (`ergodic_iff_tendsto_cesaro_measureReal_inter` and
`tendsto_cesaro_measureReal_inter_of_ergodic`).
-/

public section

noncomputable section

open Function MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

namespace Probability

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω}

/-- The mean-ergodic projection onto the `L²` observables fixed by composition with `T`. -/
def metProjection (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    Lp E 2 μ →L[𝕜] Lp E 2 μ :=
  (fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT).starProjection

/-- The mean-ergodic projection takes values in the fixed space. -/
theorem metProjection_mem_fixedSpace (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    metProjection (𝕜 := 𝕜) T hT g ∈ fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.starProjection_apply_mem _ _

/-- The mean-ergodic projection fixes exactly the invariant `L²` observables. -/
@[simp]
theorem metProjection_eq_self_iff (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    metProjection (𝕜 := 𝕜) T hT g = g ↔
      g ∈ fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.starProjection_eq_self_iff

/-- The range of the mean-ergodic projection is the fixed space. -/
@[simp]
theorem range_metProjection (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    (metProjection (𝕜 := 𝕜) (E := E) T hT).range =
      fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.range_starProjection _

/-- The error after mean-ergodic projection is orthogonal to the fixed space. -/
@[simp]
theorem sub_metProjection_mem_orthogonal (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    g - metProjection (𝕜 := 𝕜) T hT g ∈
      (fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT)ᗮ := by
  rw [metProjection]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- The mean-ergodic projection for the identity transformation is the identity operator. -/
@[simp]
theorem metProjection_id :
    metProjection (μ := μ) (𝕜 := 𝕜) (E := E) id (MeasurePreserving.id μ) =
      ContinuousLinearMap.id 𝕜 (Lp E 2 μ) := by
  apply ContinuousLinearMap.ext
  intro g
  rw [metProjection]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((mem_fixedSpace_iff (𝕜 := 𝕜) (E := E) (p := 2) (MeasurePreserving.id μ) g).2
      (Lp.compMeasurePreserving_id_apply g))

/-- On a probability space, the mean-ergodic projection for an ergodic transformation is the
constant class of the integral. -/
theorem metProjection_eq_const_integral [NormedSpace ℝ E] [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : Ergodic T μ) (g : Lp E 2 μ) :
    metProjection (𝕜 := 𝕜) T hT.toMeasurePreserving g = Lp.const 2 μ (∫ ω, g ω ∂μ) := by
  let hTm := hT.toMeasurePreserving
  let p := metProjection (𝕜 := 𝕜) T hTm g
  have hp_ae : (p : Ω → E) ∘ T =ᵐ[μ] p :=
    (compMeasurePreserving_eq_self_iff hTm p).mp
      ((mem_fixedSpace_iff hTm p).mp (metProjection_mem_fixedSpace T hTm g))
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable p) hp_ae
  have hp_const : p = Lp.const 2 μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)
  have hconst_mem : ∀ v : E, Lp.const 2 μ v ∈ fixedSpace (𝕜 := 𝕜) T hTm := fun v ↦ by
    rw [mem_fixedSpace_iff, compMeasurePreserving_eq_self_iff]
    exact (hTm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ v)).trans
      (Lp.coeFn_const 2 μ v).symm
  have horth : ∀ v : E, inner 𝕜 v ((∫ ω, g ω ∂μ) - c) = 0 := fun v ↦ by
    have h0 : inner 𝕜 (Lp.const 2 μ v) (g - p) = 0 :=
      (Submodule.mem_orthogonal _ _).mp
        (sub_metProjection_mem_orthogonal (𝕜 := 𝕜) T hTm g) _ (hconst_mem v)
    rw [inner_sub_right, hp_const, L2.inner_const_left, L2.inner_const_left,
      integral_congr_ae (Lp.coeFn_const 2 μ c), ← inner_sub_right] at h0
    simpa [Function.const_apply] using h0
  have hc_eq : (∫ ω, g ω ∂μ) - c = 0 :=
    inner_self_eq_zero.mp (horth ((∫ ω, g ω ∂μ) - c))
  rw [sub_eq_zero] at hc_eq
  exact hp_const.trans (congrArg (Lp.const 2 μ) hc_eq.symm)

/-- The Birkhoff averages of the `L²` composition operator converge to the mean-ergodic
projection onto its fixed space. -/
theorem birkhoffAverage_tendsto_metProjection (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    Tendsto
      (birkhoffAverage 𝕜
        (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap id · g)
      atTop (𝓝 (metProjection (𝕜 := 𝕜) T hT g)) := by
  let Uᵢ : Lp E 2 μ →ₗᵢ[𝕜] Lp E 2 μ := Lp.compMeasurePreservingₗᵢ 𝕜 T hT
  let U : Lp E 2 μ →L[𝕜] Lp E 2 μ := Uᵢ.toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 := Uᵢ.norm_toContinuousLinearMap_le
  have hU := U.tendsto_birkhoffAverage_orthogonalProjection hU_norm g
  have hspace :
      U.eqLocus (1 : Lp E 2 μ →L[𝕜] Lp E 2 μ) =
        fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
    simpa only [U, Uᵢ] using
      (fixedSpace_eq_eqLocus (𝕜 := 𝕜) (E := E) (p := 2) T hT).symm
  simpa only [U, Uᵢ, metProjection, hspace,
    Submodule.coe_orthogonalProjectionOnto_apply] using hU

/-- Pairing a fixed `L²` vector on the left with the Birkhoff averages of the `L²` composition
operator converges to pairing with the mean-ergodic projection. -/
theorem tendsto_inner_birkhoffAverage_metProjection (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (F g : Lp E 2 μ) :
    Tendsto (fun N : ℕ ↦
        inner 𝕜 F (birkhoffAverage 𝕜
          (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap id N g))
      atTop (𝓝 (inner 𝕜 F (metProjection (𝕜 := 𝕜) T hT g))) :=
  ((continuous_const.inner continuous_id).tendsto _).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := 𝕜) T hT g)

/-- Pairing the Birkhoff averages of the `L²` composition operator on the left with a fixed `L²`
vector converges to pairing the mean-ergodic projection with that vector. -/
theorem tendsto_birkhoffAverage_inner_metProjection (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (g F : Lp E 2 μ) :
    Tendsto (fun N : ℕ ↦
        inner 𝕜 (birkhoffAverage 𝕜
          (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap id N g) F)
      atTop (𝓝 (inner 𝕜 (metProjection (𝕜 := 𝕜) T hT g) F)) :=
  ((continuous_id.inner continuous_const).tendsto _).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := 𝕜) T hT g)

end Probability

namespace Probability

/-- For an ergodic transformation on a zero-or-probability space, the Cesàro means of
`μ.real (A ∩ T^[n] ⁻¹' B)` converge to `μ.real A * μ.real B`. -/
theorem tendsto_cesaro_measureReal_inter_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, μ.real (A ∩ T^[n] ⁻¹' B))
      atTop (𝓝 (μ.real A * μ.real B)) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  · have hS_birk :=
      tendsto_inner_birkhoffAverage_metProjection (𝕜 := ℝ) T hT.toMeasurePreserving
        (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))
        (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ))
    rw [metProjection_eq_const_integral (𝕜 := ℝ) hT] at hS_birk
    simp only [L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul, mul_one,
      RCLike.inner_apply, conj_trivial] at hS_birk
    rw [mul_comm] at hS_birk
    refine hS_birk.congr fun N ↦ ?_
    rw [inner_birkhoffAverage_compMeasurePreserving hT.toMeasurePreserving]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Lp.indicatorConstLp_compMeasurePreserving,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]

/-- For a measure-preserving transformation on a zero-or-probability space, ergodicity is
equivalent to Cesàro convergence of `μ.real (A ∩ T^[n] ⁻¹' B)` to `μ.real A * μ.real B` for all
measurable sets `A` and `B`. -/
theorem ergodic_iff_tendsto_cesaro_measureReal_inter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B →
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, μ.real (A ∩ T^[n] ⁻¹' B))
          atTop (𝓝 (μ.real A * μ.real B)) := by
  refine ⟨fun h _ _ hA hB ↦ tendsto_cesaro_measureReal_inter_of_ergodic h hA hB, fun h ↦ ?_⟩
  refine Ergodic.of_preimage_eq hT fun s hs hsinv ↦ ?_
  have hconst : ∀ n : ℕ, μ.real (s ∩ T^[n] ⁻¹' s) = μ.real s := fun n ↦ by
    rw [Function.IsFixedPt.preimage_iterate hsinv n, Set.inter_self]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, μ.real s)
      atTop (𝓝 (μ.real s * μ.real s)) := by
    simpa only [hconst] using h hs hs
  have hsq : μ.real s * μ.real s = μ.real s :=
    tendsto_nhds_unique hlim (tendsto_cesaro_const _)
  exact μ.eventuallyEmptyOrUniv_of_measureReal_sq_eq hs.nullMeasurableSet hsq

end Probability

end TauCeti
