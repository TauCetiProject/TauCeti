/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.Probability.Ergodic.MeanErgodic
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Products with a system whose correlations decay in Cesàro mean

Let `T` preserve a probability measure `μ` on `X`, and suppose that for all measurable sets `A`, `B`
the Cesàro means `N⁻¹ ∑_{n < N} |μ(A ∩ T⁻ⁿ B) - μ(A) μ(B)|` tend to `0`. This file proves that
`T × S` is then ergodic for `μ × ν` for every ergodic map `S` of a probability space `(Y, ν)`
(`MeasureTheory.MeasurePreserving.ergodic_prodMap_of_tendsto_cesaro`).

The correlation of two rectangles is the product of the correlations of their sides. The first
factor is Cesàro close to a constant, and the second has a Cesàro limit by ergodicity, so the
averaged correlations of `C × D` and `A × B` tend to `μ(C) ν(D) μ(A) ν(B)`. By the mean ergodic
theorem and the totality of indicators of rectangles, the projection of `1_{A × B}` to the invariant
functions is the constant `μ(A) ν(B)`. So an invariant function has the same inner products with
rectangles as its integral, and it is constant.

`MeasureTheory.L2.inner_indicatorConstLp_compMeasurePreserving` gives the correlations of
sets as inner products in `L²`, and `Ergodic.tendsto_cesaro_measureReal_inter` their Cesàro limit
for the ergodic factor. The argument is the discrete-time form of
`MeasureTheory.Measure.IsWeaklyMixing.ergodicVAdd_prod`.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Proposition 6.2.1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → X} {S : Y → Y}
  {μ : Measure X} {ν : Measure Y}

/-- **Projection of rectangles to the invariant functions.** If the correlations of `T` decay in
Cesàro mean and `S` is ergodic, the mean ergodic projection for `T × S` of the indicator of a
rectangle `A × B` is the constant `μ(A) ν(B)`. -/
private theorem metProjection_indicator_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ)
    (hC : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0))
    (hS : Ergodic S ν) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    TauCeti.Probability.metProjection (𝕜 := ℝ) (Prod.map T S) (hT.prod hS.toMeasurePreserving)
        (indicatorConstLp 2 (hA.prod hB).nullMeasurableSet (measure_ne_top (μ.prod ν) _) (1 : ℝ)) =
      Lp.const 2 (μ.prod ν) (μ.real A * ν.real B) := by
  set R := hT.prod hS.toMeasurePreserving
  rw [← sub_eq_zero]
  refine Lp.eq_zero_of_forall_inner_indicatorConstLp_prod (𝕜 := ℝ) _ fun C D hC' hD ↦ ?_
  -- The averaged correlations converge to the inner product with the projection.
  have h₁ := (tendsto_const_nhds (x := indicatorConstLp 2 (hC'.prod hD).nullMeasurableSet
    (measure_ne_top (μ.prod ν) _) (1 : ℝ))).inner (𝕜 := ℝ)
      (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) _ R
        (indicatorConstLp 2 (hA.prod hB).nullMeasurableSet (measure_ne_top (μ.prod ν) _) (1 : ℝ)))
  have h₂ := TauCeti.tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub (C := 1)
    (b := fun n ↦ ν.real (D ∩ S^[n] ⁻¹' B))
    (fun n ↦ (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one) (hC C A hC' hA)
    (hS.tendsto_cesaro_measureReal_inter hB D)
  have h := tendsto_nhds_unique h₁ (h₂.congr fun N ↦ ?_)
  · rw [inner_sub_right, h, L2.inner_const_right, integral_indicatorConstLp,
      measureReal_prod_prod]
    simp only [smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
    ring
  · rw [birkhoffAverage, birkhoffSum, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have := L2.inner_indicatorConstLp_compMeasurePreserving (𝕜 := ℝ) (R.iterate n) (hC'.prod hD)
      (hA.prod hB) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← Lp.compMeasurePreserving_iterate R n] at this
    refine Eq.trans ?_ this.symm
    rw [Prod.map_iterate, preimage_prod_map_prod, prod_inter_prod, measureReal_prod_prod,
      RCLike.ofReal_real_eq_id, id_eq]

/-- **Ergodicity of products.** Let `T` preserve a probability measure `μ`, with set correlations
`μ(A ∩ T⁻ⁿ B)` that are close to `μ(A) μ(B)` in Cesàro mean. Then `T × S` is ergodic for every
ergodic map `S` of a probability space. -/
theorem MeasurePreserving.ergodic_prodMap_of_tendsto_cesaro [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hT : MeasurePreserving T μ μ)
    (hC : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0))
    (hS : Ergodic S ν) : Ergodic (Prod.map T S) (μ.prod ν) := by
  set R := hT.prod hS.toMeasurePreserving
  refine .of_preimage_eq R fun E hE hinv ↦ ?_
  set F : Lp ℝ 2 (μ.prod ν) :=
    indicatorConstLp 2 hE.nullMeasurableSet (measure_ne_top _ _) 1 with hF
  have hfix : F ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (p := 2) (Prod.map T S) R := by
    rw [TauCeti.Probability.mem_fixedSpace_iff, hF, Lp.indicatorConstLp_compMeasurePreserving]
    simp only [hinv]
  -- `F` minus its integral is orthogonal to every rectangle.
  have hconst : F = Lp.const 2 (μ.prod ν) (∫ z, F z ∂(μ.prod ν)) := by
    rw [← sub_eq_zero]
    refine Lp.eq_zero_of_forall_inner_indicatorConstLp_prod (𝕜 := ℝ) _ fun A B hA hB ↦ ?_
    have horth := Submodule.inner_left_of_mem_orthogonal hfix
      (TauCeti.Probability.sub_metProjection_mem_orthogonal (𝕜 := ℝ) _ R
        (indicatorConstLp 2 (hA.prod hB).nullMeasurableSet (measure_ne_top (μ.prod ν) _) (1 : ℝ)))
    rw [metProjection_indicator_prod hT hC hS hA hB, inner_sub_left, L2.inner_const_left,
      sub_eq_zero] at horth
    rw [inner_sub_right, horth, L2.inner_const_right,
      integral_indicatorConstLp (hA.prod hB).nullMeasurableSet,
      measureReal_prod_prod]
    simp [mul_comm]
  have hae : (F : X × Y → ℝ) =ᵐ[μ.prod ν] Function.const _ (∫ z, F z ∂(μ.prod ν)) := by
    generalize ∫ z, F z ∂(μ.prod ν) = c at hconst ⊢
    rw [hconst]
    exact Lp.coeFn_const 2 _ c
  have hind : (F : X × Y → ℝ) =ᵐ[μ.prod ν] E.indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  exact (EventuallyEmptyOrUniv.indicator_const_iff_of_ne one_ne_zero).1
    ((EventuallyConst.const _).congr (hae.symm.trans hind))

end MeasureTheory
