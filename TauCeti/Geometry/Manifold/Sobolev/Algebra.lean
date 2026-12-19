/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The Sobolev spaces `H^s(M)`, `s > n / 2`, of a compact manifold are algebras

Let `M` be a manifold modelled on `ℝⁿ`, and let `ψᵢ` be finitely many cutoffs in charts `eᵢ` whose
readings `ψᵢ ∘ eᵢ` on `M`, extended by `0`, add up to `1`. The Sobolev space `H^s(M)` of this chart
partition is the closure of the chart readings `(ψᵢ · (u ∘ eᵢ⁻¹))ᵢ` of the smooth functions `u` in
the Hilbert sum `⨁ᵢ H^s(ℝⁿ)` (`TauCeti.chartSobolevSpace`). This file proves that for `s > n / 2`
the pointwise product of smooth functions extends to a continuous bilinear multiplication on
`H^s(M)` (`TauCeti.chartSobolevMul`, `TauCeti.chartSobolevMul_toChartSobolevSpace`), which makes
it a commutative algebra with unit the constant function `1`:

* `‖x y‖_{H^s(M)} ≤ C ‖x‖_{H^s(M)} ‖y‖_{H^s(M)}` (`TauCeti.exists_norm_chartSobolevMul_le`);
* the multiplication is commutative (`TauCeti.chartSobolevMul_comm`) and associative
  (`TauCeti.chartSobolevMul_assoc`), with unit `1` (`TauCeti.chartSobolevMul_one_left`,
  `TauCeti.chartSobolevMul_one_right`);
* it commutes with the inclusions `H^s(M) ⊆ H^r(M)` for `n / 2 < r ≤ s`
  (`TauCeti.chartSobolevInclusion_chartSobolevMul`), and with the isomorphisms between the spaces
  of two chart partitions (`TauCeti.chartSobolevSpaceCongr_chartSobolevMul`), so it does not depend
  on the chart partition.

The Sobolev spaces of maps from a compact manifold, such as the gauge group `H^{s + 1}(X, U(1))`
of the Seiberg–Witten equations on a closed four-manifold, are built on this multiplication.

## The argument

Let `χᵢ` be cutoffs in the charts `eᵢ` equal to `1` on the supports of the `ψᵢ`. Then the reading
of a product in the chart `eᵢ` is the product of two readings,

`ψᵢ · ((u v) ∘ eᵢ⁻¹) = (ψᵢ · (u ∘ eᵢ⁻¹)) · (χᵢ · (v ∘ eᵢ⁻¹))`

(`OpenPartialHomeomorph.cutoffPushforwardSchwartz_mul_apply`). The first factor is the `i`-th
component of the chart readings of `u`, and the second is the reading of `v` through `χᵢ`, which
extends to a continuous linear map `H^s(M) → H^s(ℝⁿ)` (`TauCeti.chartSobolevReading`). Since
`H^s(ℝⁿ)` is an algebra for `s > n / 2` (`BesselPotentialSpace.mulCLM`), the tuple

`(x, y) ↦ (xᵢ · (χᵢ-reading of y))ᵢ`

is a continuous bilinear map `H^s(M) × H^s(M) → ⨁ᵢ H^s(ℝⁿ)`. On smooth functions it is the chart
reading of the product, so by continuity and the density of smooth functions it takes values in
the closed subspace `H^s(M)`; this is the multiplication. The algebraic laws hold on smooth
functions and pass to `H^s(M)` by continuity and density.

## Main definitions

* `TauCeti.chartSobolevMul`: the multiplication `H^s(M) →L[ℂ] H^s(M) →L[ℂ] H^s(M)`.

## Main results

* `TauCeti.chartSobolevMul_toChartSobolevSpace`: on smooth functions the multiplication is the
  pointwise product.
* `TauCeti.exists_norm_chartSobolevMul_le`: the algebra estimate.
* `TauCeti.chartSobolevMul_comm`, `TauCeti.chartSobolevMul_assoc`,
  `TauCeti.chartSobolevMul_one_left`, `TauCeti.chartSobolevMul_one_right`: `H^s(M)` is a
  commutative algebra with unit.
* `TauCeti.chartSobolevInclusion_chartSobolevMul`, `TauCeti.chartSobolevSpaceCongr_chartSobolevMul`:
  compatibility with the inclusions and with changes of chart partition.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §3 (the algebra `H^s`, `s > n / 2`).
-/

public section

noncomputable section

open Set TauCeti OpenPartialHomeomorph Module
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- **Reading a product in a chart.** If the cutoff `χ` equals `1` on the support of the cutoff
`ψ`, the reading `ψ · ((u v) ∘ c⁻¹)` of a product is the product of the readings
`ψ · (u ∘ c⁻¹)` and `χ · (v ∘ c⁻¹)`. -/
theorem cutoffPushforwardSchwartz_mul_apply {ψ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
    (hχ : ∀ y ∈ tsupport ψ, χ y = 1) (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (y : CoordinateSpace n) :
    c.cutoffPushforwardSchwartz hc ψ (u * v) y =
      c.cutoffPushforwardSchwartz hc ψ u y * c.cutoffPushforwardSchwartz hc χ v y := by
  simp only [cutoffPushforwardSchwartz_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    Complex.real_smul]
  by_cases hy : y ∈ tsupport ψ
  · rw [hχ y hy, Complex.ofReal_one, one_mul, mul_assoc]
  · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]

end OpenPartialHomeomorph

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-! ### The multiplication -/

section Mul

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) {s : ℝ} (hs : (n : ℝ) < 2 * s)

/-- Cutoffs in the charts `eᵢ`, equal to `1` on the supports of the `ψᵢ`. -/
private def mulCutoff : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ) :=
  (TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ).choose

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [Fintype ι] in
private theorem mulCutoff_eq_one (i : ι) : ∀ y ∈ tsupport (ψ i), mulCutoff ψ i y = 1 :=
  (TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ).choose_spec i

omit [T2Space M] [Fintype ι] in
include hs in
private theorem finrank_lt_two_mul : finrank ℝ (CoordinateSpace n) < 2 * s := by
  rwa [finrank_euclideanSpace_fin]

/-- The `i`-th component of the product of `x ∈ H^s(M)` and `y ∈ H^s(M)` in `⨁ᵢ H^s(ℝⁿ)`: the
product in `H^s(ℝⁿ)` of the `i`-th component of `x` and the reading of `y` through the cutoff
`mulCutoff ψ i`. -/
private def mulComponent (i : ι) (x y : chartSobolevSpace he ψ s) : H^{s}(CoordinateSpace n) :=
  BesselPotentialSpace.mulCLM (finrank_lt_two_mul hs) (x.val i)
    (chartSobolevReading he ψ (he i) (mulCutoff ψ i) s y)

omit [T2Space M] in
private theorem norm_mulComponent_le (i : ι) (x y : chartSobolevSpace he ψ s) :
    ‖mulComponent he ψ hs i x y‖ ≤
      ‖BesselPotentialSpace.mulCLM (finrank_lt_two_mul hs)‖ *
        ‖chartSobolevReading he ψ (he i) (mulCutoff ψ i) s‖ * ‖x‖ * ‖y‖ := by
  have hx : ‖x.val i‖ ≤ ‖x‖ := PiLp.norm_apply_le _ i
  have hy := (chartSobolevReading he ψ (he i) (mulCutoff ψ i) s).le_opNorm y
  calc ‖mulComponent he ψ hs i x y‖
      ≤ ‖BesselPotentialSpace.mulCLM (finrank_lt_two_mul hs)‖ * ‖x.val i‖ *
          ‖chartSobolevReading he ψ (he i) (mulCutoff ψ i) s y‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ ‖BesselPotentialSpace.mulCLM (finrank_lt_two_mul hs)‖ * ‖x‖ *
          (‖chartSobolevReading he ψ (he i) (mulCutoff ψ i) s‖ * ‖y‖) := by gcongr
    _ = _ := by ring

/-- The constant of the bound on the product in `⨁ᵢ H^s(ℝⁿ)`. -/
private def mulConst : ℝ :=
  ∑ i, ‖BesselPotentialSpace.mulCLM (finrank_lt_two_mul hs)‖ *
    ‖chartSobolevReading he ψ (he i) (mulCutoff ψ i) s‖

omit [T2Space M] in
private theorem norm_toLp_mulComponent_le (x y : chartSobolevSpace he ψ s) :
    ‖(WithLp.toLp 2 fun i ↦ mulComponent he ψ hs i x y :
        PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n))‖ ≤ mulConst he ψ hs * ‖x‖ * ‖y‖ := by
  refine (PiLp.norm_le_sum_norm _).trans ?_
  simp only [mulConst, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ norm_mulComponent_le he ψ hs i x y

/-- The product of `x ∈ H^s(M)` and `y ∈ H^s(M)` in the Hilbert sum `⨁ᵢ H^s(ℝⁿ)`, with components
`mulComponent`. -/
private def chartSobolevMulAmbient :
    chartSobolevSpace he ψ s →L[ℂ] chartSobolevSpace he ψ s →L[ℂ]
      PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun x y ↦ WithLp.toLp 2 fun i ↦ mulComponent he ψ hs i x y)
      (fun x x' y ↦ by ext1 i; simp [mulComponent]) (fun c x y ↦ by ext1 i; simp [mulComponent])
      (fun x y y' ↦ by ext1 i; simp [mulComponent]) (fun c x y ↦ by ext1 i; simp [mulComponent]))
    (mulConst he ψ hs) fun x y ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_toLp_mulComponent_le he ψ hs x y

include hψ in
/-- On smooth functions the ambient product is the chart reading of the pointwise product. -/
private theorem chartSobolevMulAmbient_toChartSobolevSpace
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevMulAmbient he ψ hs (toChartSobolevSpace he ψ s u) (toChartSobolevSpace he ψ s v) =
      chartReading he ψ s (u * v) := by
  ext1 i
  simp only [chartSobolevMulAmbient, mulComponent, LinearMap.mkContinuous₂_apply,
    LinearMap.mk₂_apply, PiLp.toLp_apply, LinearMap.coe_toRangeClosure, chartReading_apply,
    chartSobolevReading_toChartSobolevSpace he ψ (he i) (mulCutoff ψ i) hψ]
  exact BesselPotentialSpace.mulCLM_toBesselPotentialSpaceCLM _
    ((e i).cutoffPushforwardSchwartz_mul_apply (he i) (mulCutoff_eq_one ψ i) u v)

include hψ in
/-- The ambient product of two elements of `H^s(M)` lies in `H^s(M)`. -/
private theorem chartSobolevMulAmbient_mem (x y : chartSobolevSpace he ψ s) :
    chartSobolevMulAmbient he ψ hs x y ∈ chartSobolevSpace he ψ s := by
  have hd := LinearMap.denseRange_toRangeClosure (chartReading he ψ s)
  have hS := LinearMap.isClosed_rangeClosure (chartReading he ψ s)
  refine hd.induction_on x (hS.preimage ((chartSobolevMulAmbient he ψ hs).flip y).continuous)
    fun u ↦ ?_
  refine hd.induction_on y
    (hS.preimage (chartSobolevMulAmbient he ψ hs (toChartSobolevSpace he ψ s u)).continuous)
    fun v ↦ ?_
  rw [chartSobolevMulAmbient_toChartSobolevSpace he ψ hψ hs]
  exact LinearMap.apply_mem_rangeClosure _ _

/-- **Multiplication on `H^s(M)`, `s > n / 2`.** For a chart partition, whose cutoffs read on `M`
add up to `1`, the continuous bilinear map `H^s(M) × H^s(M) → H^s(M)` extending the pointwise
product of smooth functions on `M` (`TauCeti.chartSobolevMul_toChartSobolevSpace`). It makes
`H^s(M)` a commutative algebra with unit (`TauCeti.chartSobolevMul_comm`,
`TauCeti.chartSobolevMul_assoc`, `TauCeti.chartSobolevMul_one_left`). -/
def chartSobolevMul :
    chartSobolevSpace he ψ s →L[ℂ] chartSobolevSpace he ψ s →L[ℂ] chartSobolevSpace he ψ s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun x y ↦
        ⟨chartSobolevMulAmbient he ψ hs x y, chartSobolevMulAmbient_mem he ψ hψ hs x y⟩)
      (fun x x' y ↦ Subtype.ext (by simp)) (fun c x y ↦ Subtype.ext (by simp))
      (fun x y y' ↦ Subtype.ext (by simp)) (fun c x y ↦ Subtype.ext (by simp)))
    (mulConst he ψ hs) fun x y ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_toLp_mulComponent_le he ψ hs x y

/-- The product in `H^s(M)` is the ambient product in `⨁ᵢ H^s(ℝⁿ)`. This holds by definition; it
is not proved by `LinearMap.mkContinuous₂_apply` because the topologies on the subspace
`H^s(M)` in the two statements are found through different instance paths. -/
private theorem coe_chartSobolevMul_apply (x y : chartSobolevSpace he ψ s) :
    (chartSobolevMul he ψ hψ hs x y : PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n)) =
      chartSobolevMulAmbient he ψ hs x y :=
  rfl

/-- On smooth functions, the multiplication of `H^s(M)` is the pointwise product. -/
@[simp]
theorem chartSobolevMul_toChartSobolevSpace (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevMul he ψ hψ hs (toChartSobolevSpace he ψ s u) (toChartSobolevSpace he ψ s v) =
      toChartSobolevSpace he ψ s (u * v) := by
  apply Subtype.ext
  rw [coe_chartSobolevMul_apply, LinearMap.coe_toRangeClosure,
    chartSobolevMulAmbient_toChartSobolevSpace he ψ hψ hs u v]

/-- **The algebra estimate.** There is a constant `C` with
`‖x y‖_{H^s(M)} ≤ C ‖x‖_{H^s(M)} ‖y‖_{H^s(M)}` for all `x, y ∈ H^s(M)`. -/
theorem exists_norm_chartSobolevMul_le :
    ∃ C, ∀ x y, ‖chartSobolevMul he ψ hψ hs x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  ⟨mulConst he ψ hs, fun x y ↦ by
    rw [← Submodule.norm_coe, coe_chartSobolevMul_apply, chartSobolevMulAmbient,
      LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
    exact norm_toLp_mulComponent_le he ψ hs x y⟩

/-- **Multiplication on `H^s(M)` is commutative.** -/
theorem chartSobolevMul_comm (x y : chartSobolevSpace he ψ s) :
    chartSobolevMul he ψ hψ hs x y = chartSobolevMul he ψ hψ hs y x := by
  have h : chartSobolevMul he ψ hψ hs = (chartSobolevMul he ψ hψ hs).flip :=
    LinearMap.rangeClosure_ext _ fun u ↦ LinearMap.rangeClosure_ext _ fun v ↦ by
      simp [mul_comm]
  exact congrArg (· x y) h

/-- **Multiplication on `H^s(M)` is associative.** -/
theorem chartSobolevMul_assoc (x y z : chartSobolevSpace he ψ s) :
    chartSobolevMul he ψ hψ hs (chartSobolevMul he ψ hψ hs x y) z =
      chartSobolevMul he ψ hψ hs x (chartSobolevMul he ψ hψ hs y z) := by
  set B := chartSobolevMul he ψ hψ hs
  have hd := LinearMap.denseRange_toRangeClosure (chartReading he ψ s)
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine hd.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  refine hd.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  simp [B, mul_assoc]

/-- **The constant function `1` is a unit for the multiplication on `H^s(M)`.** -/
@[simp]
theorem chartSobolevMul_one_left (x : chartSobolevSpace he ψ s) :
    chartSobolevMul he ψ hψ hs (toChartSobolevSpace he ψ s 1) x = x := by
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) fun u ↦ ?_
  simp

/-- **The constant function `1` is a unit for the multiplication on `H^s(M)`.** -/
@[simp]
theorem chartSobolevMul_one_right (x : chartSobolevSpace he ψ s) :
    chartSobolevMul he ψ hψ hs x (toChartSobolevSpace he ψ s 1) = x := by
  rw [chartSobolevMul_comm, chartSobolevMul_one_left]

/-- **The multiplication commutes with the inclusions.** For `n / 2 < r ≤ s`, the inclusion
`H^s(M) ⊆ H^r(M)` sends products in `H^s(M)` to products in `H^r(M)`. -/
theorem chartSobolevInclusion_chartSobolevMul {r : ℝ} (hr : (n : ℝ) < 2 * r) (h : r ≤ s)
    (x y : chartSobolevSpace he ψ s) :
    chartSobolevInclusion he ψ h (chartSobolevMul he ψ hψ hs x y) =
      chartSobolevMul he ψ hψ hr (chartSobolevInclusion he ψ h x)
        (chartSobolevInclusion he ψ h y) := by
  have hd := LinearMap.denseRange_toRangeClosure (chartReading he ψ s)
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine hd.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp

/-- **The multiplication does not depend on the chart partition.** The isomorphism between the
Sobolev spaces `H^s(M)` of two chart partitions (`TauCeti.chartSobolevSpaceCongr`) sends products
to products. -/
theorem chartSobolevSpaceCongr_chartSobolevMul {κ : Type*} [Fintype κ]
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1) (x y : chartSobolevSpace he ψ s) :
    chartSobolevSpaceCongr he ψ he' φ hψ hφ s (chartSobolevMul he ψ hψ hs x y) =
      chartSobolevMul he' φ hφ hs (chartSobolevSpaceCongr he ψ he' φ hψ hφ s x)
        (chartSobolevSpaceCongr he ψ he' φ hψ hφ s y) := by
  have hd := LinearMap.denseRange_toRangeClosure (chartReading he ψ s)
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine hd.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp [LinearMap.rangeClosureCongr_toRangeClosure]

end Mul

end TauCeti
