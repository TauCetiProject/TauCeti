/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.Flux
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The divergence in a chart

Let `ρ = √det (gᵢⱼ)` be the Riemannian volume density in the chart frame `e₁, …, eₙ` at `α`, and
write `Xᵏ` for the coefficients of a vector field `X` in that frame. This file proves the classical
coordinate formula for the Riemannian divergence

`ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)`,

where `∂ₖ` is differentiation along `eₖ`. Thus `ρ div X` is a flat divergence in the chart, which
is what lets the integral of a divergence against the Riemannian volume be computed by the flat
divergence theorem in coordinates. No orientation is involved, and the formulas hold at every
point of the chart domain, including boundary and corner points.

The formula rests on the derivative of the volume density. For any connection compatible with
the metric, differentiating the Gram matrix gives `dG = Pᵀ G + G P`, where `P` is the matrix of the
connection form in the chart frame, and Jacobi's formula `d (det G) = det G * trace (G⁻¹ dG)` turns
this into `dρ = ρ trace P`; these general identities are
`Riemannian.Tensor.mvfderiv_det_chartGramMatrix` and `TauCeti.mvfderiv_chartVolumeDensity`. For the
Levi-Civita connection, torsion-freeness identifies `trace P (eⱼ)` with the contracted Christoffel
symbol `∑ₖ Γᵏₖⱼ`, which appears when the trace of `∇X` is expanded in the frame.

## Main results

* `TauCeti.mvfderiv_chartVolumeDensity_chartLocalFrame`: `∂ⱼ log ρ = ∑ₖ Γᵏₖⱼ` for the
  Levi-Civita connection.
* `TauCeti.divergence_eq_sum_christoffelSymbol`: `div X = ∑ₖ (∂ₖ Xᵏ + ∑ⱼ Xʲ Γᵏₖⱼ)`.
* `TauCeti.chartVolumeDensity_mul_divergence`: the coordinate formula `ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)`.
* `TauCeti.stdChartVolumeDensity_mul_divergence`: the same formula in the standard Euclidean basis
  chart frame.
* `TauCeti.sum_fderivWithin_chartFlux_eq_chartVolumeDensity_mul_divergence`: the flux formula
  on the chart target using derivatives within the model range.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the divergence and the Riemannian density) and Chapter 5 (the Levi-Civita
  connection and its Christoffel symbols in coordinates).
-/

public section

open Bundle FiberBundle Riemannian.Tensor TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The divergence in a chart frame.** In the chart frame `e₁, …, eₙ` at `α`, the divergence of a
vector field `X` with coefficients `Xᵏ` is `div X = ∑ₖ (∂ₖ Xᵏ + ∑ⱼ Xʲ Γᵏₖⱼ)` at every point of the
chart domain where `X` is differentiable, where `∂ₖ` is the derivative along `eₖ` and `Γᵏᵢⱼ` are the
Christoffel symbols of the Levi-Civita connection in that frame. -/
theorem divergence_eq_sum_christoffelSymbol (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    divergence I X y = ∑ k,
      (mvfderiv I (fun z ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
          (Module.finBasis ℝ E) k z (X z)) y (chartLocalFrame (I := I) α k y) +
        ∑ j, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) j y
            (X y) *
          christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
            (CovariantDerivative.leviCivitaConnection I M) k j k y) := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  -- Trace `∇X` in the frame, and expand `∇_{eₖ} X` by the frame formula.
  rw [divergence_def, trace_eq_sum_localFrameCoeff I b hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, covariantDerivative_apply_localFrame_eq_sum b
      ((CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet))
      hy hX k, map_sum]
  simp [localFrameCoeff_localFrame b hy, chartLocalFrame_def, e, b]

/-- **The contracted Christoffel symbols.** In the chart frame `e₁, …, eₙ` at `α`, the derivative of
the volume density `ρ` along `eⱼ` is `ρ ∑ₖ Γᵏₖⱼ`, where `Γᵏᵢⱼ` are the Christoffel symbols of the
Levi-Civita connection in that frame; that is, `∂ⱼ log ρ = ∑ₖ Γᵏₖⱼ`. -/
theorem mvfderiv_chartVolumeDensity_chartLocalFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (chartVolumeDensity (I := I) α) y (chartLocalFrame (I := I) α j y) =
      chartVolumeDensity (I := I) α y *
        ∑ k, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
          (CovariantDerivative.leviCivitaConnection I M) k j k y := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion
  rw [mvfderiv_chartVolumeDensity
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).isMetricCompatible α hy]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- By torsion-freeness `Γᵏₖⱼ = Γᵏⱼₖ = (∇_{eⱼ} eₖ)ᵏ`.
  rw [christoffelSymbol_comm ht _ α (by simpa using hy) k j k, christoffelSymbol_apply,
    chartLocalFrame_def]

/-- **The divergence in a chart.** Let `ρ` be the volume density in the chart frame `e₁, …, eₙ`
at `α`, and let `Xᵏ` be the coefficients of the vector field `X` in that frame. At every point `y`
of the chart domain where `X` is differentiable, `ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)`, where `∂ₖ` is the
derivative along `eₖ`. -/
theorem chartVolumeDensity_mul_divergence (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    chartVolumeDensity (I := I) α y * divergence I X y =
      ∑ k, mvfderiv I (fun z ↦ chartVolumeDensity (I := I) α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y (chartLocalFrame (I := I) α k y) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hρ : MDiffAt (chartVolumeDensity (I := I) α) y :=
    ((contMDiffOn_chartVolumeDensity (n := 1) α).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  -- Expand `∂ₖ (ρ Xᵏ) = ρ ∂ₖ Xᵏ + Xᵏ ∂ₖ ρ`; the terms `Xᵏ ∂ₖ ρ = ρ ∑ⱼ Xᵏ Γʲⱼₖ` are the
  -- Christoffel terms of `ρ div X`.
  have hprod (k : Fin (Module.finrank ℝ E)) (w : TangentSpace I y) :
      mvfderiv I (fun z ↦ chartVolumeDensity (I := I) α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y w =
        chartVolumeDensity (I := I) α y * mvfderiv I (fun z ↦
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z
            (X z)) y w +
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
            (X y) * mvfderiv I (chartVolumeDensity (I := I) α) y w :=
    congrArg (fun L ↦ L w)
      (mvfderiv_mul hρ (mdifferentiableAt_localFrameCoeff (Module.finBasis ℝ E) hy hX k))
  simp only [divergence_eq_sum_christoffelSymbol α hy hX, hprod,
    mvfderiv_chartVolumeDensity_chartLocalFrame α hy, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- On the chart target, the divergence of the coordinate flux within the model range equals
the Riemannian divergence multiplied by the chart density, including at boundary points. -/
theorem sum_fderivWithin_chartFlux_eq_chartVolumeDensity_mul_divergence (α : M)
    {X : (x : M) → TangentSpace I x} {z : E} (hz : z ∈ (extChartAt I α).target)
    (hX : MDiffAt (T% X) ((extChartAt I α).symm z)) :
    ∑ k, fderivWithin ℝ
        ((Module.finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) α) α X k)
        (Set.range I) z (Module.finBasis ℝ E k) =
      chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
        divergence I X ((extChartAt I α).symm z) := by
  have hy := extChartAt_symm_mem_chart_source hz
  rw [chartVolumeDensity_mul_divergence α (by simpa using hy) hX]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chartLocalFrame_def, (Module.finBasis ℝ E).fderivWithin_chartFlux_apply_eq_mvfderiv _ k hz]

/-- In a boundaryless chart, the coordinate flux divergence equals the Riemannian
divergence multiplied by the chart density. -/
theorem sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence [I.Boundaryless] (α : M)
    {X : (x : M) → TangentSpace I x} {z : E} (hz : z ∈ (extChartAt I α).target)
    (hX : MDiffAt (T% X) ((extChartAt I α).symm z)) :
    ∑ k, fderiv ℝ ((Module.finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) α) α X k) z
      (Module.finBasis ℝ E k) =
        chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
          divergence I X ((extChartAt I α).symm z) := by
  simpa only [I.range_eq_univ, fderivWithin_univ] using
    sum_fderivWithin_chartFlux_eq_chartVolumeDensity_mul_divergence α hz hX

section StdChart

variable {m : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem stdChartVolumeDensity_mul_localFrameCoeff_eventuallyEq_sum
    (α : M) {y : M}
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).baseSet)
    (X : (x : M) → TangentSpace I x) (i : Fin m) :
    (fun z ↦ stdChartVolumeDensity (I := I) α z *
        (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).localFrameCoeff I
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i z (X z)) =ᶠ[nhds y]
      fun z ↦ ∑ j : Fin m,
        (EuclideanSpace.finBasisAddHaarFactor m *
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.repr
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))).reindex
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))) j) i) •
          (chartVolumeDensity (I := I) α z *
            (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).localFrameCoeff I
              (Module.finBasis ℝ (EuclideanSpace ℝ (Fin m)))
              ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))).symm j) z (X z)) := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α
  set stdB := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  set finB := Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))
  set finσ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
  rw [e.localFrameCoeff_eq_coeff (I := I) hz, ← stdB.sum_repr_mul_repr (finB.reindex finσ) _ i,
    stdChartVolumeDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e.localFrameCoeff_eq_coeff (I := I) hz, Module.Basis.repr_reindex_apply, smul_eq_mul]
  ring

/-- Chart divergence formula `ρ_std div X = ∑ᵢ ∂ᵢ (ρ_std Xⁱ)` in the standard Euclidean basis
frame. -/
theorem stdChartVolumeDensity_mul_divergence
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin m)) (fun x : M ↦ TangentSpace I x)]
    (α : M) {y : M}
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).baseSet)
    {X : (x : M) → TangentSpace I x} (hX : MDiffAt (T% X) y) :
    stdChartVolumeDensity (I := I) α y * divergence I X y =
      ∑ i : Fin m, mvfderiv I (fun z ↦ stdChartVolumeDensity (I := I) α z *
        (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).localFrameCoeff I
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i z (X z)) y
        ((trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α).localFrame
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i y) := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let _ : ContMDiffVectorBundle 1 (EuclideanSpace ℝ (Fin m)) (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) α
  set stdB := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  set finB := Module.finBasis ℝ (EuclideanSpace ℝ (Fin m))
  set finσ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  let D : ℝ := EuclideanSpace.finBasisAddHaarFactor m
  let A (i j : Fin m) : ℝ := stdB.repr (finB.reindex finσ j) i
  let g (k) (z : M) : ℝ := chartVolumeDensity (I := I) α z * e.localFrameCoeff I finB k z (X z)
  have hρ := ((contMDiffOn_chartVolumeDensity (n := 1) α).contMDiffAt
    (e.open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hfk (k) : MDiffAt (g k) y := hρ.mul (mdifferentiableAt_localFrameCoeff finB hy hX k)
  calc stdChartVolumeDensity (I := I) α y * divergence I X y
      = D * ∑ j : Fin m,
          mvfderiv I (g (finσ.symm j)) y (chartLocalFrame (I := I) α (finσ.symm j) y) := by
          rw [stdChartVolumeDensity_def, mul_assoc, chartVolumeDensity_mul_divergence α hy hX]
          congr 1
          exact (Equiv.sum_comp finσ.symm fun k ↦
            mvfderiv I (g k) y (chartLocalFrame (I := I) α k y)).symm
    _ = ∑ i : Fin m, ∑ j : Fin m, (D * A i j) *
          mvfderiv I (g (finσ.symm j)) y (e.localFrame stdB i y) := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [chartLocalFrame_def,
            stdB.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy
              (e.localFrame finB (finσ.symm j) y),
            continuousLinearMapAt_localFrame finB hy, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, smul_eq_mul, ← Module.Basis.reindex_apply finB finσ j]; ring
    _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Eq.symm ?_
          rw [(stdChartVolumeDensity_mul_localFrameCoeff_eventuallyEq_sum α hy X i).mvfderiv_eq,
            TauCeti.mvfderiv_fun_sum (f := fun j z ↦ (D * A i j) • g (finσ.symm j) z)
              (fun j _ ↦ (hfk (finσ.symm j)).const_smul _), sum_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [TauCeti.mvfderiv_const_smul (hfk (finσ.symm j)), smul_apply, smul_eq_mul]

end StdChart

end TauCeti
