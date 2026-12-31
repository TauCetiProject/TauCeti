/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Stationary
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.PointProcess.Stationary.Basic
import TauCeti.Probability.Determinantal.Map
import TauCeti.Probability.Determinantal.Uniqueness

/-!
# Stationary determinantal point processes

Let `N` be a determinantal point process on a σ-compact group, whose kernel `K` is almost
everywhere positive semidefinite with respect to a σ-finite translation-invariant measure `μ`. Its
law is invariant under all translations exactly when, for every `n` and every translation `t`,
`det [K (xᵢ + t, xⱼ + t)] = det [K (xᵢ, xⱼ)]` at `μⁿ`-almost every tuple. The kernel itself need
not be translation invariant. For a nowhere-vanishing function `h`, multiplying the kernel by
the gauge factor `h x * (h y)⁻¹` can change it while preserving all its determinants.

A *stationary kernel* `(x, y) ↦ C₀ (x - y)` (`TauCeti.stationaryKernel`) has the constant
diagonal `C₀ 0`; so a determinantal point process whose kernel is stationary has intensity
`C₀(0)` times the reference measure.

## Main declarations

* `TauCeti.IsDeterminantal.intensity_stationary`: a determinantal point process with stationary
  kernel `C₀ (x - y)` with respect to `μ` has intensity measure `Re C₀(0) • μ`.
* `TauCeti.IsDeterminantal.isStationary_iff_det_submatrix_add`: a determinantal point process
  with an almost everywhere positive semidefinite kernel is stationary if and only if its
  kernel determinants are translation invariant almost everywhere.
* `TauCeti.IsDeterminantal.isStationary_of_stationaryKernel`: a determinantal point process with
  an almost everywhere positive semidefinite stationary kernel is stationary.

## References

* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, (3.1), p. 861.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Proposition 5.6.1, p. 275.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **The intensity of a determinantal point process with a stationary kernel**: if `N` is
determinantal with the stationary kernel `C₀ (x - y)` with respect to a σ-finite measure `μ`, its
intensity measure is `Re C₀(0) • μ`, where `Re C₀(0)` is read through `ENNReal.ofReal` (so a
negative real part gives the zero measure). -/
theorem IsDeterminantal.intensity_stationary {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [AddGroup S] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] {P : Measure Ω} {N : Ω → PointMeasure S} {C₀ : S → 𝕜}
    {μ : Measure S} [SigmaFinite μ] (h : IsDeterminantal P N (stationaryKernel C₀) μ) :
    Measure.intensity P (fun ω ↦ (N ω : Measure S)) =
      ENNReal.ofReal (RCLike.re (C₀ 0)) • μ := by
  rw [h.intensity_eq_withDensity]
  simp only [stationaryKernel_apply, sub_self, withDensity_const]

section Group

variable {Ω G 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [AddGroup G] [IsTopologicalAddGroup G] [SigmaCompactSpace G]
  {P : Measure Ω} {N : Ω → PointMeasure G} {μ : Measure G} [SigmaFinite μ] [μ.IsAddRightInvariant]

/-- **Stationarity of determinantal point processes**: on a σ-compact group with a σ-finite
measure `μ` invariant under right translations, a determinantal point process with an almost
everywhere positive semidefinite kernel `K` is stationary if and only if, for every `n` and `t`,
the kernel determinant `det [K (xᵢ, xⱼ)]` is unchanged when all points `xᵢ` are replaced by
`xᵢ + t`, at `μⁿ`-almost every `n`-tuple. -/
theorem IsDeterminantal.isStationary_iff_det_submatrix_add {K : G → G → 𝕜}
    (h : IsDeterminantal P N K μ) (hK : IsAEPSDKernel K μ) :
    Probability.IsStationary P N ↔
      ∀ (n : ℕ) (t : G), ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
        ((Matrix.of K).submatrix (fun i ↦ x i + t) fun i ↦ x i + t).det =
          ((Matrix.of K).submatrix x x).det := by
  rw [Probability.isStationary_iff_map_vadd h.measurable.aemeasurable, forall_comm]
  refine forall_congr' fun t ↦ ?_
  -- The translate `t +ᵥ N` is determinantal with kernel `K (x + t) (y + t)`.
  rw [eq_comm, h.map_eq_map_iff_ae_det_eq (h.vadd t) hK]
  refine forall_congr' fun n ↦ Filter.eventually_congr (.of_forall fun x ↦ ?_)
  have hsub : (Matrix.of fun y z ↦ K (y + t) (z + t)).submatrix x x =
      (Matrix.of K).submatrix (fun i ↦ x i + t) fun i ↦ x i + t := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [hsub, eq_comm]

/-- **Stationary kernels give stationary processes**: on a σ-compact group with a σ-finite measure
invariant under right translations, a determinantal point process with an almost everywhere positive
semidefinite kernel of the form `C₀ (x - y)` is stationary. -/
theorem IsDeterminantal.isStationary_of_stationaryKernel {C₀ : G → 𝕜}
    (h : IsDeterminantal P N (stationaryKernel C₀) μ) (hK : IsAEPSDKernel (stationaryKernel C₀) μ) :
    Probability.IsStationary P N := by
  refine (h.isStationary_iff_det_submatrix_add hK).2 fun n t ↦ .of_forall fun x ↦ ?_
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, stationaryKernel_add_add]

end Group

end TauCeti
