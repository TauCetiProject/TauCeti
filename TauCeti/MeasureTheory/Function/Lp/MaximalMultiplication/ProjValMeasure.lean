/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Spectrum
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The spectral measure of a multiplication operator

Let `μ` be a measure on `α` and `F` a complex Hilbert space. Multiplication by the indicators of the
measurable subsets of `α` is a projection-valued measure on `L²(μ; F)`, whose diagonal measure at
`u` is `‖u‖² μ`. For a real measurable function `h` on `α`, the maximal operator of multiplication
by `h` is self-adjoint, and its spectral measure is the image of this projection-valued measure
under `h`: the spectral projection of a Borel set `B` is multiplication by the indicator of
`h ⁻¹' B`.

So the spectral types of the operator are determined by the image measure `μ.map h`. If it is
absolutely continuous with respect to `ν`, then every vector is of absolutely continuous type
relative to `ν`; if it is singular to `ν` without point masses, then every vector is of singular
continuous type. The measure `μ` need not be `σ`-finite.

## Main definitions

* `MeasureTheory.Lp.indicatorPVM μ F`: the projection-valued measure on `L²(μ; F)` of multiplication
  by indicators.

## Main results

* `MeasureTheory.Lp.spectralPVM_maximalMultiplication`: the spectral measure of multiplication by
  `h` is the image of `Lp.indicatorPVM μ F` under `h`.
* `MeasureTheory.Lp.acSubspace_spectralPVM_maximalMultiplication_eq_top`,
  `MeasureTheory.Lp.scSubspace_spectralPVM_maximalMultiplication_eq_top`: multiplication operators
  of absolutely continuous and of singular continuous type.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, (2.72), (3.7) and Section 3.3.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

variable {μ F} in
omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem lintegral_enorm_sq_ne_top (u : Lp F 2 μ) : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ ≠ ⊤ :=
  ((Lp.aestronglyMeasurable u).memLp_two_iff_lintegral_enorm_sq_lt_top.1 (Lp.memLp u)).ne

variable {μ F} in
omit [CompleteSpace F] in
private theorem inner_indicatorMultiplication_self {B : Set α} (hB : MeasurableSet B)
    (u : Lp F 2 μ) :
    ⟪u, indicatorMultiplication ℂ 2 hB u⟫_ℂ =
      (((μ.withDensity fun x ↦ ‖u x‖ₑ ^ 2) B).toReal : ℂ) := by
  have h : (fun x ↦ ⟪u x, indicatorMultiplication ℂ 2 hB u x⟫_ℂ) =ᵐ[μ]
      B.indicator fun x ↦ ((‖u x‖ₑ ^ 2).toReal : ℂ) := by
    filter_upwards [indicatorMultiplication_ae (𝕜 := ℂ) (p := 2) hB u] with x hx
    rw [hx]
    by_cases hxB : x ∈ B
    · simp [hxB, inner_self_eq_norm_sq_to_K]
    · simp [hxB]
  have hmeas : AEMeasurable (fun x ↦ ‖u x‖ₑ ^ 2) (μ.restrict B) :=
    ((Lp.aestronglyMeasurable u).eNorm.pow_const 2).restrict
  rw [L2.inner_def, integral_congr_ae h, integral_indicator hB, integral_complex_ofReal,
    withDensity_apply _ hB, integral_toReal hmeas (ae_of_all _ fun x ↦ by simp)]

/-- The projection-valued measure on `L²(μ; F)` that assigns to a measurable set the operator of
multiplication by its indicator. Its diagonal measure at `u` is `‖u‖² μ`. -/
def indicatorPVM : ProjValMeasure α (Lp F 2 μ) where
  proj _ hB := indicatorMultiplication ℂ 2 hB
  diag u := μ.withDensity fun x ↦ ‖u x‖ₑ ^ 2
  diag_finite u := isFiniteMeasure_withDensity (lintegral_enorm_sq_ne_top u)
  inner_proj _ hB u := inner_indicatorMultiplication_self hB u
  proj_univ := indicatorMultiplication_univ
  proj_inter _ _ hB hC := indicatorMultiplication_comp_indicatorMultiplication hB hC

variable {μ F}

/-- The projections of `Lp.indicatorPVM μ F` are the multiplications by indicators. -/
@[simp]
theorem indicatorPVM_proj {B : Set α} (hB : MeasurableSet B) :
    (indicatorPVM μ F).proj B hB = indicatorMultiplication ℂ 2 hB := (rfl)

/-- The diagonal measure of `Lp.indicatorPVM μ F` at `u` is `‖u‖² μ`. -/
@[simp]
theorem indicatorPVM_diag (u : Lp F 2 μ) :
    (indicatorPVM μ F).diag u = μ.withDensity fun x ↦ ‖u x‖ₑ ^ 2 := (rfl)

/-- The maximal operator of multiplication by a real function is self-adjoint. -/
theorem isSelfAdjoint_maximalMultiplication_ofReal {h : α → ℝ} (hh : AEStronglyMeasurable h μ) :
    IsSelfAdjoint (maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)) :=
  isSelfAdjoint_maximalMultiplication (continuous_ofReal.comp_aestronglyMeasurable hh)
    (ae_of_all _ fun _ ↦ conj_ofReal _)

variable {h : α → ℝ} (hh : Measurable h)

/-- **The spectral measure of a multiplication operator.** The spectral measure of the maximal
operator of multiplication by a real measurable function `h` is the image under `h` of the
projection-valued measure of multiplication by indicators. -/
theorem spectralPVM_maximalMultiplication
    (hA : IsSelfAdjoint (maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ))) :
    (maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA =
      (indicatorPVM μ F).map h hh := by
  symm
  refine (hA.eq_spectralPVM_iff _).2 fun z hz u ↦ ?_
  have hz' := hA.mem_continuousResolventSet_of_im_ne_zero (z := z) hz.ne'
  have hmeas : Measurable fun s : ℝ ↦ (z - s)⁻¹ := by fun_prop
  have hden : AEMeasurable (fun x ↦ ‖u x‖ₑ ^ 2) μ :=
    (Lp.aestronglyMeasurable u).eNorm.pow_const 2
  rw [ProjValMeasure.map_diag, indicatorPVM_diag, integral_map hh.aemeasurable
    hmeas.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀ hden
    (ae_of_all _ fun x ↦ by simp), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [resolvent_maximalMultiplication_ae hz' u] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [mul_comm]

variable (hA : IsSelfAdjoint (maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)))

/-- The spectral projection of a multiplication operator on a Borel set `B` is multiplication by the
indicator of the preimage of `B`. -/
theorem spectralPVM_maximalMultiplication_proj {B : Set ℝ} (hB : MeasurableSet B) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).proj B hB =
      indicatorMultiplication ℂ 2 (hh hB) := by
  rw [spectralPVM_maximalMultiplication hh, ProjValMeasure.map_proj, indicatorPVM_proj]

include hh in
/-- The diagonal measure of multiplication by `h` at `u` is the image under `h` of `‖u‖² μ`. -/
theorem spectralPVM_maximalMultiplication_diag (u : Lp F 2 μ) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).diag u =
      (μ.withDensity fun x ↦ ‖u x‖ₑ ^ 2).map h := by
  rw [spectralPVM_maximalMultiplication hh, ProjValMeasure.map_diag, indicatorPVM_diag]

include hh in
/-- The diagonal measures of multiplication by `h` are absolutely continuous with respect to the
image of `μ` under `h`. -/
theorem spectralPVM_maximalMultiplication_diag_absolutelyContinuous (u : Lp F 2 μ) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).diag u ≪ μ.map h := by
  rw [spectralPVM_maximalMultiplication_diag hh]
  exact (withDensity_absolutelyContinuous _ _).map hh

variable {ν : Measure ℝ}

include hh in
/-- If the image of `μ` under `h` is absolutely continuous with respect to `ν`, then every vector is
of absolutely continuous type for multiplication by `h`. -/
theorem acSubspace_spectralPVM_maximalMultiplication_eq_top (hν : μ.map h ≪ ν) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).acSubspace ν = ⊤ :=
  Submodule.eq_top_iff'.2 fun u ↦ ProjValMeasure.mem_acSubspace_iff.2
    ((spectralPVM_maximalMultiplication_diag_absolutelyContinuous hh hA u).trans hν)

include hh in
/-- If the image of `μ` under `h` is singular to `ν` and has no point masses, then every vector is
of singular continuous type for multiplication by `h`. -/
theorem scSubspace_spectralPVM_maximalMultiplication_eq_top (hν : μ.map h ⟂ₘ ν)
    [NullSingletonClass (μ.map h)] :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).scSubspace ν = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun u ↦ ProjValMeasure.mem_scSubspace_iff.2 ?_
  have hac := spectralPVM_maximalMultiplication_diag_absolutelyContinuous hh hA u
  exact ⟨hν.mono_ac hac .rfl, ⟨fun t ↦ hac (measure_singleton t)⟩⟩

end MeasureTheory.Lp
