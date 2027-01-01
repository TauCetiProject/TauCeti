/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Bochner.Fintype

/-!
# Bochner integrals along simple-function fibres

For any function `g` of a simple function `f`,
`MeasureTheory.SimpleFunc.integral_comp_eq_sum` computes its integral as the sum of `g`'s values
weighted by the measures of `f`'s fibres. No regularity of `g` or zero-preserving condition is
required.

`MeasureTheory.SimpleFunc.integral_comp_smul_eq_sum` is the weighted form, for the integral of
`g (f x) • w x` with an integrable weight `w` on an arbitrary measure space.

`MeasureTheory.SimpleFunc.integral_norm_sq_comp_eq_sum` expresses the squared norm integral
after a continuous linear map as a sum over the values weighted by square roots of fibre masses.
It applies on arbitrary measure spaces to square-integrable simple functions.

For a simple function `f : SimpleFunc X (Z → E)` taking values in a function space `Z → E` over a
normed `ℝ`-vector space `E` under a finite measure `μ`:

* `MeasureTheory.SimpleFunc.integral_apply_eq_sum_measureReal_smul`: when `E` is complete, the
  pointwise Bochner integral `fun z ↦ ∫ x, f x z ∂μ` equals the finite sum
  `∑ v ∈ f.range, μ.real (f ⁻¹' {v}) • v`.
* `MeasureTheory.SimpleFunc.integral_apply_mem`: without completeness, if `f x ∈ P` almost
  everywhere for an `R`-submodule `P : Submodule R (Z → E)` with `[SMul ℝ R]` and
  `[IsScalarTower ℝ R E]`, then `fun z ↦ ∫ x, f x z ∂μ ∈ P`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.SimpleFunc

variable {X Z E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

/-- A scalar-weighted integral of a simple function lies in any submodule containing
its values almost everywhere. The submodule need not be closed. -/
theorem integral_smul_mem {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (f : SimpleFunc X E)
    {P : Submodule 𝕜 E} (hP : ∀ᵐ x ∂μ, f x ∈ P) (c : X → 𝕜) :
    ∫ x, c x • f x ∂μ ∈ P := by
  let S := Submodule.span 𝕜 (Set.range f ∩ P)
  have : FiniteDimensional 𝕜 S :=
    FiniteDimensional.span_of_finite 𝕜 (f.finite_range.subset Set.inter_subset_left)
  refine (Submodule.span_le (p := P)).2 Set.inter_subset_right
    (integral_mem_of_isClosed S.isClosed_of_finiteDimensional ?_)
  exact hP.mono fun x hx ↦ S.smul_mem _ (Submodule.subset_span ⟨Set.mem_range_self x, hx⟩)

/-- Integrating any function of a simple function against a finite measure gives the sum of its
values weighted by the real measures of the original fibres. No regularity of `g` is required. -/
theorem integral_comp_eq_sum {β : Type*} [CompleteSpace E] [IsFiniteMeasure μ]
    (f : SimpleFunc X β) (g : β → E) :
    ∫ x, g (f x) ∂μ = ∑ b ∈ f.range, μ.real (f ⁻¹' {b}) • g b := by
  classical
  calc
    _ = ∫ x, ∑ b ∈ f.range, (f ⁻¹' {b}).indicator (fun _ ↦ g b) x ∂μ := by
      simp_rw [← f.map_apply g, f.map_apply_eq_sum_restrict_const,
        SimpleFunc.restrict_apply _ (f.measurableSet_fiber _), SimpleFunc.coe_const,
        Function.const_def]
    _ = ∑ b ∈ f.range, ∫ x, (f ⁻¹' {b}).indicator (fun _ ↦ g b) x ∂μ :=
      integral_finsetSum _ fun b _ ↦
        (integrable_const (g b)).indicator (f.measurableSet_fiber b)
    _ = _ := Finset.sum_congr rfl fun b _ ↦
      integral_indicator_const (g b) (f.measurableSet_fiber b)

/-- The weighted values `√m_c • c` of a square-integrable simple function, where `m_c` is the
measure of the cell on which it takes the value `c`, compute the integral of its squared norm
after any continuous linear map. -/
theorem integral_norm_sq_comp_eq_sum {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : SimpleFunc X E) (hG : MemLp G 2 μ) (ψ : E →L[ℝ] F) :
    ∫ ω, ‖ψ (G ω)‖ ^ 2 ∂μ =
      ∑ c : G.range, ‖ψ (√(μ.real (G ⁻¹' {(c : E)})) • (c : E))‖ ^ 2 := by
  have hGi : Integrable G μ := (SimpleFunc.memLp_iff_integrable (by simp)).mp hG
  have hint : Integrable (G.map fun c ↦ ‖ψ c‖ ^ 2) μ := by
    simpa [SimpleFunc.coe_map, Function.comp_def] using
      (ψ.comp_memLp' hG).integrable_norm_pow two_ne_zero
  rw [Finset.sum_coe_sort G.range (fun c ↦ ‖ψ (√(μ.real (G ⁻¹' {c})) • c)‖ ^ 2)]
  calc ∫ ω, ‖ψ (G ω)‖ ^ 2 ∂μ = (G.map fun c ↦ ‖ψ c‖ ^ 2).integral μ := by
        rw [SimpleFunc.integral_eq_integral _ hint]
        simp [SimpleFunc.coe_map]
    _ = _ := by
        rw [SimpleFunc.map_integral G _ hGi (by simp)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt measureReal_nonneg, smul_eq_mul]

/-- The pointwise Bochner integral of a simple function `f : SimpleFunc X (Z → E)` into a complete
normed `ℝ`-vector space equals the finite sum of its values weighted by the real measures of their
fibres, for any finite measure `μ`. -/
theorem integral_apply_eq_sum_measureReal_smul [CompleteSpace E] [IsFiniteMeasure μ]
    (f : SimpleFunc X (Z → E)) :
    (fun z ↦ ∫ x, f x z ∂μ) = ∑ v ∈ f.range, μ.real (f ⁻¹' {v}) • v := by
  ext z
  simpa only [Finset.sum_apply, Pi.smul_apply] using f.integral_comp_eq_sum (fun v ↦ v z)

/-- The pointwise Bochner integral of a simple function `f : SimpleFunc X (Z → E)` taking values
almost everywhere in an `R`-submodule `P : Submodule R (Z → E)` lies in `P`, for any finite measure
`μ` and any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem {R : Type*} [IsFiniteMeasure μ] [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] (f : SimpleFunc X (Z → E)) {P : Submodule R (Z → E)}
    (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P := by
  by_cases hE : CompleteSpace E
  · rw [f.integral_apply_eq_sum_measureReal_smul]
    refine P.sum_mem fun v _ ↦ ?_
    by_cases hv0 : μ.real (f ⁻¹' {v}) = 0
    · simp [hv0]
    · -- The fibre has positive measure, so it meets the conull set where `f x ∈ P`.
      have hne : μ (f ⁻¹' {v}) ≠ 0 := (measureReal_eq_zero_iff).not.mp hv0
      obtain ⟨x, hx_eq, hx_mem⟩ := nonempty_of_measure_ne_zero
        ((measure_inter_conull (t := {x | f x ∈ P}) hP).symm ▸ hne)
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx_eq
      exact P.smul_of_tower_mem _ (hx_eq ▸ hx_mem)
  · simp only [integral_of_not_completeSpace hE]; exact P.zero_mem

/-- Integrating a scalar function `g` of a simple function `f` against an integrable weight `w`
gives the sum of the values of `g`, weighted by the integrals of `w` over the fibres of `f`. -/
theorem integral_comp_smul_eq_sum {β 𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (f : SimpleFunc X β) {w : X → E} (hw : Integrable w μ) (g : β → 𝕜) :
    ∫ x, g (f x) • w x ∂μ = ∑ b ∈ f.range, g b • ∫ x in f ⁻¹' {b}, w x ∂μ := by
  have hfib (b : f.range) :
      (fun x ↦ (⟨f x, f.mem_range_self x⟩ : f.range)) ⁻¹' {b} = f ⁻¹' {(b : β)} := by
    ext x
    simp [Subtype.ext_iff]
  have h := integral_comp_smul_eq_sum_smul_setIntegral_preimage_singleton
    (Y := fun x ↦ (⟨f x, f.mem_range_self x⟩ : f.range))
    (fun b ↦ hfib b ▸ f.measurableSet_fiber b) hw fun b ↦ g b
  simp only [hfib] at h
  exact h.trans (Finset.sum_coe_sort f.range fun b ↦ g b • ∫ x in f ⁻¹' {b}, w x ∂μ)

end MeasureTheory.SimpleFunc
