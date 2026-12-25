/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite representability and mask constants

An entrywise multiplier estimate for double random sums passes to a finitely representable
space with exactly the same constant. Every finite array lies in a finite-dimensional span,
so the existing Lᵖ comparison theorem for almost isometric embeddings applies to its
randomizations. This finite-test transfer allows any coefficient law and every moment,
including infinity.

Finite representability also decreases every mask constant, in particular both the full and
the triangular one, again for any coefficient law and every moment. The proof applies the same
almost isometric embeddings directly to the ratios that define a mask constant. In particular a
triangular truncation obstruction on finite-dimensional operator spaces also obstructs any space
in which all those spaces are finitely representable. This is the local stability principle used
to connect triangular truncation to finite cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 97–98, and §7.5.c, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace TauCeti

open TypeCotype

section NormedField

variable {𝕜 E F ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s C : ℝ≥0∞} {M : Mask}

/-- A fixed entrywise multiplier bound in double random norm passes to every finitely
representable space with the same constant. No assumptions on the law or moment are needed. -/
theorem FinitelyRepresentable.doubleNorm_smul_le (h : FinitelyRepresentable 𝕜 E F)
    (a : ι × κ → 𝕜)
    (hF : ∀ y : ι × κ → F, doubleNorm ν s (a • y) ≤ C * doubleNorm ν s y) (x : ι × κ → E) :
    doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x := by
  classical
  let S := Submodule.span 𝕜 (Set.range x)
  let : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let y : ι × κ → S := fun ij ↦ ⟨x ij, Submodule.subset_span ⟨ij, rfl⟩⟩
  have hnorm (b : ι × κ → 𝕜) : doubleNorm ν s (b • y) = doubleNorm ν s (b • x) := by
    simpa [doubleNorm_def, Function.comp_def, y] using
      (S.subtypeₗᵢ.eLpNorm_comp
        (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • (b • y) (i, j))
        s ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))).symm
  have htest : doubleNorm ν s (a • y) ≤ C * doubleNorm ν s y := by
    rw [doubleNorm_def, doubleNorm_def]
    apply (h.submodule S).eLpNorm_le_of_forall_comp
      (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) (a • y)).aestronglyMeasurable
      (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) y).aestronglyMeasurable
    intro T
    simpa only [Function.comp_def, _root_.map_sum, map_smul, Pi.smul_apply', doubleNorm_def] using
      hF (fun ij ↦ T (y ij))
  have hnorm_one : doubleNorm ν s y = doubleNorm ν s x := by
    simpa only [one_smul] using hnorm (1 : ι × κ → 𝕜)
  simpa only [hnorm a, hnorm_one] using htest

/-- Finite representability decreases every mask constant, in particular both the full and the
triangular one. No assumptions on the law or moment are needed. -/
theorem FinitelyRepresentable.maskConst_le (h : FinitelyRepresentable 𝕜 E F) :
    maskConst E M ν s ≤ maskConst F M ν s := by
  rw [maskConst_def]
  refine iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  let S := Submodule.span 𝕜 (Set.range x)
  let : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let y : Fin k × Fin k → S := fun ij ↦ ⟨x ij, Submodule.subset_span ⟨ij, rfl⟩⟩
  let μ := (Measure.pi fun _ : Fin k ↦ ν).prod (Measure.pi fun _ : Fin k ↦ ν)
  -- The random sum of `b • y` in the finite-dimensional span `S`.
  let R (b : Fin k × Fin k → 𝕜) (z : (Fin k → 𝕜) × (Fin k → 𝕜)) : S :=
    ∑ i, ∑ j, (z.1 i * z.2 j) • (b • y) (i, j)
  have hnorm (b : Fin k × Fin k → 𝕜) : doubleNorm ν s (b • x) = eLpNorm (R b) s μ := by
    simpa [doubleNorm_def, Function.comp_def, y, R] using
      S.subtypeₗᵢ.eLpNorm_comp (R b) s μ
  have hR (b : Fin k × Fin k → 𝕜) : AEStronglyMeasurable (R b) μ :=
    (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) (b • y)).aestronglyMeasurable
  have hc : ContinuousAt (fun ε : ℝ ↦ (1 - ε)⁻¹ * (1 + ε)) 0 := by fun_prop (disch := norm_num)
  have hlim := ENNReal.Tendsto.mul_const (b := maskConst F M ν s)
    ((ENNReal.continuous_ofReal.continuousAt.comp hc).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) (.inl (by simp))
  refine ge_of_tendsto (by simpa using hlim) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (X := ℝ) zero_lt_one)] with ε (hε : 0 < ε) (hε₁ : ε < 1)
  obtain ⟨T, hT⟩ := h.exists_continuousLinearMap S hε
  have hTnorm (b : Fin k × Fin k → 𝕜) :
      doubleNorm ν s (b • fun ij ↦ T (y ij)) = eLpNorm (T ∘ R b) s μ := by
    simp only [doubleNorm_def, Function.comp_def, _root_.map_sum, map_smul, Pi.smul_apply',
      R, μ]
  have hlo : eLpNorm (R a) s μ ≤ ENNReal.ofReal (1 - ε)⁻¹ * eLpNorm (T ∘ R a) s μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hR a)
      (ae_of_all μ fun z ↦ (le_inv_mul_iff₀ (by linarith : 0 < 1 - ε)).2 (hT (R a z)).1) s
  have hhi : eLpNorm (T ∘ R 1) s μ ≤ ENNReal.ofReal (1 + ε) * eLpNorm (R 1) s μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (T.continuous.comp_aestronglyMeasurable (hR 1))
      (ae_of_all μ fun z ↦ (hT (R 1 z)).2) s
  rw [show doubleNorm ν s x = eLpNorm (R 1) s μ by simpa using hnorm 1, hnorm,
    ← ENNReal.mul_div_mul_left (c := ENNReal.ofReal (1 + ε)) _ _
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 - ε)⁻¹ * eLpNorm (T ∘ R a) s μ) /
        eLpNorm (T ∘ R 1) s μ := by gcongr
    _ = ENNReal.ofReal ((1 - ε)⁻¹ * (1 + ε)) *
        (eLpNorm (T ∘ R a) s μ / eLpNorm (T ∘ R 1) s μ) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), mul_div_assoc, mul_div_assoc]
      ac_rfl
    _ ≤ _ := by
      rw [← hTnorm, ← hTnorm, one_smul]
      gcongr
      exact div_le_maskConst _ ha

end NormedField

end TauCeti
