/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Dimension-free lifting of randomized Fourier estimates

A finite randomized family of Fourier multipliers acting on a common input retains its
bound when unused Euclidean frequency variables are adjoined. Orthogonal changes of
variables then lift a line estimate to any unit direction, with the same constant.
The random coefficients may live on any s-finite measure space; in particular this
applies to real signs and unit-circle phases.

These results let one-dimensional randomized convolution estimates act in a chosen
coordinate of a higher-dimensional input. This is the dimension-reduction step used
when a Haar cutoff is removed on the dilates of one Whitney cube. The estimates use the
full inverse Fourier core, arbitrary complex Banach fibres and every nonzero exponent,
including infinity. The product lifting uses `Real.fourierInv_prod_fst_apply` and
iterated `eLpNorm`s. No operator-norm measurability of the symbols is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {E D X Y Ω ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] [Fintype ι]
  {p : ℝ≥0∞} {C : ℝ≥0} {r : ι → Ω → ℂ}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A randomized estimate on the full inverse Fourier core is invariant under a linear
isometry of the frequency domain. The spatial and random measures remain separate. -/
theorem eLpNorm_randomized_fourierInv_comp_linearIsometryEquiv_le
    {m : ι → E → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν)
    (h : ∀ (a : E → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
          C * eLpNorm (𝓕⁻ a) p volume)
    (A : D ≃ₗᵢ[ℝ] E) {a : D → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun z : D × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i (A ξ) (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume := by
  have hcov : 𝓕⁻ (a ∘ A.symm) = 𝓕⁻ a ∘ A.symm :=
    funext (Real.fourierInv_comp_linearIsometry A.symm a)
  have hai : Integrable (a ∘ A.symm) :=
    A.symm.measurePreserving.integrable_comp_of_integrable ha
  have hapi : MemLp (𝓕⁻ (a ∘ A.symm)) p volume := by
    rw [hcov]
    exact hap.comp_measurePreserving A.symm.measurePreserving
  have hb := h _ hai hapi
  have hout (i : ι) : Integrable (fun ξ ↦ m i (A ξ) (a ξ)) :=
    ((hm i).comp_quasiMeasurePreserving
      A.measurePreserving.quasiMeasurePreserving).integrable_apply ha
  have hmeas : AEStronglyMeasurable (fun z : D × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i (A ξ) (a ξ)) z.1) (volume.prod ν) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hr i).comp_snd.smul (hout i).continuous_fourierInv.aestronglyMeasurable.comp_fst
  have heq (i : ι) : (fun ξ ↦ m i ξ ((a ∘ A.symm) ξ)) =
      (fun ξ ↦ m i (A ξ) (a ξ)) ∘ A.symm := by ext ξ; simp
  simp_rw [heq, Real.fourierInv_comp_linearIsometry] at hb
  rw [hcov, eLpNorm_comp_measurePreserving ha.continuous_fourierInv.aestronglyMeasurable
    A.symm.measurePreserving] at hb
  simpa only [Function.comp_def, Prod.map_apply, id_eq] using
    (eLpNorm_comp_measurePreserving hmeas
      (A.symm.measurePreserving.prod (MeasurePreserving.id ν))).symm.trans_le hb

/-- A randomized family applied to a common input keeps its full-core bound on adjoining
unused Euclidean frequencies. The bound is independent of the added dimension. -/
theorem eLpNorm_randomized_fourierInv_prod_fst_le
    {m : ι → E → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν) (hp : p ≠ 0)
    (h : ∀ (a : E → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
          C * eLpNorm (𝓕⁻ a) p volume)
    {a : WithLp 2 (E × D) → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun z : WithLp 2 (E × D) × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i ξ.fst (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume := by
  have hi (i : ι) : Integrable (fun ξ : WithLp 2 (E × D) ↦ m i ξ.fst (a ξ)) :=
    (isFourierSymbol_prod_fst_iff.mpr (hm i)).integrable_apply ha
  have hout (i : ι) (x : E) (y : D) :
      𝓕⁻ (fun ξ : WithLp 2 (E × D) ↦ m i ξ.fst (a ξ)) (toLp 2 (x, y)) =
        𝓕⁻ (fun ξ ↦ m i ξ (𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y)) x :=
    Real.fourierInv_prod_fst_apply ha (hi i) x y
  let F : WithLp 2 (E × D) × Ω → Y := fun z ↦
    ∑ i, r i z.2 • 𝓕⁻ (fun ξ ↦ m i ξ.fst (a ξ)) z.1
  have hF : AEStronglyMeasurable F (volume.prod ν) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hr i).comp_snd.smul (hi i).continuous_fourierInv.aestronglyMeasurable.comp_fst
  have hP : MeasurePreserving
      (fun z : D × (E × Ω) ↦ (toLp 2 (z.2.1, z.1), z.2.2))
      (volume.prod (volume.prod ν)) (volume.prod ν) :=
    (((volume_preserving_toLp E D).prod (MeasurePreserving.id ν)).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id ν))).comp
        ((measurePreserving_prodAssoc volume volume ν).symm MeasurableEquiv.prodAssoc)
  have hAp := hap.comp_measurePreserving (volume_preserving_toLp E D)
  have hsec := (hAp.comp_measurePreserving Measure.measurePreserving_swap).ae_memLp_prod_right
  have hA := ha.comp_toLp_prod
  have hin (x : E) (y : D) : 𝓕⁻ a (toLp 2 (x, y)) =
      𝓕⁻ (fun ξ ↦ 𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y) x := by
    simpa only [Real.fourierInv_eq_fourier_neg, Function.comp_def,
      WithLp.addEquiv_apply, WithLp.addEquiv_symm_apply, toLp_ofLp, ← toLp_neg, Prod.neg_mk] using
      Real.fourier_comp_addEquiv_symm_apply_snd hA (-x) (-y)
  rw [← eLpNorm_comp_measurePreserving hF hP,
    eLpNorm_prod_eq_eLpNorm_eLpNorm (hF.comp_measurePreserving hP)]
  rw [← eLpNorm_comp_measurePreserving ha.continuous_fourierInv.aestronglyMeasurable
    (volume_preserving_toLp E D), Measure.volume_eq_prod,
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      (ha.continuous_fourierInv.aestronglyMeasurable.comp_measurePreserving
        (volume_preserving_toLp E D)),
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hp)]
  apply eLpNorm_mono_eNorm_ae (hF.comp_measurePreserving hP).eLpNorm_prod_right
  filter_upwards [hsec] with y hy
  have hai : Integrable (fun ξ ↦ 𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y) := by
    simpa only [Real.fourierInv_eq_fourier_neg] using Real.integrable_fourier_snd hA (-y)
  simpa only [Function.comp_apply, F, hout, hin,
    eNorm_eq_self] using h _ hai
      (by simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, hin] using hy)

/-- A randomized line-multiplier estimate acts in every unit direction with exactly the
same constant. In particular it acts in a chosen Euclidean coordinate, independently
of the other coordinates. -/
theorem eLpNorm_randomized_fourierInv_comp_inner_le
    {m : ι → ℝ → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν) (hp : p ≠ 0)
    (h : ∀ (a : ℝ → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
          C * eLpNorm (𝓕⁻ a) p volume)
    {v : E} (hv : ‖v‖ = 1) {a : E → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i ⟪ξ, v⟫ (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume := by
  let K := ℝ ∙ v
  let A : WithLp 2 (ℝ × Kᗮ) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton v hv)
      (LinearIsometryEquiv.refl ℝ Kᗮ)).trans K.orthogonalDecomposition.symm
  have hA (ξ : WithLp 2 (ℝ × Kᗮ)) : ⟪A ξ, v⟫ = ξ.fst := by
    have horth : ⟪(ξ.snd : E), v⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp ξ.snd.property
    simp [A, LinearIsometryEquiv.withLpProdCongr_apply,
      Submodule.orthogonalDecomposition_symm_apply, inner_add_left,
      real_inner_smul_left, hv, horth]
  have hfst (ξ : E) : (A.symm ξ).fst = ⟪ξ, v⟫ := by
    simpa only [A.apply_symm_apply] using (hA (A.symm ξ)).symm
  have hb := eLpNorm_randomized_fourierInv_comp_linearIsometryEquiv_le
    (fun i ↦ isFourierSymbol_prod_fst_iff.mpr (hm i)) hr
    (fun b hb hbp ↦ eLpNorm_randomized_fourierInv_prod_fst_le hm hr hp h hb hbp)
    A.symm ha hap
  simpa only [hfst] using hb

end TauCeti
