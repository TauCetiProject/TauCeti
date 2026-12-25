/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
public import TauCeti.Analysis.Fourier.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.WithLpVolume
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Fourier multipliers independent of an extra variable

An operator-valued Fourier multiplier on a finite-dimensional real inner product space
has exactly the same bound on its Euclidean product with another such space, when its
symbol ignores the second frequency variable and the exponent is nonzero. The bounds are
tested on the full inverse Fourier core and the fibres may be arbitrary complex Banach spaces.

This identifies a multiplier independent of an auxiliary frequency with the original
multiplier, including when their norms are infinite. In particular it allows estimates
obtained by regularization in one extra dimension to return to the original dimension.
Orthogonal splitting also identifies the bound and norm of a line symbol composed with
the inner product against a unit vector with those of the original line symbol. A finite
randomized family acting on a common input also retains its bound on adjoining unused
frequencies, at every exponent, with arbitrary a.e. strongly measurable coefficients on
an s-finite measure space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (dimension reduction for regularized Riesz transforms),
  and proof of Theorem 5.5.10 (randomized estimates).
-/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace TauCeti

variable {E D X Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : E → X →L[ℂ] Y} {C : ℝ≥0}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Ignoring a Euclidean frequency variable preserves and reflects the Fourier symbol
condition, including almost-everywhere strong measurability on each fixed vector. -/
@[simp]
theorem isFourierSymbol_prod_fst_iff :
    IsFourierSymbol volume (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) ↔
      IsFourierSymbol volume m := by
  constructor
  · intro hm
    obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp hm
    refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
    · have hB' := (volume_preserving_toLp E D).quasiMeasurePreserving.ae hB
      filter_upwards [Measure.ae_ae_of_ae_prod hB'] with ξ hξ
      exact hξ.exists.choose_spec
    · exact ((hmeas x).comp_measurePreserving
        (volume_preserving_toLp E D)).of_comp_fst (NeZero.ne _)
  · intro hm
    exact hm.comp_quasiMeasurePreserving
      (volume_preserving_ofLp E D).quasiMeasurePreserving.fst

section Randomized

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
  [Fintype ι] {r : ι → Ω → ℂ}

/-- A randomized family applied to a common input keeps its full-core bound on adjoining
unused Euclidean frequencies. The bound is independent of the added dimension. -/
theorem eLpNorm_randomized_fourierInv_prod_fst_le
    {m : ι → E → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν)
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
  by_cases hp : p = 0
  · subst p
    exact (eLpNorm_exponent_zero hF).le.trans zero_le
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
      𝓕⁻ (fun ξ ↦ 𝓕⁻ (fun η ↦ a (toLp 2 (ξ, η))) y) x :=
    Real.fourierInv_prod_fst_apply (m := fun _ ↦ ContinuousLinearMap.id ℂ X) ha ha x y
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

end Randomized

/-- A Fourier multiplier bound is preserved on adjoining an unused Euclidean frequency
variable. No operator-norm measurability of the symbol is required. -/
theorem FourierMultiplierBound.prod_fst (h : FourierMultiplierBound p m C) (hp : p ≠ 0) :
    FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C := by
  have hm : IsFourierSymbol volume (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) :=
    isFourierSymbol_prod_fst_iff.mpr h.isFourierSymbol
  apply FourierMultiplierBound.of_eLpNorm_le hp hm
  intro a ha hap
  have hle := eLpNorm_randomized_fourierInv_prod_fst_le
    (ι := Unit) (ν := Measure.dirac ()) (r := fun _ _ ↦ 1)
    (fun _ ↦ h.isFourierSymbol) (fun _ ↦ aestronglyMeasurable_const)
    (fun b hb hbp ↦ by
      simpa only [Fintype.sum_unique, one_smul, Function.comp_def] using
        (eLpNorm_comp_measurePreserving
          (h.isFourierSymbol.integrable_apply hb).continuous_fourierInv.aestronglyMeasurable
          (measurePreserving_fst (μ := volume) (ν := Measure.dirac ()))).trans_le
            (h.memLp_and_eLpNorm_le hb hbp).2) ha hap
  simp only [Fintype.sum_unique, one_smul] at hle
  have he := eLpNorm_comp_measurePreserving (p := p)
    (hm.integrable_apply ha).continuous_fourierInv.aestronglyMeasurable
    (measurePreserving_fst (μ := volume) (ν := Measure.dirac ()))
  simp only [Function.comp_def] at he
  rwa [he] at hle

private theorem prod_fst_tensor_bound
    (h : FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C)
    (hm : IsFourierSymbol volume m) (hp : p ≠ 0) (φ : 𝓢(D, ℂ))
    (hφ0 : eLpNorm (𝓕⁻ (φ : D → ℂ)) p volume ≠ 0)
    {a : E → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume := by
  have hdata : Integrable (fun z : WithLp 2 (E × D) ↦ φ z.snd • a z.fst) := by
    apply integrable_comp_toLp_prod_iff.mp
    simpa only [toLp_fst, toLp_snd, Measure.volume_eq_prod, Function.comp_def,
      Prod.fst_swap, Prod.snd_swap] using
      (φ.integrable.smul_prod ha).swap
  have hinput : MemLp (𝓕⁻ (fun z : WithLp 2 (E × D) ↦ φ z.snd • a z.fst)) p volume := by
    rw [funext (Real.fourierInv_prod_smul_right a (φ : D → ℂ))]
    exact (memLp_iff_eLpNorm_of_ne_zero hp).2 (by
      rw [AEStronglyMeasurable.eLpNorm_withLp_prod_smul_right
        ha.continuous_fourierInv.aestronglyMeasurable
        φ.integrable.continuous_fourierInv.aestronglyMeasurable]
      exact ENNReal.mul_lt_top hap.eLpNorm_lt_top (by
        simpa only [← SchwartzMap.fourierInv_coe] using
          (𝓕⁻ φ : 𝓢(D, ℂ)).eLpNorm_lt_top p volume))
  have hle := (h.memLp_and_eLpNorm_le hdata hinput).2
  simp only [map_smul] at hle
  rw [funext (Real.fourierInv_prod_smul_right (fun ξ ↦ m ξ (a ξ)) (φ : D → ℂ)),
    funext (Real.fourierInv_prod_smul_right a (φ : D → ℂ))] at hle
  rw [AEStronglyMeasurable.eLpNorm_withLp_prod_smul_right
      (hm.integrable_apply ha).continuous_fourierInv.aestronglyMeasurable
      φ.integrable.continuous_fourierInv.aestronglyMeasurable,
    AEStronglyMeasurable.eLpNorm_withLp_prod_smul_right
      ha.continuous_fourierInv.aestronglyMeasurable
      φ.integrable.continuous_fourierInv.aestronglyMeasurable, ← mul_assoc] at hle
  -- The nonzero finite scalar window factor cancels even if the output seminorm is infinite.
  exact (ENNReal.mul_le_mul_iff_left hφ0 (by simpa only [← SchwartzMap.fourierInv_coe] using
    ((𝓕⁻ φ : 𝓢(D, ℂ)).eLpNorm_lt_top p volume).ne)).mp hle

/-- A bound for a symbol independent of the second frequency variable implies the same
bound in the original dimension. -/
theorem FourierMultiplierBound.of_prod_fst
    (h : FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C) (hp : p ≠ 0) :
    FourierMultiplierBound p m C := by
  have hm := isFourierSymbol_prod_fst_iff.mp h.isFourierSymbol
  apply FourierMultiplierBound.of_eLpNorm_le hp hm
  intro a ha hap
  let b : ContDiffBump (0 : D) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(D, ℂ) := b.lowPassSchwartz one_ne_zero
  have hφ : (φ : D → ℂ) = fun ξ ↦ (b ξ : ℂ) := by
    ext ξ
    simp [φ, ContDiffBump.lowPassSchwartz_apply]
  have hφ0 : eLpNorm (𝓕⁻ (φ : D → ℂ)) p volume ≠ 0 := by
    intro hz
    have hae := (eLpNorm_eq_zero_iff hp).1 hz
    have hint : ∫ z, 𝓕⁻ (φ : D → ℂ) z = 0 := by
      simpa using integral_congr_ae hae
    rw [hφ, b.integral_fourierInv] at hint
    exact one_ne_zero hint
  exact prod_fst_tensor_bound h hm hp φ hφ0 ha hap

/-- Adjoining unused Euclidean frequencies preserves exactly the finite multiplier bounds. -/
@[simp]
theorem fourierMultiplierBound_prod_fst_iff (hp : p ≠ 0) :
    FourierMultiplierBound p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) C ↔
      FourierMultiplierBound p m C :=
  ⟨fun h ↦ h.of_prod_fst hp, fun h ↦ h.prod_fst hp⟩

/-- Adding an unused Euclidean frequency variable preserves the optimal multiplier norm,
including when no bounded multiplier exists. -/
@[simp]
theorem fourierMultiplierNorm_prod_fst (hp : p ≠ 0) :
    fourierMultiplierNorm p (fun ξ : WithLp 2 (E × D) ↦ m ξ.fst) =
      fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype, fourierMultiplierBound_prod_fst_iff hp]

/-- Composing a line symbol with the inner product against a unit vector preserves exactly
its admissible Fourier multiplier constants, at every nonzero exponent. -/
@[simp]
theorem fourierMultiplierBound_comp_inner_iff (hp : p ≠ 0) {v : E} (hv : ‖v‖ = 1)
    (m : ℝ → X →L[ℂ] Y) :
    FourierMultiplierBound p (fun ξ : E ↦ m ⟪ξ, v⟫) C ↔ FourierMultiplierBound p m C := by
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
  rw [← fourierMultiplierBound_comp_linearIsometryEquiv_iff
    (fun ξ : E ↦ m ⟪ξ, v⟫) A]
  simpa only [Function.comp_def, hA] using
    (fourierMultiplierBound_prod_fst_iff (D := Kᗮ) (X := X) (Y := Y)
      (m := m) hp)

/-- Composing a line symbol with the inner product against a unit vector preserves its
optimal Fourier multiplier norm, including when it is infinite. -/
@[simp]
theorem fourierMultiplierNorm_comp_inner (hp : p ≠ 0) {v : E} (hv : ‖v‖ = 1)
    (m : ℝ → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ : E ↦ m ⟪ξ, v⟫) = fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype, fourierMultiplierBound_comp_inner_iff hp hv]

end TauCeti
