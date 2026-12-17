/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.CoreDuality
public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Adjoint estimates for operator-valued Fourier multipliers

For the bilinear pairing between a complex Banach space and its dual, the adjoint symbol is
`ξ ↦ m (-ξ)*`, where the star denotes precomposition of functionals. Integral duality and
Fourier-core norming pass a multiplier estimate to this reflected symbol at the conjugate
exponent. No reflexivity or Radon–Nikodým property is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The reflected adjoint of a Bochner measurable, essentially bounded symbol sends
integrable dual-valued frequency data to integrable data. -/
theorem _root_.MeasureTheory.Integrable.precomp_neg {a : V → StrongDual ℂ Y}
    (ha : Integrable a) {m : V → X →L[ℂ] Y} (hm : AEStronglyMeasurable m)
    {B : ℝ} (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) :
    Integrable (fun ξ ↦ precomp ℂ (m (-ξ)) (a ξ)) := by
  simpa only [precomp_apply, compL_apply, Function.comp_def] using
    (compL ℂ X Y ℂ).integrable_of_bilin_of_bdd_right B ha
      (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb)

/-- The bilinear adjoint identity for an operator-valued Fourier symbol. The two multiplied
frequency data must be integrable; no smoothness of the symbol is required. -/
theorem integral_fourierInv_precomp_fourier_apply_eq (m : V → X →L[ℂ] Y)
    {f : V → X} {g : V → StrongDual ℂ Y} (hf : Integrable f) (hg : Integrable g)
    (hmf : Integrable (fun ξ ↦ m ξ (𝓕 f ξ)))
    (hmg : Integrable (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 g ξ))) :
    ∫ x, (𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 g ξ)) x) (f x) =
      ∫ x, g x (𝓕⁻ (fun ξ ↦ m ξ (𝓕 f ξ)) x) := by
  have hl := hmg.integral_bilin_fourierInv_eq hf
    (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  have hr := hmf.integral_bilin_fourierInv_eq hg
    (ContinuousLinearMap.id ℂ (StrongDual ℂ Y)).flip
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply] at hl hr
  rw [hl, hr]
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    Real.fourierInv_eq_fourier_neg]
  rw [← integral_neg_eq_self]
  simp only [neg_neg]

/-- A full-core multiplier estimate passes to the reflected adjoint symbol on Schwartz inputs,
with the same constant at the conjugate exponent. -/
theorem eLpNorm_fourierInv_precomp_fourier_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [q.HolderConjugate p] (hp : p ≠ ∞)
    {m : V → X →L[ℂ] Y} (hm : AEStronglyMeasurable m) {B : ℝ}
    (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) {C : ℝ≥0∞}
    (hT : ∀ v : V → X, Integrable v → MemLp (𝓕⁻ v) p volume →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ C * eLpNorm (𝓕⁻ v) p volume)
    (g : 𝓢(V, StrongDual ℂ Y)) :
    eLpNorm (𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 (g : V → StrongDual ℂ Y) ξ))) q volume ≤
      C * eLpNorm (g : V → StrongDual ℂ Y) q volume := by
  have hmg : Integrable (fun ξ ↦ precomp ℂ (m (-ξ)) (𝓕 (g : V → StrongDual ℂ Y) ξ)) :=
    Integrable.precomp_neg (by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 g).integrable) hm hb
  refine hmg.continuous_fourierInv.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_fourierInv_le (q := q) hp
      (C := C * eLpNorm (g : V → StrongDual ℂ Y) q volume)
      (B := ∫ ξ, ‖precomp ℂ (m (-ξ)) (𝓕 (g : V → StrongDual ℂ Y) ξ)‖)
      (.of_forall fun x ↦ ?_) fun v hv hvi hvp ↦ ?_
  · rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  · have hinv := hv.fourier_fourierInv_ae_eq hvi
    have hmv := hv.clm_apply_of_forall
      (fun x ↦ (ContinuousLinearMap.apply ℂ Y x).continuous.comp_aestronglyMeasurable hm) hb
    have heq : (fun ξ ↦ m ξ (𝓕 (𝓕⁻ v) ξ)) =ᵐ[volume] fun ξ ↦ m ξ (v ξ) :=
      hinv.mono fun ξ hξ ↦ congrArg (m ξ) hξ
    have hmf : Integrable (fun ξ ↦ m ξ (𝓕 (𝓕⁻ v) ξ)) := hmv.congr heq.symm
    rw [integral_fourierInv_precomp_fourier_apply_eq m hvi g.integrable hmf hmg]
    simp_rw [Real.fourierInv_congr_ae heq]
    calc ‖∫ x, g x (𝓕⁻ (fun ξ ↦ m ξ (v ξ)) x)‖ₑ
        ≤ eLpNorm (g : V → StrongDual ℂ Y) q volume *
            eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume :=
          enorm_integral_clm_apply_le (p := q) (q := p)
      _ ≤ eLpNorm (g : V → StrongDual ℂ Y) q volume * (C * eLpNorm (𝓕⁻ v) p volume) := by
        gcongr
        exact hT v hv hvp
      _ = (C * eLpNorm (g : V → StrongDual ℂ Y) q volume) * eLpNorm (𝓕⁻ v) p volume := by ring

/-- The reflected adjoint of an operator-norm Bochner measurable, essentially bounded symbol
satisfies the conjugate-exponent estimate on the full inverse Fourier core. The finite constant
is preserved, without reflexivity assumptions on either Banach space. -/
theorem eLpNorm_fourierInv_precomp_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] (hp : p ≠ ∞) (hq : q ≠ ∞)
    {m : V → X →L[ℂ] Y} (hm : AEStronglyMeasurable m) {B : ℝ}
    (hb : ∀ᵐ ξ, ‖m ξ‖ ≤ B) {C : ℝ≥0}
    (hT : ∀ v : V → X, Integrable v → MemLp (𝓕⁻ v) p volume →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (v ξ))) p volume ≤ (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) p volume)
    {v : V → StrongDual ℂ Y} (hv : Integrable v) (hvq : MemLp (𝓕⁻ v) q volume) :
    eLpNorm (𝓕⁻ (fun ξ ↦ precomp ℂ (m (-ξ)) (v ξ))) q volume ≤
      (C : ℝ≥0∞) * eLpNorm (𝓕⁻ v) q volume := by
  let a : V → StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := fun ξ ↦ precomp ℂ (m (-ξ))
  have ha : a = fun ξ ↦ (compL ℂ X Y ℂ).flip (m (-ξ)) := by
    ext ξ φ x
    simp [a]
  have ham : AEStronglyMeasurable a := by
    rw [ha]
    simpa only [Function.comp_def] using (compL ℂ X Y ℂ).flip.continuous
      |>.comp_aestronglyMeasurable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hab : ∀ᵐ ξ, ‖a ξ‖ ≤ max B 0 := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb] with ξ hξ
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right B 0)
    intro φ
    simp only [a, precomp_apply]
    calc ‖φ.comp (m (-ξ))‖ ≤ ‖φ‖ * ‖m (-ξ)‖ := opNorm_comp_le _ _
      _ ≤ ‖φ‖ * max B 0 := by gcongr; exact hξ.trans (le_max_left B 0)
      _ = max B 0 * ‖φ‖ := mul_comm _ _
  apply eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap hq ham hab (C := C) ?_ hv hvq
  intro s
  have hs := eLpNorm_fourierInv_precomp_fourier_le (q := q) hp hm hb hT (𝓕⁻ s)
  have hF : 𝓕 ((𝓕⁻ s : 𝓢(V, StrongDual ℂ Y)) : V → StrongDual ℂ Y) = s := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rw [hF] at hs
  simpa only [a, SchwartzMap.fourierInv_coe] using hs

/-- A scalar multiplier bound passes to the reflected symbol on Schwartz inputs at the
conjugate exponent, including `p = 1` and `q = ∞`. The pairing is bilinear. -/
theorem eLpNorm_fourierInv_scalar_adjoint_fourier_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [q.HolderConjugate p] (hp : p ≠ ∞) {m : V → ℂ} {C : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C)
    (f : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m (-ξ) * 𝓕 (f : V → ℂ) ξ)) q volume ≤
      C * eLpNorm (f : V → ℂ) q volume := by
  have hm : AEStronglyMeasurable m := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one] using (isFourierSymbol_iff.mp h.isFourierSymbol).2 (1 : ℂ)
  let L : ℂ →L[ℂ] StrongDual ℂ ℂ := toSpanSingleton ℂ (ContinuousLinearMap.id ℂ ℂ)
  let g := f.postcompCLM L
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have hb := eLpNorm_fourierInv_precomp_fourier_le (q := q) hp
    (hm.smul_const (ContinuousLinearMap.id ℂ ℂ)) hB
    (fun a ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2) g
  have hin : 𝓕 (g : V → StrongDual ℂ ℂ) = fun ξ ↦ L (𝓕 (f : V → ℂ) ξ) :=
    funext (L.fourier_comp f.integrable)
  have heq : (fun ξ ↦ precomp ℂ (m (-ξ) • ContinuousLinearMap.id ℂ ℂ)
      (𝓕 (g : V → StrongDual ℂ ℂ) ξ)) =
      fun ξ ↦ L (m (-ξ) * 𝓕 (f : V → ℂ) ξ) := by
    ext ξ
    simp [hin, L, mul_comm, mul_left_comm]
  have hfi : Integrable (𝓕 (f : V → ℂ)) := by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 f).integrable
  have hi : Integrable (fun ξ ↦ m (-ξ) * 𝓕 (f : V → ℂ) ξ) := by
    simpa using h.comp_neg.isFourierSymbol.integrable_apply hfi
  rw [heq, funext (L.fourierInv_comp hi)] at hb
  have hnorm (z : ℂ) : ‖L z‖ = ‖z‖ := by simp [L, norm_smul]
  have hleft := eLpNorm_congr_norm_ae (μ := (volume : Measure V)) (p := q)
    (L.continuous.comp hi.continuous_fourierInv).aestronglyMeasurable
    hi.continuous_fourierInv.aestronglyMeasurable
    (.of_forall fun x ↦ hnorm (𝓕⁻ (fun ξ ↦ m (-ξ) * 𝓕 (f : V → ℂ) ξ) x))
  have hright := eLpNorm_congr_norm_ae (μ := (volume : Measure V)) (p := q)
    g.continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ hnorm (f x))
  simp only [Function.comp_def] at hleft
  rw [hleft] at hb
  simpa only [g, SchwartzMap.postcompCLM_apply, hright] using hb

end TauCeti
