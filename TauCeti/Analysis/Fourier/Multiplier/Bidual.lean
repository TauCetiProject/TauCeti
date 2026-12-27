/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Duality
public import TauCeti.Analysis.Fourier.Multiplier.Embedding
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Duality of Fourier multiplier norms

The optimal multiplier norms of an operator-norm Bochner measurable symbol and its reflected
Banach adjoint coincide at conjugate finite exponents. This includes infinite multiplier norms
and requires neither reflexivity nor the Radon–Nikodým property. In particular it identifies
the scalar multiplier norms on a Banach space and its dual, for every scalar symbol.

The full-core adjoint estimate is `eLpNorm_fourierInv_precomp_le`. For the reverse inequality,
the multiplier associated with the second adjoint restricts to the original multiplier on the
canonical bidual images. The bidual inclusions intertwine a symbol with its second adjoint,
and the inclusion of the target is an isometry, so this restriction preserves the bound
(`TauCeti.FourierMultiplierBound.of_comp_eq_linearIsometry_comp`). This restriction also works
independently of duality, at every exponent.

Consequently, if `Y` embeds isometrically into the strong dual of `X`, the scalar multiplier norm
of a symbol on `Y` at the conjugate exponent is at most its norm on `X`
(`LinearIsometry.fourierMultiplierNorm_smul_id_le_of_strongDual`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p q : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- A bound for the pointwise second adjoint of a symbol restricts to the original symbol,
with the same constant, at every exponent. -/
theorem FourierMultiplierBound.of_precomp_precomp
    (h : FourierMultiplierBound (X := StrongDual ℂ (StrongDual ℂ X))
      (Y := StrongDual ℂ (StrongDual ℂ Y)) p
      (fun ξ ↦ (ContinuousLinearMap.precomp ℂ
        (ContinuousLinearMap.precomp ℂ (m ξ) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) :
          StrongDual ℂ (StrongDual ℂ X) →L[ℂ] StrongDual ℂ (StrongDual ℂ Y))) C) :
    FourierMultiplierBound p m C := by
  refine (h.of_comp_eq_linearIsometry_comp (NormedSpace.inclusionInDoubleDual ℂ X)
    (NormedSpace.inclusionInDoubleDualLi ℂ) (.of_forall fun ξ ↦ ?_)).mono ?_
  · ext1 x
    exact precomp_precomp_inclusionInDoubleDual (m ξ) x
  · exact mul_le_of_le_one_right C.coe_nonneg
      (mod_cast NormedSpace.inclusionInDoubleDual_norm_le ℂ X)

/-- The reflected adjoint symbol inherits the same multiplier bound at the conjugate finite
exponent. Operator-norm Bochner measurability suffices without reflexivity. -/
theorem FourierMultiplierBound.precomp [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (h : FourierMultiplierBound p m C) (hm : AEStronglyMeasurable m)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    FourierMultiplierBound q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) C := by
  have ham : AEStronglyMeasurable (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) := by
    simpa only [precompLinearIsometry_apply, Function.comp_def] using
      precompLinearIsometry.continuous.comp_aestronglyMeasurable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have haB : ∀ᵐ ξ,
      ‖(ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)‖ ≤ B := by
    simpa only [norm_precomp] using
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hB
  have hs : IsFourierSymbol volume (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) :=
    isFourierSymbol_iff.mpr
      ⟨⟨B, haB⟩, fun φ ↦ (apply ℂ _ φ).continuous.comp_aestronglyMeasurable ham⟩
  refine ⟨hs, fun ha haq ↦ ?_⟩
  have hb := eLpNorm_fourierInv_precomp_le hp hq hm hB
    (fun _ hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) ha haq
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').mpr ?_, hb⟩
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top haq.eLpNorm_lt_top)

/-- At conjugate finite exponents, a symbol and its reflected Banach adjoint have exactly
the same admissible multiplier constants. -/
theorem fourierMultiplierBound_precomp_iff [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hm : AEStronglyMeasurable m) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    FourierMultiplierBound q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) C ↔
      FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.precomp hm hp hq⟩
  have ham : AEStronglyMeasurable (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) := by
    simpa only [precompLinearIsometry_apply, Function.comp_def] using
      precompLinearIsometry.continuous.comp_aestronglyMeasurable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hd := h.precomp ham hq hp
  simp only [neg_neg] at hd
  exact hd.of_precomp_precomp

/-- The optimal multiplier norm equals that of the reflected Banach adjoint at the conjugate
finite exponent, including when either norm is infinite. -/
theorem fourierMultiplierNorm_precomp [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hm : AEStronglyMeasurable m) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    fourierMultiplierNorm q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) =
        fourierMultiplierNorm p m := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦ (h.precomp hm hp hq).norm_le
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦
      ((fourierMultiplierBound_precomp_iff hm hp hq).mp h).norm_le

/-- A scalar symbol has the same optimal multiplier norm on a complex Banach space at `p`
and on its strong dual at the conjugate finite exponent `q`. No measurability of the symbol is
assumed: without it both norms are infinite on a nonzero space, and both vanish on the zero
space. -/
theorem fourierMultiplierNorm_scalar_dual [q.HolderConjugate p] (s : V → ℂ) (hp : p ≠ ∞)
    (hq : q ≠ ∞) :
    fourierMultiplierNorm q (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) =
      fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  rcases subsingleton_or_nontrivial X with hX | hX
  · -- On the zero space both symbols vanish.
    have h0 : (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) = 0 := Subsingleton.elim _ _
    have h0' : (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) = 0 := by
      ext ξ φ x
      simp [Subsingleton.elim x 0]
    rw [h0, h0', fourierMultiplierNorm_zero, fourierMultiplierNorm_zero]
  by_cases hs : AEStronglyMeasurable s
  · have hm := hs.smul_const (ContinuousLinearMap.id ℂ X)
    have hadj : (fun ξ ↦ (ContinuousLinearMap.precomp ℂ
        (s (-ξ) • ContinuousLinearMap.id ℂ X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) =
        fun ξ ↦ s (-ξ) • ContinuousLinearMap.id ℂ (StrongDual ℂ X) := by
      ext ξ φ x
      simp
    have h := fourierMultiplierNorm_precomp hm hp hq
    rw [hadj] at h
    exact (fourierMultiplierNorm_comp_neg (p := q)
      (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X))).symm.trans h
  -- A finite norm on a nonzero fibre would force `s` to be measurable.
  have hns (h : IsFourierSymbol volume (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ ℂ)) : False :=
    hs (by simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one] using (isFourierSymbol_iff.mp h).2 1)
  have htop : fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) = ∞ := by
    by_contra h
    obtain ⟨C, hC⟩ := fourierMultiplierNorm_ne_top_iff.mp h
    exact hns hC.isFourierSymbol.smul_id
  have htop' : fourierMultiplierNorm q
      (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) = ∞ := by
    by_contra h
    obtain ⟨C, hC⟩ := fourierMultiplierNorm_ne_top_iff.mp h
    exact hns hC.isFourierSymbol.smul_id
  rw [htop, htop']

/-- **Scalar multipliers on a space embedded in a dual.** If `Y` embeds isometrically into the
strong dual of `X`, the scalar Fourier multiplier norm of `s` on `Y` at the conjugate finite
exponent `q` is at most its norm on `X` at `p`. -/
theorem _root_.LinearIsometry.fourierMultiplierNorm_smul_id_le_of_strongDual
    [q.HolderConjugate p] (J : Y →ₗᵢ[ℂ] StrongDual ℂ X) (s : V → ℂ) (hp : p ≠ ∞)
    (hq : q ≠ ∞) :
    fourierMultiplierNorm q (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ Y) ≤
      fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) :=
  (J.fourierMultiplierNorm_smul_id_le s).trans (fourierMultiplierNorm_scalar_dual s hp hq).le

end TauCeti
