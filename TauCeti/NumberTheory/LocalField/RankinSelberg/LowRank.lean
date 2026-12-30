/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.UpperUnitriangularQuotient
public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.NumberTheory.LocalField.TateZeta.Basic

/-!
# The local Rankin–Selberg integrals of `GL₂ × GL₁` and `GL₁ × GL₁`

Let `F` be a local field. The upper-unitriangular subgroup of `GL₁(F) = Fˣ` is trivial, so
`N \ GL₁(F)` is `Fˣ` (`TauCeti.unitsEquivUpperUnitriangularQuotient`), and the local
Rankin–Selberg integrals with a factor `GL₁` are integrals over `Fˣ`.

* For `GL₂ × GL₁`, a function `W` on `GL₂(F)` and a quasi-character `χ` of `Fˣ`, the integral is
  `∫_{Fˣ} W(diag(a, 1)) χ(a) |a| ^ (s - 1/2) dˣa`, times the mass of the one-point space of `0 × 1`
  matrices, which is `1` in the usual normalization. This is the local integral of the Hecke and
  Jacquet–Langlands theory (`TauCeti.RankinSelberg.unequalRankIntegral_eq_integral_units`).
* For `GL₁ × GL₁` and quasi-characters `χ₁`, `χ₂`, it is Tate's local zeta integral of `χ₁ χ₂` and
  `Φ` (`TauCeti.RankinSelberg.equalRankIntegral_eq_localZetaIntegral`).

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory*, §2.4.
-/

public section
noncomputable section

open Matrix GeneralLinearGroup MeasureTheory Measure

open scoped NNReal

namespace TauCeti.RankinSelberg

/-- **The integral of `GL₂ × GL₁`** is
`∫_{Fˣ} W(diag(a, 1)) χ(a) |a| ^ (s - 1/2) dν(a)`, times the mass of the space of `0 × 1` matrices,
which is a point. -/
theorem unequalRankIntegral_eq_integral_units {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace Fˣ]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)] (ν : Measure Fˣ)
    (h : 1 + 0 < 2) [MeasurableSpace (Matrix (Fin 0) (Fin 1) F)]
    (μ : Measure (Matrix (Fin 0) (Fin 1) F)) (W : GL (Fin 2) F → ℂ) (χ : Fˣ → ℂ) (s : ℂ) :
    unequalRankIntegral h (ν.map (unitsEquivUpperUnitriangularQuotient F)) μ W
        (fun g ↦ χ (GeneralLinearGroup.det g)) s =
      μ.real Set.univ * ∫ a : Fˣ, W (GeneralLinearGroup.diagonal ![a, 1]) * χ a *
        ((distribHaarChar F a : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν := by
  have hdiag (a : Fˣ) : stabilizeGL F ((Nat.le_add_right 1 0).trans h.le)
      ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm a) =
        GeneralLinearGroup.diagonal ![a, 1] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [coe_stabilizeGL_apply]
  rw [unequalRankIntegral_index_zero, integral_map_equiv]
  simp only [out_unitsEquivUpperUnitriangularQuotient, hdiag, absDet_apply,
    GeneralLinearGroup.det_uniqueContinuousMulEquiv_symm_apply]
  norm_num

/-- **The integral of `GL₁ × GL₁` is Tate's local zeta integral**: for quasi-characters `χ₁` and
`χ₂` of `Fˣ`, a function `Φ` on `F` and the normalized absolute value `a` of `F`, it is
`∫_{Fˣ} Φ(x) (χ₁ χ₂)(x) a(x) ^ s dν(x)`. -/
theorem equalRankIntegral_eq_localZetaIntegral {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace Fˣ]
    [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)] (ν : Measure Fˣ)
    {a : F → ℝ}
    (ha : ∀ x : Fˣ, a x = distribHaarChar F x) (χ₁ χ₂ : Fˣ →ₜ* ℂˣ) (Φ : (Fin 1 → F) → ℂ) (s : ℂ) :
    equalRankIntegral (ν.map (unitsEquivUpperUnitriangularQuotient F))
        (fun g ↦ χ₁ (GeneralLinearGroup.det g)) (fun g ↦ χ₂ (GeneralLinearGroup.det g)) Φ s =
      TateZeta.localZetaIntegral ν a (χ₁ * χ₂) (fun x ↦ Φ fun _ ↦ x) s := by
  rw [equalRankIntegral_def, integral_map_equiv, TateZeta.localZetaIntegral_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hrow : (((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm x : GL (Fin 1) F) :
      Matrix (Fin 1) (Fin 1) F).row (Fin.last 0) = fun _ ↦ (x : F) := by
    funext i
    rw [GeneralLinearGroup.coe_uniqueContinuousMulEquiv_symm_apply, Matrix.row_apply,
      Matrix.of_apply]
  dsimp only
  rw [equalRankIntegrand_def, absDet_apply, out_unitsEquivUpperUnitriangularQuotient,
    GeneralLinearGroup.det_uniqueContinuousMulEquiv_symm_apply (m := Fin 1),
    hrow, ha, mul_apply, Units.val_mul]
  ring

end TauCeti.RankinSelberg
