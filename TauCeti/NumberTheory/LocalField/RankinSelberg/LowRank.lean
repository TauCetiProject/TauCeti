/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.NumberTheory.LocalField.TateZeta.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Unique

/-!
# The local Rankin–Selberg integrals of `GL₂ × GL₁` and `GL₁ × GL₁`

Let `F` be a local field. The upper-unitriangular subgroup of `GL₁(F) = Fˣ` is trivial, so
`N \ GL₁(F)` is `Fˣ` (`TauCeti.RankinSelberg.unitsEquivUnipotentQuotient`), and the local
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

variable {F : Type*} [Field F]

/-- The representative of a coset of the trivial group `N ⊆ GL₁(F)` is its only element. -/
@[simp]
theorem out_mk_fin_one (g : GL (Fin 1) F) :
    (Quotient.mk _ g : UnipotentQuotient (Fin 1) F).out = g := by
  obtain ⟨u, hu⟩ := TauCeti.MulAction.exists_smul_out_eq
    (G := upperUnitriangularGroup (Fin 1) F) (y := g) rfl
  have hu₁ : u = 1 := UpperUnitriangularGroup.ext fun i j hij ↦ absurd hij (by omega)
  rwa [hu₁, one_smul] at hu

variable [TopologicalSpace F] [MeasurableSpace F] [BorelSpace Fˣ]
  [MeasurableSpace (GL (Fin 1) F)] [BorelSpace (GL (Fin 1) F)]

private theorem measurable_uniqueContinuousMulEquiv_out :
    Measurable fun q : UnipotentQuotient (Fin 1) F ↦
      GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F q.out :=
  measurable_from_quotient.2 <| by
    simpa only [Function.comp_def, Quotient.mk''_eq_mk, out_mk_fin_one] using
      (map_continuous (GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F)).measurable

variable (F) in
/-- The identification of `Fˣ` with `N \ GL₁(F)`, sending `a` to the coset of the `1 × 1` matrix
`a`. -/
def unitsEquivUnipotentQuotient : Fˣ ≃ᵐ UnipotentQuotient (Fin 1) F where
  toFun a := Quotient.mk _ ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm a)
  invFun q := GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F q.out
  left_inv a := by simp only [out_mk_fin_one, ContinuousMulEquiv.apply_symm_apply]
  right_inv q := by simp only [ContinuousMulEquiv.symm_apply_apply, Quotient.out_eq]
  measurable_toFun := measurable_quotient_mk''.comp (map_continuous _).measurable
  measurable_invFun := measurable_uniqueContinuousMulEquiv_out

/-- The coset of the `1 × 1` matrix `a`. -/
@[simp]
theorem unitsEquivUnipotentQuotient_apply (a : Fˣ) :
    unitsEquivUnipotentQuotient F a =
      Quotient.mk _ ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm a) :=
  (rfl)

/-- The inverse sends a coset to the entry of its only element. -/
@[simp]
theorem unitsEquivUnipotentQuotient_symm_apply (q : UnipotentQuotient (Fin 1) F) :
    (unitsEquivUnipotentQuotient F).symm q =
      GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F q.out :=
  (rfl)

theorem out_unitsEquivUnipotentQuotient (a : Fˣ) :
    (unitsEquivUnipotentQuotient F a).out =
      (GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm a :=
  out_mk_fin_one _

variable [IsTopologicalRing F] [LocallyCompactSpace F] (ν : Measure Fˣ)

/-- **The integral of `GL₂ × GL₁`** is
`∫_{Fˣ} W(diag(a, 1)) χ(a) |a| ^ (s - 1/2) dν(a)`, times the mass of the space of `0 × 1` matrices,
which is a point. -/
theorem unequalRankIntegral_eq_integral_units (h : 1 + 0 < 2)
    [MeasurableSpace (Matrix (Fin 0) (Fin 1) F)]
    (μ : Measure (Matrix (Fin 0) (Fin 1) F)) (W : GL (Fin 2) F → ℂ) (χ : Fˣ → ℂ) (s : ℂ) :
    unequalRankIntegral h (ν.map (unitsEquivUnipotentQuotient F)) μ W
        (fun g ↦ χ (GeneralLinearGroup.det g)) s =
      μ.real Set.univ * ∫ a : Fˣ, W (GeneralLinearGroup.diagonal ![a, 1]) * χ a *
        ((distribHaarChar F a : ℝ) : ℂ) ^ (s - 1 / 2) ∂ν := by
  have hdiag (a : Fˣ) : stabilizeGL F ((Nat.le_add_right 1 0).trans h.le)
      ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) F).symm a) =
        GeneralLinearGroup.diagonal ![a, 1] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [coe_stabilizeGL_apply]
  rw [unequalRankIntegral_index_zero, integral_map_equiv]
  simp only [out_unitsEquivUnipotentQuotient, hdiag, absDet_apply,
    GeneralLinearGroup.det_uniqueContinuousMulEquiv_symm_apply]
  norm_num

/-- **The integral of `GL₁ × GL₁` is Tate's local zeta integral**: for quasi-characters `χ₁` and
`χ₂` of `Fˣ`, a function `Φ` on `F` and the normalized absolute value `a` of `F`, it is
`∫_{Fˣ} Φ(x) (χ₁ χ₂)(x) a(x) ^ s dν(x)`. -/
theorem equalRankIntegral_eq_localZetaIntegral {a : F → ℝ}
    (ha : ∀ x : Fˣ, a x = distribHaarChar F x) (χ₁ χ₂ : Fˣ →ₜ* ℂˣ) (Φ : (Fin 1 → F) → ℂ) (s : ℂ) :
    equalRankIntegral (ν.map (unitsEquivUnipotentQuotient F))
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
  rw [equalRankIntegrand_def, absDet_apply, out_unitsEquivUnipotentQuotient,
    GeneralLinearGroup.det_uniqueContinuousMulEquiv_symm_apply (m := Fin 1),
    hrow, ha, mul_apply, Units.val_mul]
  ring

end TauCeti.RankinSelberg
