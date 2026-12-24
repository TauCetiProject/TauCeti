/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart

/-!
# The Serre derivative on full-group weak forms

This file bundles the native scalar Serre derivative as a changing-weight complex-linear map from
full-group weak forms of integral weight `k` to full-group weak forms of weight `k + 2`.

This is the scalar full-group interface required by
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, §1.3: the Serre derivative
preserves finite principal parts and hence defines the bundled weak-form map used there. The proof
uses the native bounded-form Serre derivative after clearing the principal part by a power of the
discriminant.
-/

public section

open Complex Real
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.ModularForm.WeakSerre

noncomputable section

open Derivative

/-- The Serre derivative of a natural-number power of the discriminant is zero. -/
theorem serreDerivative_discriminant_pow (n : ℕ) :
    serreDerivative (12 * n : ℂ) (ModularForm.discriminant ^ n) = 0 := by
  induction n with
  | zero =>
      ext z
      simp [serreDerivative, normalizedDerivOfComplex]
  | succ n ih =>
      rw [pow_succ]
      convert serreDerivative_mul (12 * n : ℂ) 12
        (F := ModularForm.discriminant ^ n) (G := ModularForm.discriminant)
          (CuspForm.discriminant.holo'.pow n) CuspForm.discriminant.holo' using 1
      · push_cast
        ring_nf
      · rw [ih, ModularForm.serreDerivative_discriminant]
        simp

/-- The scalar Serre derivative preserves full-group weak forms, increasing the weight by two. -/
theorem isWeakForm_serreDerivative {k : ℤ} {f : UpperHalfPlane → ℂ}
    (hf : TauCeti.IsWeakForm ⊤ k f) :
    TauCeti.IsWeakForm ⊤ (k + 2) (serreDerivative (k : ℂ) f) := by
  have hfMD := hf.mdifferentiable
  rw [TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow] at hf ⊢
  obtain ⟨m, F, hF⟩ := hf
  have hΓ : Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ)
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤
      (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range :=
    Subgroup.map_le_range _ _
  let dF := serreDerivativeMF (k + 12 * (m : ℤ)) F hΓ
  let dF' : ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) ⊤)
      (k + 2 + 12 * (m : ℤ)) :=
    ModularForm.mcast (by ring) dF
  have hdF : (dF : UpperHalfPlane → ℂ) =
      serreDerivative (k : ℂ) f * ModularForm.discriminant ^ m := by
    change serreDerivative ((k + 12 * (m : ℤ) : ℤ) : ℂ) (F : UpperHalfPlane → ℂ) = _
    rw [hF]
    rw [show ((k + 12 * (m : ℤ) : ℤ) : ℂ) = (k : ℂ) + 12 * m by push_cast; ring]
    change serreDerivative ((k : ℂ) + 12 * m)
        (f * (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) =
      serreDerivative (k : ℂ) f *
        (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m
    have hΔ : serreDerivative (12 * m : ℂ)
        ((CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) = 0 := by
      simpa only [CuspForm.coe_discriminant] using serreDerivative_discriminant_pow m
    calc
      _ = serreDerivative (k : ℂ) f *
            (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m +
          f * serreDerivative (12 * m : ℂ)
            ((CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) :=
        serreDerivative_mul (F := f)
          (G := (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m)
          (k : ℂ) (12 * m : ℂ) hfMD (CuspForm.discriminant.holo'.pow m)
      _ = _ := by rw [hΔ]; simp
  exact ⟨m, dF', hdF⟩

/-- The native Serre derivative as the changing-weight complex-linear map on weak forms. -/
@[expose] noncomputable def serreDerivativeLinearMap (k : ℤ) :
    weakFormCarrier ⊤ k →ₗ[ℂ] weakFormCarrier ⊤ (k + 2) where
  toFun f := ⟨serreDerivative (k : ℂ) f,
    (TauCeti.mem_weakFormCarrier_iff ⊤ (k + 2) _).mpr <|
      isWeakForm_serreDerivative <|
        (TauCeti.mem_weakFormCarrier_iff ⊤ k f).mp f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact serreDerivative_add (k : ℂ)
      ((TauCeti.mem_weakFormCarrier_iff ⊤ k f).mp f.property).mdifferentiable
      ((TauCeti.mem_weakFormCarrier_iff ⊤ k g).mp g.property).mdifferentiable
  map_smul' c f := by
    apply Subtype.ext
    exact serreDerivative_smul (k : ℂ) c
      ((TauCeti.mem_weakFormCarrier_iff ⊤ k f).mp f.property).mdifferentiable

@[simp]
theorem serreDerivativeLinearMap_apply (k : ℤ) (f : weakFormCarrier ⊤ k) :
    serreDerivativeLinearMap k f = serreDerivative (k : ℂ) f := rfl

end

end TauCeti.ModularForm.WeakSerre
