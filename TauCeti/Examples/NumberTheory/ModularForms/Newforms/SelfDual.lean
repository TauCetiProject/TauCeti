/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

/-!
# Checks for self-dual newforms

* `Δ` is self-dual: its nebentypus is trivial, and its coefficients `1` and `-24` are fixed by
  complex conjugation. A newform with a coefficient `i` is not self-dual, as `conj i = -i ≠ i`.
* A newform whose nebentypus takes the value `i` at a unit `u` is not self-dual: self-duality
  would give `χ = χ⁻¹`, hence `i = i⁻¹ = -i`.
* The zero cusp form has real coefficients, but it is not the cusp form of a newform, since its
  first coefficient is `0 ≠ 1`.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2 TauCeti
open scoped MatrixGroups

namespace TauCeti.Examples.SelfDual

/-- `Δ` is self-dual, with real coefficients `a₁ = 1` and `a₂ = -24`. -/
example : discriminantNewform.IsSelfDual ∧
    (qExpansion 1 discriminantNewform.toCuspForm).coeff 1 = 1 ∧
    (qExpansion 1 discriminantNewform.toCuspForm).coeff 2 = -24 :=
  ⟨Newform.isSelfDual_of_χ_eq_one _ discriminantNewform_χ, Newform.qExpansion_coeff_one _,
    by rw [coe_discriminantNewform, ModularForm.discriminant_qExpansion_coeff_two]⟩

/-- A newform with a coefficient `i` is not self-dual. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) {n : ℕ}
    (h : (qExpansion 1 f.toCuspForm).coeff n = Complex.I) : ¬ f.IsSelfDual := by
  rw [Newform.isSelfDual_iff_forall_im_coeff_eq_zero]
  intro hf
  simpa [h] using hf n

/-- A newform whose nebentypus takes the value `i` is not self-dual. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) {u : (ZMod N)ˣ}
    (hu : ((f.χ u : ℂˣ) : ℂ) = Complex.I) : ¬ f.IsSelfDual := by
  intro hf
  have h := congrArg (fun χ : (ZMod N)ˣ →* ℂˣ ↦ ((χ u : ℂˣ) : ℂ).im) hf.inv_χ
  simp [Units.val_inv_eq_inv_val, hu] at h
  norm_num at h

/-- The zero cusp form has real coefficients but is not the cusp form of a newform. -/
example {N : ℕ} [NeZero N] {k : ℤ} :
    (∀ n, ((qExpansion 1 (0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n).im = 0) ∧
      ∀ f : Newform N k, f.toCuspForm ≠ 0 := by
  refine ⟨fun n ↦ by simp [qExpansion_zero], fun f hf ↦ ?_⟩
  have h₁ := f.qExpansion_coeff_one
  rw [hf, FunLike.coe_zero, qExpansion_zero, map_zero] at h₁
  exact zero_ne_one h₁

end TauCeti.Examples.SelfDual
