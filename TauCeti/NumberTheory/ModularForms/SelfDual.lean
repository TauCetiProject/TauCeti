/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Conjugate
public import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Self-duality of modular forms

A form fixed by reflection and complex conjugation is self-dual. The equality is one of
functions on the upper half-plane, so it makes sense even when reflection changes the group.
At any positive strict period, this is equivalent to the Fourier expansion being defined
over the reals.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin developed the reflection definition and the real Fourier
coefficient criterion in [AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
Their Tau Ceti version treats every positive strict period.
-/

public section

open UpperHalfPlane TauCeti Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped ModularForm MatrixGroups Pointwise

namespace ModularFormClass

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
variable {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]

/-- A form is self-dual if its translate by the reflection agrees with it as a function. -/
def IsSelfDual (f : F) : Prop := ⇑(ModularForm.translate f J) = ⇑f

/-- Self-duality is equality with the translated form as functions on the upper half-plane. -/
theorem isSelfDual_iff_translate_eq (f : F) :
    IsSelfDual f ↔ ⇑(ModularForm.translate f J) = ⇑f := Iff.rfl

/-- When reflection preserves the level, self-duality is equality with the conjugate form. -/
theorem isSelfDual_iff_conj_eq (hJ : Γ ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : F) :
    IsSelfDual f ↔ ModularForm.conj hJ (f : ModularForm Γ k) = (f : ModularForm Γ k) := by
  rw [isSelfDual_iff_translate_eq, ModularForm.coe_translate,
    ← DFunLike.coe_fn_eq (F := ModularForm Γ k), ModularForm.coe_conj]
  -- Bundling a member of a modular form class preserves its underlying function.
  rfl

/-- Restricting to a subgroup preserves and reflects self-duality. -/
@[simp] theorem isSelfDual_restrict_iff (h : Γ' ≤ Γ) (f : ModularForm Γ k) :
    IsSelfDual (ModularForm.restrict h f) ↔ IsSelfDual f := by
  simp only [isSelfDual_iff_translate_eq, ModularForm.coe_translate, ModularForm.coe_restrict]

/-- Self-duality is equivalent to the reality of all coefficients at a positive strict period. -/
theorem isSelfDual_iff_forall_im_coeff_eq_zero (f : F) {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) :
    IsSelfDual f ↔ ∀ n : ℕ, ((qExpansion h f).coeff n).im = 0 := by
  rw [isSelfDual_iff_translate_eq, ModularForm.coe_translate]
  have hq := qExpansion_slash_J f hh hΓ
  constructor
  · intro hf n
    rw [hf] at hq
    exact Complex.conj_eq_iff_im.mp <| by
      simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hq.symm
  · intro hr
    rw [← ModularForm.coe_translate] at hq
    rw [← ModularForm.coe_translate]
    apply coe_eq_of_qExpansion_eq hh (mem_strictPeriods_conjAct_inv_J hΓ) hΓ
    rw [hq]
    ext n
    exact (PowerSeries.coeff_map ..).trans (Complex.conj_eq_iff_im.mpr (hr n))

/-- A self-dual form is precisely one whose expansion comes from a real power series. -/
theorem isSelfDual_iff_qExpansion_mem_range (f : F) {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) :
    IsSelfDual f ↔ qExpansion h f ∈ (PowerSeries.map Complex.ofRealHom).range := by
  rw [isSelfDual_iff_forall_im_coeff_eq_zero f hh hΓ, PowerSeries.mem_map_range]
  apply forall_congr'
  intro n
  constructor
  · intro hn
    exact ⟨((qExpansion h f).coeff n).re, Complex.ext (by simp) (by simpa using hn.symm)⟩
  · rintro ⟨r, hr⟩
    simp [← hr]

/-- The nebentypus of a nonzero self-dual form is equal to its inverse. -/
theorem IsSelfDual.inv_char {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : IsSelfDual f) (hχ : f ∈ modFormCharSpace k χ) (hne : f ≠ 0) : χ⁻¹ = χ := by
  have he : ModularForm.conj (Gamma1_map_le_conjAct_inv_J N) f = f :=
    (isSelfDual_iff_conj_eq (Gamma1_map_le_conjAct_inv_J N) f).mp hf
  exact eq_of_mem_modFormCharSpace_of_ne_zero (he ▸ ModularForm.conj_mem_modFormCharSpace hχ) hχ hne

end ModularFormClass
