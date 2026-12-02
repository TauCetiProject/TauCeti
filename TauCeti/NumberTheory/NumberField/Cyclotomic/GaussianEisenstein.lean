/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Gaussian and Eisenstein number fields

`GaussianField` and `EisensteinField` are the fourth and third cyclotomic fields over `ℚ`.
Their complex embeddings `gaussianEmbedding` and `eisensteinEmbedding` are chosen via
`IsAlgClosed.lift`. The integral roots `gaussianI` and `eisensteinOmega` come from
`IsCyclotomicExtension.zeta_spec` and satisfy `gaussianI_sq` and
`eisensteinOmega_sq_add_eisensteinOmega_add_one`.
-/

public section

open NumberField

namespace TauCeti

/-- The Gaussian field `ℚ(i)`, modeled as the fourth cyclotomic field over `ℚ`. -/
abbrev GaussianField := CyclotomicField 4 ℚ

/-- The order-four cyclotomic structure on `GaussianField`, which instance search does not
find through `CyclotomicField.isCyclotomicExtension`. -/
instance : IsCyclotomicExtension {4} ℚ GaussianField :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- The chosen complex embedding of `GaussianField` given by `IsAlgClosed.lift`. -/
noncomputable def gaussianEmbedding : GaussianField →+* ℂ :=
  (IsAlgClosed.lift : GaussianField →ₐ[ℚ] ℂ).toRingHom

/-- Evaluating `gaussianEmbedding` uses the chosen `ℚ`-algebra homomorphism. -/
@[simp] theorem gaussianEmbedding_apply (x : GaussianField) :
    gaussianEmbedding x = (IsAlgClosed.lift : GaussianField →ₐ[ℚ] ℂ) x := by
  rw [gaussianEmbedding, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The chosen primitive fourth root of unity in the ring of integers of `GaussianField`. -/
noncomputable def gaussianI : 𝓞 GaussianField :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger

/-- The chosen integral root `gaussianI` is the ring-of-integers lift of the cyclotomic root. -/
theorem gaussianI_eq :
    gaussianI = (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger := by
  rw [gaussianI]

/-- The Gaussian integer `gaussianI` squares to `-1`. -/
@[simp] theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  rw [gaussianI_eq]
  exact (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger_isPrimitiveRoot.sq_eq_neg_one

/-- The Eisenstein field `ℚ(ω)`, modeled as the third cyclotomic field over `ℚ`. -/
abbrev EisensteinField := CyclotomicField 3 ℚ

/-- The order-three cyclotomic structure on `EisensteinField`, which instance search does not
find through `CyclotomicField.isCyclotomicExtension`. -/
instance : IsCyclotomicExtension {3} ℚ EisensteinField :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The chosen complex embedding of `EisensteinField` given by `IsAlgClosed.lift`. -/
noncomputable def eisensteinEmbedding : EisensteinField →+* ℂ :=
  (IsAlgClosed.lift : EisensteinField →ₐ[ℚ] ℂ).toRingHom

/-- Evaluating `eisensteinEmbedding` uses the chosen `ℚ`-algebra homomorphism. -/
@[simp] theorem eisensteinEmbedding_apply (x : EisensteinField) :
    eisensteinEmbedding x = (IsAlgClosed.lift : EisensteinField →ₐ[ℚ] ℂ) x := by
  rw [eisensteinEmbedding, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The chosen primitive third root of unity in the ring of integers of `EisensteinField`. -/
noncomputable def eisensteinOmega : 𝓞 EisensteinField :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger

/-- The root `eisensteinOmega` is the ring-of-integers lift of the chosen cyclotomic root. -/
theorem eisensteinOmega_eq :
    eisensteinOmega = (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger := by
  rw [eisensteinOmega]

/-- The Eisenstein integer `eisensteinOmega` is a root of `X ^ 2 + X + 1`. -/
@[simp] theorem eisensteinOmega_sq_add_eisensteinOmega_add_one :
    eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := calc
  _ = 1 + eisensteinOmega + eisensteinOmega ^ 2 := by ac_rfl
  _ = 0 := by
    rw [eisensteinOmega_eq]
    exact
      (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger_isPrimitiveRoot.one_add_add_sq

end TauCeti
