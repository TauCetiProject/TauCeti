/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# Restriction to maximal real subfields

An isomorphism of fields restricts to their maximal real subfields. This gives the base
isomorphism when transporting an extension of a totally real field by a CM field.
-/

public section

open NumberField

namespace RingEquiv

variable {K L : Type*} [Field K] [Field L]

/-- The restriction of a field isomorphism to the maximal real subfields. -/
def maximalRealSubfieldCongr (e : K ≃+* L) : maximalRealSubfield K ≃+* maximalRealSubfield L :=
  e.restrict _ _ fun x ↦ by
    rw [← map_maximalRealSubfield e]
    exact (Subfield.map_mem_map (e : K →+* L)).symm

@[simp]
theorem coe_maximalRealSubfieldCongr_apply (e : K ≃+* L) (x : maximalRealSubfield K) :
    (e.maximalRealSubfieldCongr x : L) = e x :=
  (rfl)

@[simp]
theorem maximalRealSubfieldCongr_symm (e : K ≃+* L) :
    e.maximalRealSubfieldCongr.symm = e.symm.maximalRealSubfieldCongr :=
  RingEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem maximalRealSubfieldCongr_refl :
    (RingEquiv.refl K).maximalRealSubfieldCongr = RingEquiv.refl (maximalRealSubfield K) :=
  RingEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem maximalRealSubfieldCongr_trans {M : Type*} [Field M] (e : K ≃+* L) (f : L ≃+* M) :
    (e.trans f).maximalRealSubfieldCongr =
      e.maximalRealSubfieldCongr.trans f.maximalRealSubfieldCongr :=
  RingEquiv.ext fun _ ↦ Subtype.ext rfl

end RingEquiv
