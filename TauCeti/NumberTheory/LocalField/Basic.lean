/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LocalField.Basic

/-!
# Local fields

A field `K` is a **local field** (`TauCeti.IsLocalField K`) if it admits a valuative relation and
compatible topology making it a nonarchimedean local field (a complete discretely valued field with
finite residue field), or if it is isomorphic to `ℝ` or to `ℂ`.

Every finite extension of a local field is again a local field
(`TauCeti.finiteExtension_isLocalField` in
`TauCeti.NumberTheory.LocalField.FiniteExtension.IsLocalField`). For the archimedean cases, the
absolute Galois group has order two (`K ≃+* ℝ`) or is trivial (`K ≃+* ℂ`).

## Main definitions

* `TauCeti.IsLocalField`: nonarchimedean local fields, together with fields isomorphic to `ℝ` or
  to `ℂ`.

## Main results

* `TauCeti.isLocalField_iff`: characterization of `IsLocalField K` by its three cases.
* `TauCeti.IsLocalField.of_isNonarchimedeanLocalField`, `TauCeti.IsLocalField.real`,
  `TauCeti.IsLocalField.complex`, `RingEquiv.isLocalField_of_real`,
  `RingEquiv.isLocalField_of_complex`: constructors for local fields.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5 (arXiv:1904.06512v2, §5, p. 19; for nonarchimedean local fields, extended here to
  `ℝ` and `ℂ`).
-/

public section

namespace TauCeti

/-- `K` is a **local field**: a nonarchimedean local field for some valuative relation and
compatible topology (a complete discretely valued field with finite residue field), or a field
isomorphic to `ℝ` or to `ℂ`. -/
def IsLocalField (K : Type*) [Field K] : Prop :=
  (∃ (_ : ValuativeRel K) (_ : TopologicalSpace K), IsNonarchimedeanLocalField K) ∨
    Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ)

/-- A field is a local field if and only if it admits a nonarchimedean local field structure or is
isomorphic to `ℝ` or to `ℂ`. -/
theorem isLocalField_iff (K : Type*) [Field K] :
    IsLocalField K ↔
      (∃ (_ : ValuativeRel K) (_ : TopologicalSpace K), IsNonarchimedeanLocalField K) ∨
        Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ) :=
  Iff.rfl

end TauCeti

namespace RingEquiv

/-- Every field isomorphic to `ℝ` is a local field. -/
theorem isLocalField_of_real {K : Type*} [Field K] (e : K ≃+* ℝ) : TauCeti.IsLocalField K :=
  (TauCeti.isLocalField_iff K).2 (Or.inr (Or.inl ⟨e⟩))

/-- Every field isomorphic to `ℂ` is a local field. -/
theorem isLocalField_of_complex {K : Type*} [Field K] (e : K ≃+* ℂ) : TauCeti.IsLocalField K :=
  (TauCeti.isLocalField_iff K).2 (Or.inr (Or.inr ⟨e⟩))

end RingEquiv

namespace TauCeti

namespace IsLocalField

/-- Every nonarchimedean local field is a local field. -/
theorem of_isNonarchimedeanLocalField (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsLocalField K :=
  (isLocalField_iff K).2 (Or.inl ⟨inferInstance, inferInstance, inferInstance⟩)

/-- `ℝ` is a local field. -/
theorem real : IsLocalField ℝ :=
  (RingEquiv.refl ℝ).isLocalField_of_real

/-- `ℂ` is a local field. -/
theorem complex : IsLocalField ℂ :=
  (RingEquiv.refl ℂ).isLocalField_of_complex

end IsLocalField

end TauCeti
