/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic

/-!
# Local fields

A field `K` is a **local field** (`TauCeti.IsLocalField K`) if it admits a valuative relation and
compatible topology making it a nonarchimedean local field (a complete discretely valued field with
finite residue field), or if it is isomorphic to `ℝ` or to `ℂ`.

Every finite extension of a local field is again a local field
(`TauCeti.IsLocalField.finiteExtension`): in the nonarchimedean case by
`TauCeti.finiteExtension_isNonarchimedeanLocalField`, over `ℝ` because every finite extension is
isomorphic to `ℝ` or `ℂ`, and over `ℂ` because `ℂ` is algebraically closed. For the archimedean
cases, the absolute Galois group has order two (`K ≃+* ℝ`) or is trivial (`K ≃+* ℂ`).

## Main definitions

* `TauCeti.IsLocalField`: nonarchimedean local fields, together with fields isomorphic to `ℝ` or
  to `ℂ`.

## Main results

* `TauCeti.isLocalField_iff`: characterization of `IsLocalField K` by its three cases.
* `TauCeti.IsLocalField.of_isNonarchimedeanLocalField`, `TauCeti.IsLocalField.real`,
  `TauCeti.IsLocalField.complex`, `RingEquiv.isLocalField_of_real`,
  `RingEquiv.isLocalField_of_complex`: constructors for local fields.
* `TauCeti.IsLocalField.finiteExtension`: a finite extension of a local field is a local field.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5, p. 19 (for nonarchimedean local fields, extended here to `ℝ` and `ℂ`).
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

namespace IsLocalField

/-- Every nonarchimedean local field is a local field. -/
theorem of_isNonarchimedeanLocalField (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsLocalField K :=
  (isLocalField_iff K).2 (Or.inl ⟨inferInstance, inferInstance, inferInstance⟩)

/-- `ℝ` is a local field. -/
theorem real : IsLocalField ℝ :=
  (isLocalField_iff ℝ).2 (Or.inr (Or.inl ⟨RingEquiv.refl ℝ⟩))

/-- `ℂ` is a local field. -/
theorem complex : IsLocalField ℂ :=
  (isLocalField_iff ℂ).2 (Or.inr (Or.inr ⟨RingEquiv.refl ℂ⟩))

/-- **A finite extension of a local field is a local field.** In the nonarchimedean case this is
`TauCeti.finiteExtension_isNonarchimedeanLocalField`; a finite extension of a field isomorphic to
`ℝ` is isomorphic to `ℝ` or `ℂ`, and a finite extension of a field isomorphic to `ℂ` is
isomorphic to `ℂ`. -/
theorem finiteExtension {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hK : IsLocalField K) : IsLocalField L := by
  rw [isLocalField_iff]
  rcases (isLocalField_iff K).1 hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact Or.inl ⟨_, _, finiteExtension_isNonarchimedeanLocalField K L⟩
  · let : Algebra ℝ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℝ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    rcases Real.nonempty_algEquiv_or L with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inr (Or.inl ⟨φ.toRingEquiv⟩)
    · exact Or.inr (Or.inr ⟨φ.toRingEquiv⟩)
  · let : Algebra ℂ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℂ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    exact Or.inr (Or.inr ⟨(RingEquiv.ofBijective (algebraMap ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))).symm⟩)

end IsLocalField

end TauCeti

namespace RingEquiv

/-- Every field isomorphic to `ℝ` is a local field. -/
theorem isLocalField_of_real {K : Type*} [Field K] (e : K ≃+* ℝ) : TauCeti.IsLocalField K :=
  (TauCeti.isLocalField_iff K).2 (Or.inr (Or.inl ⟨e⟩))

/-- Every field isomorphic to `ℂ` is a local field. -/
theorem isLocalField_of_complex {K : Type*} [Field K] (e : K ≃+* ℂ) : TauCeti.IsLocalField K :=
  (TauCeti.isLocalField_iff K).2 (Or.inr (Or.inr ⟨e⟩))

end RingEquiv
