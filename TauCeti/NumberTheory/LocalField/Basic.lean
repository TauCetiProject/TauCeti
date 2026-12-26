/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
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

* `TauCeti.IsLocalField.of_isNonarchimedeanLocalField`, `TauCeti.IsLocalField.real`,
  `TauCeti.IsLocalField.complex`, `TauCeti.IsLocalField.of_ringEquiv_real`,
  `TauCeti.IsLocalField.of_ringEquiv_complex`: constructors for local fields.
* `TauCeti.IsLocalField.finiteExtension`: a finite extension of a local field is a local field.
* `TauCeti.natCard_absoluteGaloisGroup_of_ringEquiv_real`: `#G_K = 2` when `K ≃+* ℝ`.
* `TauCeti.subsingleton_absoluteGaloisGroup_of_ringEquiv_complex`: `G_K` is trivial when `K ≃+* ℂ`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5, p. 19 (for nonarchimedean local fields, extended here to `ℝ` and `ℂ`).
-/

public section

namespace TauCeti

/-- `K` is a **local field**: a nonarchimedean local field for some valuative relation and
compatible topology (a complete discretely valued field with finite residue field), or a field
isomorphic to `ℝ` or to `ℂ`. -/
@[expose] def IsLocalField (K : Type*) [Field K] : Prop :=
  (∃ (_ : ValuativeRel K) (_ : TopologicalSpace K), IsNonarchimedeanLocalField K) ∨
    Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ)

namespace IsLocalField

/-- Every nonarchimedean local field is a local field. -/
theorem of_isNonarchimedeanLocalField (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsLocalField K :=
  Or.inl ⟨inferInstance, inferInstance, inferInstance⟩

/-- `ℝ` is a local field. -/
theorem real : IsLocalField ℝ :=
  Or.inr (Or.inl ⟨RingEquiv.refl ℝ⟩)

/-- `ℂ` is a local field. -/
theorem complex : IsLocalField ℂ :=
  Or.inr (Or.inr ⟨RingEquiv.refl ℂ⟩)

/-- Every field isomorphic to `ℝ` is a local field. -/
theorem of_ringEquiv_real {K : Type*} [Field K] (e : K ≃+* ℝ) : IsLocalField K :=
  Or.inr (Or.inl ⟨e⟩)

/-- Every field isomorphic to `ℂ` is a local field. -/
theorem of_ringEquiv_complex {K : Type*} [Field K] (e : K ≃+* ℂ) : IsLocalField K :=
  Or.inr (Or.inr ⟨e⟩)

/-- **A finite extension of a local field is a local field.** In the nonarchimedean case this is
`TauCeti.finiteExtension_isNonarchimedeanLocalField`; a finite extension of a field isomorphic to
`ℝ` is isomorphic to `ℝ` or `ℂ`, and a finite extension of a field isomorphic to `ℂ` is
isomorphic to `ℂ`. -/
theorem finiteExtension {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hK : IsLocalField K) : IsLocalField L := by
  rcases hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact Or.inl ⟨_, _, finiteExtension_isNonarchimedeanLocalField K L⟩
  · let : Algebra ℝ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have hrank : Module.finrank ℝ L = Module.finrank K L :=
      Algebra.finrank_eq_of_equiv_equiv e.symm (RingEquiv.refl L) rfl
    have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
    rcases Real.nonempty_algEquiv_or L with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inr (Or.inl ⟨φ.toRingEquiv⟩)
    · exact Or.inr (Or.inr ⟨φ.toRingEquiv⟩)
  · let : Algebra ℂ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have hrank : Module.finrank ℂ L = Module.finrank K L :=
      Algebra.finrank_eq_of_equiv_equiv e.symm (RingEquiv.refl L) rfl
    have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
    exact Or.inr (Or.inr ⟨(RingEquiv.ofBijective (algebraMap ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))).symm⟩)

end IsLocalField

/-- The absolute Galois group of a field isomorphic to `ℝ` has order two. -/
theorem natCard_absoluteGaloisGroup_of_ringEquiv_real {K : Type*} [Field K] (e : K ≃+* ℝ) :
    Nat.card (AbsoluteGaloisGroup K) = 2 := by
  rw [Nat.card_congr e.absoluteGaloisGroupCongr.symm.toEquiv, natCard_absoluteGaloisGroup_real]

/-- The absolute Galois group of a field isomorphic to `ℂ` is trivial. -/
theorem subsingleton_absoluteGaloisGroup_of_ringEquiv_complex {K : Type*} [Field K]
    (e : K ≃+* ℂ) : Subsingleton (AbsoluteGaloisGroup K) :=
  e.absoluteGaloisGroupCongr.symm.toEquiv.subsingleton

end TauCeti
