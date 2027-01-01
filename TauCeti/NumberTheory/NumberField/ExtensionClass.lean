/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.ExtensionClass
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport

/-!
# Discriminant and signature of number fields up to isomorphism

Number fields up to `ℚ`-isomorphism are the finite extension classes
`TauCeti.FiniteExtensionClass ℚ`. The signed discriminant `Disc(K)` and the number `r₂` of complex
places are invariant under ring isomorphism (`NumberField.discr_eq_discr_of_ringEquiv` and
`NumberField.InfinitePlace.nrComplexPlaces_eq_of_ringEquiv`), so they descend to classes. The
discriminant of a number field never vanishes and has sign `(-1) ^ r₂`
(`NumberField.sign_discr`), so the classes with negative discriminant are exactly those with `r₂`
odd.

## Main definitions

* `TauCeti.FiniteExtensionClass.discr`: the signed discriminant of a class of number fields.
* `TauCeti.FiniteExtensionClass.nrComplexPlaces`: the number `r₂` of complex places of a class.

## Main results

* `TauCeti.FiniteExtensionClass.induction_on_numberField`: induction over classes of number fields
  with their canonical `ℚ`-algebra structure.
* `TauCeti.FiniteExtensionClass.sign_discr`: `sign Disc(K) = (-1) ^ r₂(K)`, with the consequences
  `TauCeti.FiniteExtensionClass.discr_pos_iff` and `TauCeti.FiniteExtensionClass.discr_neg_iff`.
* `TauCeti.FiniteExtensionClass.nrComplexPlaces_le_finrank_div_two`: `r₂(K) ≤ [K : ℚ] / 2`.
-/

public section

namespace NumberField.InfinitePlace

/-- Isomorphic number fields have the same number of complex places. -/
theorem nrComplexPlaces_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : nrComplexPlaces K = nrComplexPlaces L := by
  classical
  exact Fintype.card_congr <| (equivOfRingEquiv e).subtypeEquiv
    fun w ↦ (isComplex_equivOfRingEquiv_iff _ w).symm

end NumberField.InfinitePlace

namespace TauCeti

open Module NumberField

namespace FiniteExtensionClass

/-- Induction principle for classes of number fields: it suffices to prove a property for the
classes `mk ℚ L` of number fields `L`, with their canonical `ℚ`-algebra structure. -/
@[elab_as_elim]
theorem induction_on_numberField {motive : FiniteExtensionClass ℚ → Prop}
    (c : FiniteExtensionClass ℚ) (h : ∀ (L : Type) [Field L] [NumberField L], motive (mk ℚ L)) :
    motive c :=
  c.induction_on fun L _ _ _ ↦ by
    have := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    obtain rfl : ‹Algebra ℚ L› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have := NumberField.of_module_finite ℚ L
    exact h L

/-- The **signed discriminant** `Disc(K) ∈ ℤ` of a class of number fields. -/
noncomputable def discr (c : FiniteExtensionClass ℚ) : ℤ :=
  c.lift (fun L _ _ _ ↦ haveI := NumberField.of_module_finite ℚ L; NumberField.discr L)
    fun L₁ L₂ _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ L₁
      have := NumberField.of_module_finite ℚ L₂
      exact discr_eq_discr_of_ringEquiv _ e.toRingEquiv

/-- The discriminant of the class of a number field `L` is `Disc(L)`. -/
@[simp]
theorem discr_mk (L : Type*) [Field L] [NumberField L] :
    (mk ℚ L).discr = NumberField.discr L := by
  obtain ⟨M, _, _, _, hM⟩ := exists_mk (mk ℚ L)
  obtain ⟨e⟩ := (mk_eq_mk_iff L M).1 hM
  have := NumberField.of_module_finite ℚ M
  rw [hM, discr, lift_mk, discr_eq_discr_of_ringEquiv _ e.toRingEquiv]

/-- The class of `ℚ` has discriminant `1`. -/
@[simp]
theorem discr_self : (self ℚ).discr = 1 := by
  rw [self_def, discr_mk, discr_rat]

/-- The discriminant of a number field is nonzero. -/
@[simp]
theorem discr_ne_zero (c : FiniteExtensionClass ℚ) : c.discr ≠ 0 := by
  induction c using induction_on_numberField with
  | h L => rw [discr_mk]; exact NumberField.discr_ne_zero L

/-- The number `r₂` of **complex places** of a class of number fields. -/
noncomputable def nrComplexPlaces (c : FiniteExtensionClass ℚ) : ℕ :=
  c.lift (fun L _ _ _ ↦ haveI := NumberField.of_module_finite ℚ L; InfinitePlace.nrComplexPlaces L)
    fun L₁ L₂ _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ L₁
      have := NumberField.of_module_finite ℚ L₂
      exact InfinitePlace.nrComplexPlaces_eq_of_ringEquiv e.toRingEquiv

/-- The number of complex places of the class of a number field `L` is that of `L`. -/
@[simp]
theorem nrComplexPlaces_mk (L : Type*) [Field L] [NumberField L] :
    (mk ℚ L).nrComplexPlaces = InfinitePlace.nrComplexPlaces L := by
  obtain ⟨M, _, _, _, hM⟩ := exists_mk (mk ℚ L)
  obtain ⟨e⟩ := (mk_eq_mk_iff L M).1 hM
  have := NumberField.of_module_finite ℚ M
  rw [hM, nrComplexPlaces, lift_mk, InfinitePlace.nrComplexPlaces_eq_of_ringEquiv e.toRingEquiv]

/-- The class of `ℚ` has no complex place. -/
@[simp]
theorem nrComplexPlaces_self : (self ℚ).nrComplexPlaces = 0 := by
  rw [self_def, nrComplexPlaces_mk]
  exact InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- A number field of degree `n` has at most `n / 2` complex places, since `r₁ + 2 r₂ = n`. -/
theorem nrComplexPlaces_le_finrank_div_two (c : FiniteExtensionClass ℚ) :
    c.nrComplexPlaces ≤ c.finrank / 2 := by
  induction c using induction_on_numberField with
  | h L =>
    rw [nrComplexPlaces_mk, finrank_mk, ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega

/-- **Sign of the discriminant.** `sign Disc(K) = (-1) ^ r₂(K)`. -/
theorem sign_discr (c : FiniteExtensionClass ℚ) : c.discr.sign = (-1) ^ c.nrComplexPlaces := by
  induction c using induction_on_numberField with
  | h L => rw [discr_mk, nrComplexPlaces_mk, NumberField.sign_discr]

/-- A number field has positive discriminant exactly when `r₂` is even. -/
theorem discr_pos_iff (c : FiniteExtensionClass ℚ) : 0 < c.discr ↔ Even c.nrComplexPlaces := by
  rw [← Int.sign_eq_one_iff_pos, sign_discr, neg_one_pow_eq_one_iff_even (by decide)]

/-- A number field has negative discriminant exactly when `r₂` is odd. -/
theorem discr_neg_iff (c : FiniteExtensionClass ℚ) : c.discr < 0 ↔ Odd c.nrComplexPlaces := by
  rw [← Nat.not_even_iff_odd, ← discr_pos_iff, not_lt, le_iff_lt_or_eq]
  exact (or_iff_left c.discr_ne_zero).symm

end FiniteExtensionClass

end TauCeti
