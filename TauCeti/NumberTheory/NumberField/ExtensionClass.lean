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
# Discriminants and signatures of number field classes

The signed discriminant and number of complex places descend to ℚ-isomorphism classes.
Brill's sign rule, via `NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr`,
identifies the sign of the former with the parity of the latter; as an equation,
`sign Disc(K) = (-1) ^ r₂(K)` (`TauCeti.FiniteExtensionClass.sign_discr`).
`TauCeti.FiniteExtensionClass.induction_on_numberField` proves a property of all classes from
number fields with their canonical ℚ-algebra structure.
-/

public section
noncomputable section

namespace TauCeti.FiniteExtensionClass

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

/-- Signed absolute discriminant of a number field up to isomorphism. -/
def discr (c : FiniteExtensionClass ℚ) : ℤ :=
  c.lift (fun K _ _ _ ↦ haveI := NumberField.of_module_finite ℚ K; NumberField.discr K)
    fun K L _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ K
      have := NumberField.of_module_finite ℚ L
      exact NumberField.discr_eq_discr_of_ringEquiv _ e.toRingEquiv

/-- The signed discriminant of a class can be computed on any representative. -/
@[simp]
theorem discr_mk (K : Type*) [Field K] [NumberField K] :
    (mk ℚ K).discr = NumberField.discr K := by
  obtain ⟨L, _, _, _, hL⟩ := exists_mk (mk ℚ K)
  obtain ⟨e⟩ := (mk_eq_mk_iff K L).mp hL
  have := NumberField.of_module_finite ℚ L
  rw [hL, discr, lift_mk, NumberField.discr_eq_discr_of_ringEquiv _ e.toRingEquiv]

@[simp]
theorem discr_self : (self ℚ).discr = 1 := by
  rw [self_def, discr_mk, NumberField.discr_rat]

@[simp]
theorem discr_ne_zero (c : FiniteExtensionClass ℚ) : c.discr ≠ 0 := by
  induction c using induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [discr_mk]
    exact NumberField.discr_ne_zero K

/-- Number of conjugate pairs of nonreal embeddings of a number field up to isomorphism. -/
def nrComplexPlaces (c : FiniteExtensionClass ℚ) : ℕ :=
  c.lift (fun K _ _ _ ↦
    haveI := NumberField.of_module_finite ℚ K
    NumberField.InfinitePlace.nrComplexPlaces K)
    fun K L _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ K
      have := NumberField.of_module_finite ℚ L
      exact e.toRingEquiv.nrComplexPlaces_eq

/-- The signature statistic agrees with the number of complex places of a representative. -/
@[simp]
theorem nrComplexPlaces_mk (K : Type*) [Field K] [NumberField K] :
    (mk ℚ K).nrComplexPlaces = NumberField.InfinitePlace.nrComplexPlaces K := by
  obtain ⟨L, _, _, _, hL⟩ := exists_mk (mk ℚ K)
  obtain ⟨e⟩ := (mk_eq_mk_iff K L).mp hL
  have := NumberField.of_module_finite ℚ L
  rw [hL, nrComplexPlaces, lift_mk, e.toRingEquiv.nrComplexPlaces_eq]

/-- Each complex place accounts for two embeddings. -/
theorem nrComplexPlaces_le (c : FiniteExtensionClass ℚ) :
    c.nrComplexPlaces ≤ c.finrank / 2 := by
  induction c using induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [nrComplexPlaces_mk, finrank_mk, ← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank]
    omega

@[simp]
theorem nrComplexPlaces_self : (self ℚ).nrComplexPlaces = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using (self ℚ).nrComplexPlaces_le

/-- **Sign of the discriminant.** `sign Disc(K) = (-1) ^ r₂(K)`. -/
theorem sign_discr (c : FiniteExtensionClass ℚ) : c.discr.sign = (-1) ^ c.nrComplexPlaces := by
  induction c using induction_on_numberField with
  | h L => rw [discr_mk, nrComplexPlaces_mk, NumberField.sign_discr]

/-- Brill's sign rule for a number field class. -/
theorem even_nrComplexPlaces_iff (c : FiniteExtensionClass ℚ) :
    Even c.nrComplexPlaces ↔ 0 < c.discr := by
  induction c using induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [nrComplexPlaces_mk, discr_mk]
    exact NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K

/-- Negative discriminants correspond precisely to odd numbers of complex places. -/
theorem odd_nrComplexPlaces_iff (c : FiniteExtensionClass ℚ) :
    Odd c.nrComplexPlaces ↔ c.discr < 0 := by
  rw [← Nat.not_even_iff_odd, even_nrComplexPlaces_iff, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne c.discr_ne_zero, le_of_lt⟩

end TauCeti.FiniteExtensionClass
