/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.ExtensionClass
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Discriminants and signatures of number field classes

The signed discriminant and number of complex places descend to ℚ-isomorphism classes.
Brill's sign rule, via `NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr`,
identifies the sign of the former with the parity of the latter.
-/

public section
noncomputable section

namespace TauCeti.FiniteExtensionClass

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
  (c.finrank - c.lift (fun K _ _ _ ↦ Nat.card (K →ₐ[ℚ] ℝ))
    (fun _ _ _ _ _ _ _ _ e ↦ Nat.card_congr (e.arrowCongr AlgEquiv.refl))) / 2

/-- The signature statistic agrees with the number of complex places of a representative. -/
@[simp]
theorem nrComplexPlaces_mk (K : Type*) [Field K] [NumberField K] :
    (mk ℚ K).nrComplexPlaces = NumberField.InfinitePlace.nrComplexPlaces K := by
  obtain ⟨L, _, _, _, hL⟩ := exists_mk (mk ℚ K)
  obtain ⟨e⟩ := (mk_eq_mk_iff K L).mp hL
  rw [nrComplexPlaces, finrank_mk, hL, lift_mk,
    ← Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℝ ≃ₐ[ℚ] ℝ)),
    ← Nat.card_congr (RingHom.equivRatAlgHom K ℝ),
    NumberField.InfinitePlace.natCard_ringHom_real]
  exact NumberField.InfinitePlace.finrank_sub_nrRealPlaces_div_two_eq_nrComplexPlaces K

/-- Each complex place accounts for two embeddings. -/
theorem nrComplexPlaces_le (c : FiniteExtensionClass ℚ) :
    c.nrComplexPlaces ≤ c.finrank / 2 :=
  Nat.div_le_div_right (Nat.sub_le _ _)

@[simp]
theorem nrComplexPlaces_self : (self ℚ).nrComplexPlaces = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using (self ℚ).nrComplexPlaces_le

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
