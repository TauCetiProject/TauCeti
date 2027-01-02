/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
public import TauCeti.FieldTheory.FunctionField.Gonality.Basic
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.Gonality.Extension
import TauCeti.FieldTheory.FunctionField.Gonality.Index
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Bielliptic function fields

A function field is bielliptic over `k` if an order-two subgroup of its `k`-automorphism group has
fixed field of genus one (`TauCeti.isBielliptic_iff`). The quotient need not have a `k`-rational
place.

For geometrically reduced function fields with exact constants, Castelnuovo–Severi implies that
in genus at least six the bielliptic subgroup, if it exists, is unique and normal. In genus at
least five the gonality is at least four, and over algebraically closed constants it is exactly
four.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A function field is bielliptic over `k` if it has a `k`-involution with genus-one fixed field.
The involution is represented by the order-two subgroup it generates. -/
def IsBielliptic (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ H : Subgroup (F ≃ₐ[k] F), Nat.card H = 2 ∧ genus k (IntermediateField.fixedField H) = 1

/-- Biellipticity is equivalent to having an order-two subgroup with genus-one fixed field. -/
theorem isBielliptic_iff : IsBielliptic k F ↔
    ∃ H : Subgroup (F ≃ₐ[k] F), Nat.card H = 2 ∧ genus k (IntermediateField.fixedField H) = 1 :=
  Iff.rfl

/-- Two distinct index-two subfields give the double-cover case of Castelnuovo–Severi. -/
theorem genus_le_two_mul_genus_add_two_mul_genus_add_one_of_finrank_eq_two
    [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {E₁ E₂ : IntermediateField k F}
    (h₁ : Module.finrank E₁ F = 2) (h₂ : Module.finrank E₂ F = 2) (hne : E₁ ≠ E₂) :
    genus k F ≤ 2 * genus k E₁ + 2 * genus k E₂ + 1 := by
  have : FiniteDimensional E₁ F := Module.finite_of_finrank_pos (h₁ ▸ Nat.zero_lt_two)
  have : FiniteDimensional E₂ F := Module.finite_of_finrank_pos (h₂ ▸ Nat.zero_lt_two)
  have hnot : ¬ E₂ ≤ E₁ := fun h ↦ hne (IntermediateField.eq_of_le_of_finrank_eq' h
    (h₂.trans h₁.symm)).symm
  have htop := IntermediateField.adjoin_range_algebraMap_eq_top_of_finrank_prime
    (h₁ ▸ Nat.prime_two) hnot
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  simpa [h₁, h₂] using genus_le_finrank_mul_genus_add_finrank_mul_genus_add hF hex hx htop

/-- Index-two quotients of genera zero and one force the genus to be at most three. -/
theorem genus_le_three_of_finrank_eq_two_of_genus_eq_zero_of_genus_eq_one
    [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {E₀ E₁ : IntermediateField k F}
    (h₀ : Module.finrank E₀ F = 2) (h₁ : Module.finrank E₁ F = 2)
    (hg₀ : genus k E₀ = 0) (hg₁ : genus k E₁ = 1) : genus k F ≤ 3 := by
  have hne : E₀ ≠ E₁ := by
    intro h
    rw [h, hg₁] at hg₀
    exact one_ne_zero hg₀
  simpa [hg₀, hg₁] using
    genus_le_two_mul_genus_add_two_mul_genus_add_one_of_finrank_eq_two hF hex h₀ h₁ hne

/-- Two distinct bielliptic involutions force the genus to be at most five. -/
theorem genus_le_five_of_ne_of_card_eq_two_of_genus_fixedField_eq_one
    [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {H₁ H₂ : Subgroup (F ≃ₐ[k] F)} (h₁ : Nat.card H₁ = 2) (h₂ : Nat.card H₂ = 2)
    (hg₁ : genus k (IntermediateField.fixedField H₁) = 1)
    (hg₂ : genus k (IntermediateField.fixedField H₂) = 1) (hne : H₁ ≠ H₂) : genus k F ≤ 5 := by
  have : Finite H₁ := Nat.finite_of_card_ne_zero (h₁ ▸ two_ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (h₂ ▸ two_ne_zero)
  have hE : IntermediateField.fixedField H₁ ≠ IntermediateField.fixedField H₂ := by
    intro heq
    apply hne
    simpa only [IntermediateField.fixingSubgroup_fixedField_of_finite] using
      congrArg IntermediateField.fixingSubgroup heq
  simpa [hg₁, hg₂] using
    genus_le_two_mul_genus_add_two_mul_genus_add_one_of_finrank_eq_two hF hex
      ((Subgroup.finrank_fixedField_eq_card H₁).trans h₁)
      ((Subgroup.finrank_fixedField_eq_card H₂).trans h₂) hE

/-- A geometrically reduced function field of genus at least six with exact constants has at
most one bielliptic involution, represented here by its order-two subgroup. -/
theorem eq_of_card_eq_two_of_genus_fixedField_eq_one [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 6 ≤ genus k F)
    {H₁ H₂ : Subgroup (F ≃ₐ[k] F)} (h₁ : Nat.card H₁ = 2) (h₂ : Nat.card H₂ = 2)
    (hg₁ : genus k (IntermediateField.fixedField H₁) = 1)
    (hg₂ : genus k (IntermediateField.fixedField H₂) = 1) : H₁ = H₂ := by
  by_contra hne
  have := genus_le_five_of_ne_of_card_eq_two_of_genus_fixedField_eq_one hF hex h₁ h₂ hg₁ hg₂ hne
  omega

/-- A geometrically reduced bielliptic function field of genus at least six with exact constants
has a unique order-two subgroup with genus-one fixed field. -/
theorem IsBielliptic.existsUnique [Algebra.IsGeometricallyReduced k F]
    (h : IsBielliptic k F) (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 6 ≤ genus k F) :
    ∃! H : Subgroup (F ≃ₐ[k] F),
      Nat.card H = 2 ∧ genus k (IntermediateField.fixedField H) = 1 := by
  obtain ⟨H, hcard, hgenus⟩ := h
  exact ⟨H, ⟨hcard, hgenus⟩, fun _ h' ↦
    eq_of_card_eq_two_of_genus_fixedField_eq_one hF hex hg h'.1 hcard h'.2 hgenus⟩

/-- In genus at least six every `k`-automorphism preserves the bielliptic subgroup under
conjugation. Conjugation preserves both its order and the genus of its fixed field. -/
theorem biellipticSubgroup_normal [Algebra.IsGeometricallyReduced k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 6 ≤ genus k F)
    {H : Subgroup (F ≃ₐ[k] F)} (hcard : Nat.card H = 2)
    (hgenus : genus k (IntermediateField.fixedField H) = 1) : H.Normal := by
  refine Subgroup.normal_iff_map_conj_eq.mpr fun σ ↦ ?_
  apply eq_of_card_eq_two_of_genus_fixedField_eq_one hF hex hg _ hcard _ hgenus
  · exact (Subgroup.card_map_of_injective (MulAut.conj σ).injective).trans hcard
  · rw [Subgroup.fixedField_map_conj, IntermediateField.genus_map, hgenus]

/-- Over algebraically closed constants, a bielliptic function field has gonality at most four:
its genus-one quotient has gonality two, and the quotient has degree two. -/
theorem IsBielliptic.gonality_le_four [IsAlgClosed k] (h : IsBielliptic k F)
    (hF : IsFunctionField k F) : gonality k F ≤ 4 := by
  obtain ⟨H, hcard, hgenus⟩ := h
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ two_ne_zero)
  have hE := hF.fixedField H
  have hgon := (isEllipticFunctionField_of_genus_eq_one hE hgenus).gonality_eq_two hE
  have hbound := gonality_le_finrank_mul_gonality (F' := F) hE
  rw [Subgroup.finrank_fixedField_eq_card H, hcard, hgon] at hbound
  exact hbound

/-- In genus at least five a geometrically reduced bielliptic function field with exact constants
admits no pencil of degree at most three. A pencil in the genus-one quotient would have ambient
degree two and make the quotient rational; an independent pencil gives genus at most four by
Castelnuovo–Severi. -/
theorem IsBielliptic.four_le_gonality [Algebra.IsGeometricallyReduced k F] (h : IsBielliptic k F)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 5 ≤ genus k F) :
    4 ≤ gonality k F := by
  obtain ⟨H, hcard, hgenus⟩ := h
  let E := IntermediateField.fixedField H
  have hE : Module.finrank E F = 2 := (Subgroup.finrank_fixedField_eq_card H).trans hcard
  change genus k E = 1 at hgenus
  obtain ⟨x, hx, hdeg⟩ := exists_finrank_adjoin_eq_gonality hF
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hE ▸ Nat.zero_lt_two)
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  by_contra! hsmall
  have hnot : ¬ k⟮x⟯ ≤ E := by
    intro hle
    have hdvd : 2 ∣ gonality k F := hE ▸ hdeg ▸ IntermediateField.finrank_dvd_of_le_left hle
    have hpos := gonality_pos hF
    have heq : Module.finrank k⟮x⟯ F = Module.finrank E F := by omega
    have hsub := IntermediateField.eq_of_le_of_finrank_eq' hle heq
    rw [← hsub, genus_adjoin_simple_eq_zero] at hgenus
    exact zero_ne_one hgenus
  have htop := IntermediateField.adjoin_range_algebraMap_eq_top_of_finrank_prime
    (hE ▸ Nat.prime_two) hnot
  obtain ⟨y, hy, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  have hbound := genus_le_finrank_mul_genus_add_finrank_mul_genus_add hF hex hy htop
  rw [hE, hdeg, hgenus, genus_adjoin_simple_eq_zero] at hbound
  omega

/-- A bielliptic function field of genus at least five over algebraically closed constants has
gonality exactly four. -/
theorem IsBielliptic.gonality_eq_four [IsAlgClosed k] (h : IsBielliptic k F)
    (hF : IsFunctionField k F) (hg : 5 ≤ genus k F) : gonality k F = 4 :=
  le_antisymm (h.gonality_le_four hF)
    (h.four_le_gonality hF isIntegrallyClosedIn_of_isAlgClosed hg)

end TauCeti
