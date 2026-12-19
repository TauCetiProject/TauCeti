/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.SwanSlope
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Herbrand

/-!
# The Swan slope of `ℚ₂(√2)/ℚ₂`

The upper ramification filtration of `ℚ₂(√2)/ℚ₂` drops from the whole Galois group to the trivial
group at two, so its only upper break is two. Its wild ramification exponent is one, so its Swan
slopes are the single slope two, and its Artin slopes the single slope three, as listed in the
LMFDB for this field.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §3.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowl
  `lf.slopes`.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti.DyadicSqrtTwo

open LocalFieldsRamification

/-- The only upper break of `ℚ₂(√2)/ℚ₂` is at two. -/
theorem upperJump_iff_eq_two (u : RamificationIndexDomain) :
    UpperJump ℚ_[2] DyadicSqrtTwo u ↔ (u : ℝ) = 2 := by
  have : Finite Gal(DyadicSqrtTwo/ℚ_[2]) :=
    Nat.finite_of_card_ne_zero (by rw [IsGalois.card_aut_eq_finrank, finrank_eq_two]; norm_num)
  have : Nontrivial Gal(DyadicSqrtTwo/ℚ_[2]) := Finite.one_lt_card_iff_nontrivial.1
    (by rw [IsGalois.card_aut_eq_finrank, finrank_eq_two]; norm_num)
  rw [upperJump_iff]
  refine ⟨fun h ↦ ?_, fun hu v huv ↦ ?_⟩
  · rcases lt_trichotomy (u : ℝ) 2 with hlt | heq | hgt
    · have h₂ := h ⟨2, by norm_num⟩ (Subtype.mk_lt_mk.2 hlt)
      simp [hlt.le] at h₂
    · exact heq
    · have h₁ := h ⟨u + 1, u.property.trans (by linarith)⟩ (Subtype.mk_lt_mk.2 (by linarith))
      simp [hgt.not_ge, (by linarith : ¬ (u : ℝ) + 1 ≤ 2)] at h₁
  · have hv : ¬ (v : ℝ) ≤ 2 := not_le.2 (hu ▸ Subtype.coe_lt_coe.2 huv)
    simp [hu, hv, bot_lt_top]

/-- The Swan slopes of `ℚ₂(√2)/ℚ₂` are the single slope two. -/
theorem swanSlopes_eq_singleton : swanSlopes ℚ_[2] DyadicSqrtTwo DyadicSqrtTwo = {2} := by
  let _ := Fintype.ofFinite 𝓀[ℚ_[2]]
  have hchar : ringChar 𝓀[ℚ_[2]] = 2 := FiniteField.even_card_iff_char_two.mpr (by
    simp only [← Nat.card_eq_fintype_card, _root_.Padic.natCard_residueField, Nat.mod_self])
  have hcard : Multiset.card (swanSlopes ℚ_[2] DyadicSqrtTwo DyadicSqrtTwo) = 1 := by
    rw [card_swanSlopes, wildRamificationExponent_def, ramificationIndex_eq_two, hchar,
      Nat.prime_two.factorization_self]
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hcard
  have hmem : a ∈ swanSlopes ℚ_[2] DyadicSqrtTwo DyadicSqrtTwo :=
    ha ▸ Multiset.mem_singleton_self a
  have hpos : (0 : ℝ) < a := Rat.cast_pos.2 (pos_of_mem_swanSlopes _ _ _ hmem)
  obtain ⟨-, hbreak⟩ := (mem_swanSlopes_iff ℚ_[2] DyadicSqrtTwo DyadicSqrtTwo
    (u := ⟨a, Set.mem_Ici.2 (by linarith)⟩) rfl).1 hmem
  rw [upperBreak_self_iff, upperJump_iff_eq_two] at hbreak
  rw [ha, Rat.cast_injective (hbreak.trans (by norm_num) : (a : ℝ) = ((2 : ℚ) : ℝ))]

/-- The Artin slopes of `ℚ₂(√2)/ℚ₂` are the single slope three. -/
theorem artinSlopes_eq_singleton : artinSlopes ℚ_[2] DyadicSqrtTwo DyadicSqrtTwo = {3} := by
  rw [artinSlopes_def, swanSlopes_eq_singleton, Multiset.map_singleton]
  norm_num

end TauCeti.DyadicSqrtTwo
