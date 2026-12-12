/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.GroupTheory.Coset.Basic

/-!
# The conjugacy orbit map on right cosets

For a subgroup `H` centralizing `γ`, the map `H x ↦ x⁻¹ γ x` has image the conjugacy
class of `γ`. Its fibre over each conjugate counts the cosets of `H` in the full centralizer.
This multiplicity occurs in orbital integrals when `H` is the group of points of the
connected algebraic centralizer.

See J. Arthur, *An introduction to the trace formula*, §18.
-/

public section

open QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G) {γ : G}

/-- Conjugating a subgroup centralizing `γ` gives a subgroup centralizing the conjugate of `γ`. -/
theorem map_conj_le_centralizer {H : Subgroup G} (hH : H ≤ centralizer {γ}) (y : G) :
    H.map (MulAut.conj y).toMonoidHom ≤ centralizer {y * γ * y⁻¹} := by
  refine (map_mono hH).trans ?_
  simpa using map_centralizer_le_centralizer_image {γ} (MulAut.conj y).toMonoidHom

/-- Left translation by a member of a subgroup centralizing `γ` preserves `x⁻¹ γ x`. -/
theorem conj_smul_eq_of_le_centralizer {H : Subgroup G} (hH : H ≤ centralizer {γ})
    (h : H) (x : G) : (h • x)⁻¹ * γ * (h • x) = x⁻¹ * γ * x := by
  calc
    _ = x⁻¹ * ((h : G)⁻¹ * γ * h) * x := by simp [Subgroup.smul_def, mul_assoc]
    _ = _ := by rw [(mem_centralizer_singleton_iff.mp (hH h.property)).inv_mul_cancel]

/-- The conjugacy orbit map `H x ↦ x⁻¹ γ x` on right cosets of a centralizing subgroup. -/
def conjugacyOrbitMap (hH : H ≤ centralizer {γ}) : Quotient (rightRel H) → G :=
  Quotient.lift (fun x : G ↦ x⁻¹ * γ * x) (by
    rintro _ y ⟨h, rfl⟩
    exact conj_smul_eq_of_le_centralizer hH h y)

/-- Evaluation of the orbit map at the coset represented by `x`. -/
@[simp]
theorem conjugacyOrbitMap_mk (hH : H ≤ centralizer {γ}) (x : G) :
    H.conjugacyOrbitMap hH (Quotient.mk _ x) = x⁻¹ * γ * x :=
  (rfl)

/-- The image of the orbit map is the entire conjugacy class. -/
@[simp]
theorem range_conjugacyOrbitMap (hH : H ≤ centralizer {γ}) :
    Set.range (H.conjugacyOrbitMap hH) = conjugatesOf γ := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | _ x => exact isConj_iff.mpr ⟨x⁻¹, by simp⟩
  · intro hz
    obtain ⟨x, rfl⟩ := isConj_iff.mp hz
    exact ⟨Quotient.mk _ x⁻¹, by simp⟩

/-- The product `x * y` centralizes `γ` exactly when conjugation by `x⁻¹` and `y` agree on `γ`. -/
theorem mul_mem_centralizer_singleton_iff {x y : G} :
    x * y ∈ centralizer {γ} ↔ x⁻¹ * γ * x = y * γ * y⁻¹ := by
  rw [mem_centralizer_singleton_iff, commute_iff_eq, eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact eq_comm

/-- Each fibre over a conjugate has the relative index of `H` in the full centralizer.
As usual for `Nat.card` and `relIndex`, an infinite index is recorded as zero. -/
theorem card_fiber_conjugacyOrbitMap (hH : H ≤ centralizer {γ}) {z : G} (hz : IsConj γ z) :
    Nat.card {q // H.conjugacyOrbitMap hH q = z} = H.relIndex (centralizer {γ}) := by
  obtain ⟨y, rfl⟩ := isConj_iff.mp hz
  let e := (quotientRightRelEquivQuotientLeftRel H).subtypeEquiv
    (p := fun q ↦ H.conjugacyOrbitMap hH q = y * γ * y⁻¹)
    (q := fun q ↦ quotientMapOfLE hH q = (y : G ⧸ centralizer {γ})) (by
      intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        simp only [conjugacyOrbitMap_mk, quotientRightRelEquivQuotientLeftRel_mk,
          quotientMapOfLE_apply_mk]
        rw [QuotientGroup.eq, inv_inv, mul_mem_centralizer_singleton_iff])
  exact (Nat.card_congr e).trans (card_fiber_quotientMapOfLE hH _)

end Subgroup
