/-
Copyright (c) 2026 The Tau Ceti contributors and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Fixed and moving parts of systems of effective Weil divisors

For a nonempty set `S` of effective Weil divisors, the **fixed part** `fixedPart S hS` is the
greatest lower bound of its members (`isGLB_fixedPart`). Its coefficient at each point is the
least coefficient of a member there (`isLeast_coeff_fixedPart`).

The **moving part** `movingPart S hS` is the system obtained by subtracting the fixed part from
every member. It has no fixed part (`fixedPart_movingPart`). If `S` is nonempty, then for every
coefficient index there is a member of the moving part whose coefficient at that index is zero.
For Weil divisors on a scheme these indices are codimension-one points. Adding the fixed part
back recovers `S` (`image_add_fixedPart_movingPart`).

For a complete linear system `|D|` of an order system, removing the fixed part `F` leaves the
complete linear system `|D - F|` (`OrderSystem.movingPart_completeLinearSystem`). Thus
`|D| = F + |D - F|` with `|D - F|` free of fixed components, which is the decomposition of a
linear system into its fixed and moving parts used to study base points of linear systems on
surfaces.

The empty system has fixed part `0` and empty moving part.

## References

* P. Hacking, *583C Lecture notes*, §7.2.
* R. Hartshorne, *Algebraic Geometry*, Chapter V, §1 (fixed components of linear systems).

The definitions and proofs adapt `QPainleve/AlgebraicGeometry/WeilDivisor/LinearSystem/FixedPart`
from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

noncomputable section

variable {X : Type*} {S : Set (WeilDivisor X)}

private lemma bddBelow_image_coeff (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    BddBelow ((fun D : WeilDivisor X ↦ coeff D x) '' S) :=
  ⟨0, by rintro _ ⟨D, hD, rfl⟩; exact coeff_nonneg (hS D hD) x⟩

private lemma sInf_image_coeff_nonneg (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    0 ≤ sInf ((fun D : WeilDivisor X ↦ coeff D x) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact le_csInf (hne.image _) fun _ ⟨E, hE, h⟩ ↦ h ▸ coeff_nonneg (hS E hE) x

/-- The **fixed part** of a nonempty system `S` of effective Weil divisors is the greatest lower
bound of its members (`isGLB_fixedPart`). Its coefficient at each point is the least coefficient
of a member there. The fixed part of the empty system is `0`. -/
def fixedPart (S : Set (WeilDivisor X)) (hS : ∀ D ∈ S, 0 ≤ D) : WeilDivisor X :=
  Finsupp.ofSupportFinite (fun x ↦ sInf ((fun D : WeilDivisor X ↦ coeff D x) '' S)) (by
    rcases S.eq_empty_or_nonempty with rfl | ⟨D, hD⟩
    · simp
    refine D.support.finite_toSet.subset fun x hx ↦ Finsupp.mem_support_iff.mpr fun hDx ↦ hx ?_
    exact le_antisymm ((csInf_le (bddBelow_image_coeff hS x) ⟨D, hD, rfl⟩).trans_eq hDx)
      (sInf_image_coeff_nonneg hS x))

/-- The coefficient of the fixed part is given by `sInf` of the coefficients of the members. -/
theorem coeff_fixedPart (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    coeff (fixedPart S hS) x = sInf ((fun D : WeilDivisor X ↦ coeff D x) '' S) :=
  congrFun Finsupp.ofSupportFinite_coe x

/-- The fixed part of the empty system is zero. -/
@[simp]
theorem fixedPart_empty (hS : ∀ D ∈ (∅ : Set (WeilDivisor X)), 0 ≤ D) : fixedPart ∅ hS = 0 :=
  ext fun x ↦ by simp [coeff_fixedPart, coeff_zero]

/-- The fixed part is effective. -/
theorem fixedPart_nonneg (hS : ∀ D ∈ S, 0 ≤ D) : 0 ≤ fixedPart S hS :=
  fun x ↦ (sInf_image_coeff_nonneg hS x).trans_eq (coeff_fixedPart hS x).symm

/-- The fixed part is contained in every member of the system. -/
theorem fixedPart_le (hS : ∀ D ∈ S, 0 ≤ D) {D : WeilDivisor X} (hD : D ∈ S) :
    fixedPart S hS ≤ D :=
  fun x ↦ (coeff_fixedPart hS x).trans_le (csInf_le (bddBelow_image_coeff hS x) ⟨D, hD, rfl⟩)

/-- For a nonempty system, the coefficient of the fixed part at a point is the least coefficient
of a member there. -/
theorem isLeast_coeff_fixedPart (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    IsLeast ((fun D : WeilDivisor X ↦ coeff D x) '' S) (coeff (fixedPart S hS) x) := by
  rw [coeff_fixedPart]
  exact ⟨Int.csInf_mem (hne.image _) (bddBelow_image_coeff hS x),
    fun _ h ↦ csInf_le (bddBelow_image_coeff hS x) h⟩

/-- For a nonempty system, each coefficient of the fixed part is attained by a member. -/
theorem exists_coeff_eq_coeff_fixedPart (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    ∃ D ∈ S, coeff D x = coeff (fixedPart S hS) x :=
  (isLeast_coeff_fixedPart hne hS x).1

/-- The fixed part of a nonempty system is its greatest lower bound in the coefficientwise
order. -/
theorem isGLB_fixedPart (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) :
    IsGLB S (fixedPart S hS) := by
  refine ⟨fun D hD ↦ fixedPart_le hS hD, fun E hE x ↦ ?_⟩
  obtain ⟨D, hD, h⟩ := exists_coeff_eq_coeff_fixedPart hne hS x
  exact (hE hD x).trans_eq h

/-- A divisor is contained in the fixed part of a nonempty system exactly when it is contained in
every member. -/
theorem le_fixedPart_iff (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) {E : WeilDivisor X} :
    E ≤ fixedPart S hS ↔ ∀ D ∈ S, E ≤ D :=
  le_isGLB_iff (isGLB_fixedPart hne hS)

/-- The fixed part of a single effective divisor is the divisor itself. -/
@[simp]
theorem fixedPart_singleton {D : WeilDivisor X} (hS : ∀ E ∈ ({D} : Set (WeilDivisor X)), 0 ≤ E) :
    fixedPart {D} hS = D :=
  (isGLB_fixedPart (Set.singleton_nonempty D) hS).unique isGLB_singleton

/-- A nonempty system has no fixed part exactly when, for each coefficient index, some member
has coefficient zero at that index. -/
theorem fixedPart_eq_zero_iff (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) :
    fixedPart S hS = 0 ↔ ∀ x, ∃ D ∈ S, coeff D x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ le_antisymm (fun x ↦ ?_) (fixedPart_nonneg hS)⟩
  · simpa only [h, coeff_zero] using exists_coeff_eq_coeff_fixedPart hne hS x
  · obtain ⟨D, hD, hDx⟩ := h x
    exact (fixedPart_le hS hD x).trans_eq hDx

/-- The **moving part** of a system of effective Weil divisors: the system of divisors left by
subtracting the fixed part from each member. -/
def movingPart (S : Set (WeilDivisor X)) (hS : ∀ D ∈ S, 0 ≤ D) : Set (WeilDivisor X) :=
  (fun D ↦ D - fixedPart S hS) '' S

/-- A divisor belongs to the moving part when adding back the fixed part gives a member of the
original system. -/
@[simp]
theorem mem_movingPart_iff (hS : ∀ D ∈ S, 0 ≤ D) {E : WeilDivisor X} :
    E ∈ movingPart S hS ↔ E + fixedPart S hS ∈ S := by
  simp [movingPart, sub_eq_iff_eq_add]

/-- The moving part is nonempty exactly when the system is. -/
@[simp]
theorem movingPart_nonempty_iff (hS : ∀ D ∈ S, 0 ≤ D) :
    (movingPart S hS).Nonempty ↔ S.Nonempty :=
  Set.image_nonempty

/-- The members of the moving part are effective. -/
theorem nonneg_of_mem_movingPart (hS : ∀ D ∈ S, 0 ≤ D) {E : WeilDivisor X}
    (hE : E ∈ movingPart S hS) : 0 ≤ E := by
  obtain ⟨D, hD, rfl⟩ := hE
  exact sub_nonneg.mpr (fixedPart_le hS hD)

/-- Adding the fixed part back to the members of the moving part recovers the system. -/
theorem image_add_fixedPart_movingPart (hS : ∀ D ∈ S, 0 ≤ D) :
    (· + fixedPart S hS) '' movingPart S hS = S := by
  rw [movingPart, Set.image_image]
  simp

/-- The moving part has no fixed part. -/
@[simp]
theorem fixedPart_movingPart (hS : ∀ D ∈ S, 0 ≤ D) :
    fixedPart (movingPart S hS) (fun _ ↦ nonneg_of_mem_movingPart hS) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [movingPart]
  refine (fixedPart_eq_zero_iff ((movingPart_nonempty_iff hS).mpr hne) _).mpr fun x ↦ ?_
  obtain ⟨D, hD, h⟩ := exists_coeff_eq_coeff_fixedPart hne hS x
  exact ⟨D - fixedPart S hS, ⟨D, hD, rfl⟩, by rw [coeff_sub, h, sub_self]⟩

/-- For each coefficient index, some member of the moving part of a nonempty system has
coefficient zero at that index. -/
theorem exists_mem_movingPart_coeff_eq_zero (hne : S.Nonempty) (hS : ∀ D ∈ S, 0 ≤ D) (x : X) :
    ∃ E ∈ movingPart S hS, coeff E x = 0 :=
  (fixedPart_eq_zero_iff ((movingPart_nonempty_iff hS).mpr hne) _).mp (fixedPart_movingPart hS) x

namespace OrderSystem

variable {G : Type*} [AddCommGroup G] (P : OrderSystem X G)

/-- Removing the fixed part `F` of a complete linear system `|D|` gives the complete linear system
`|D - F|`. -/
theorem movingPart_completeLinearSystem (D : WeilDivisor X) :
    movingPart (P.completeLinearSystem D) (fun _ ↦ P.nonneg_of_mem_completeLinearSystem) =
      P.completeLinearSystem (D -
        fixedPart (P.completeLinearSystem D) fun _ ↦ P.nonneg_of_mem_completeLinearSystem) := by
  ext E
  rw [mem_movingPart_iff, P.mem_completeLinearSystem_iff_divisorClass,
    P.mem_completeLinearSystem_iff_divisorClass, map_add, map_sub, sub_eq_iff_eq_add]
  refine and_congr_left fun hcl ↦ ⟨fun h ↦ ?_, fun h ↦ add_nonneg h (fixedPart_nonneg _)⟩
  refine nonneg_of_mem_movingPart (fun _ ↦ P.nonneg_of_mem_completeLinearSystem)
    ((mem_movingPart_iff _).mpr (P.mem_completeLinearSystem_iff_divisorClass.mpr ⟨h, ?_⟩))
  rw [map_add, hcl]

end OrderSystem

end

end TauCeti.AlgebraicGeometry.WeilDivisor
