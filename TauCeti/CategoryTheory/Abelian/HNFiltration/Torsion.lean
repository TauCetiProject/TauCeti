/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
public import TauCeti.CategoryTheory.Abelian.HNFiltration

/-!
# Torsion pairs from Harder–Narasimhan filtrations

For a class of semistable objects `P` with phase function `φ`, cut the phases at `b`.
Define each class by orthogonality to the semistable objects on the opposite side of the cut.
When semistable objects are nonzero and satisfy Hom-vanishing, the torsion objects are those
whose factors all have phase strictly above `b`, and the torsion-free objects are those whose
factors all have phase at most `b`. The step separating the two sets of factors gives a torsion
sequence for each filtered object (`CategoryTheory.Abelian.HNFiltration.exists_torsion_chain`).

Under the Harder–Narasimhan property, `CategoryTheory.Abelian.HasHNProperty.torsionTheory`
identifies the classes as mutual orthogonals. Their extension closure descriptions are given
by `CategoryTheory.Abelian.HasHNProperty.torsion_le_iff` and
`CategoryTheory.Abelian.HasHNProperty.torsionFree_le_iff`.

## References

* Tom Bridgeland, *Stability conditions on K3 surfaces*, Lemma 6.1.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {T : Type*} {X : C}

namespace ObjectProperty

variable [HasZeroMorphisms C] (P : ObjectProperty C) (φ : C → T) (b : T)

/-- The torsion class at `b` consists of objects with no nonzero maps to objects of `P`
of phase at most `b`. -/
abbrev torsion [LE T] : ObjectProperty C :=
  leftOrthogonal (fun Y ↦ P Y ∧ φ Y ≤ b)

/-- The torsion-free class at `b` consists of objects receiving no nonzero maps from objects
of `P` of phase strictly above `b`. -/
abbrev torsionFree [LT T] : ObjectProperty C :=
  rightOrthogonal (fun Y ↦ P Y ∧ b < φ Y)

/-- The defining vanishing condition for the torsion class. -/
lemma torsion_def [LE T] : P.torsion φ b X ↔
    ∀ ⦃Y : C⦄ (f : X ⟶ Y), P Y → φ Y ≤ b → f = 0 :=
  ⟨fun h _ f hY hy ↦ h f ⟨hY, hy⟩, fun h _ f hy ↦ h f hy.1 hy.2⟩

/-- The defining vanishing condition for the torsion-free class. -/
lemma torsionFree_def [LT T] : P.torsionFree φ b X ↔
    ∀ ⦃Y : C⦄ (f : Y ⟶ X), P Y → b < φ Y → f = 0 :=
  ⟨fun h _ f hY hy ↦ h f ⟨hY, hy⟩, fun h _ f hy ↦ h f hy.1 hy.2⟩

variable [LinearOrder T] [P.NotIsZero] [P.HomVanishing φ]

/-- A semistable object is torsion exactly when its phase is above the cut. -/
@[simp]
theorem torsion_iff_of_prop (hX : P X) : P.torsion φ b X ↔ b < φ X := by
  refine ⟨fun h ↦ lt_of_not_ge fun hx ↦ ?_, fun hx _ f hy ↦
    HomVanishing.hom_eq_zero f hX hy.1 (hy.2.trans_lt hx)⟩
  exact NotIsZero.not_isZero hX ((IsZero.iff_id_eq_zero X).2 (h (𝟙 X) ⟨hX, hx⟩))

/-- A semistable object is torsion-free exactly when its phase is at most the cut. -/
@[simp]
theorem torsionFree_iff_of_prop (hX : P X) : P.torsionFree φ b X ↔ φ X ≤ b := by
  refine ⟨fun h ↦ le_of_not_gt fun hx ↦ ?_, fun hx _ f hy ↦
    HomVanishing.hom_eq_zero f hy.1 hX (hx.trans_lt hy.2)⟩
  exact NotIsZero.not_isZero hX ((IsZero.iff_id_eq_zero X).2 (h (𝟙 X) ⟨hX, hx⟩))

end ObjectProperty

namespace Abelian

variable [Abelian C] [LinearOrder T] {P : ObjectProperty C} {φ : C → T}
  [P.NotIsZero] [P.HomVanishing φ]

namespace HNFiltration

variable (F : HNFiltration P φ X) (b : T)

/-- A filtered object is torsion exactly when every factor has phase above the cut. -/
theorem torsion_iff_forall_factor :
    P.torsion φ b X ↔ ∀ i < F.n, b < φ (F.factor i) := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ F.prop_of_forall_factor _ fun i hi ↦
    (P.torsion_iff_of_prop φ b (F.isSemistable_factor i hi)).mpr (h i hi)⟩
  obtain ⟨p, hp⟩ := F.exists_epi_factor_last
  have hlast := F.isSemistable_factor (F.n - 1) (by omega)
  exact ((P.torsion_iff_of_prop φ b hlast).mp ((P.torsion φ b).prop_of_epi p h)).trans_le
    (F.phase_factor_le (by omega) (by omega))

/-- A filtered object is torsion-free exactly when every factor has phase at most the cut. -/
theorem torsionFree_iff_forall_factor :
    P.torsionFree φ b X ↔ ∀ i < F.n, φ (F.factor i) ≤ b := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ F.prop_of_forall_factor _ fun i hi ↦
    (P.torsionFree_iff_of_prop φ b (F.isSemistable_factor i hi)).mpr (h i hi)⟩
  obtain ⟨m, hm⟩ := F.exists_mono_factor_zero
  have h₀ := F.isSemistable_factor 0 (by omega)
  exact (F.phase_factor_le (Nat.zero_le i) hi).trans
    ((P.torsionFree_iff_of_prop φ b h₀).mp ((P.torsionFree φ b).prop_of_mono m h))

/-- A Harder–Narasimhan filtration contains a step giving a torsion sequence at `b`.
The subobject is the torsion part and its quotient is torsion-free. -/
theorem exists_torsion_chain :
    ∃ k ≤ F.n, P.torsion φ b (F.chain k : C) ∧
      P.torsionFree φ b (cokernel (F.chain k).arrow) := by
  obtain ⟨k, hk, h⟩ := F.exists_lt_iff_lt_phase_factor b
  refine ⟨k, hk, F.prop_chain_of_forall_factor _ ?_,
    F.prop_cokernel_arrow_of_forall_factor _ ?_⟩
  · intro i hi
    have hin := hi.trans_le hk
    exact (P.torsion_iff_of_prop φ b (F.isSemistable_factor i hin)).mpr ((h i hin).mp hi)
  · intro i hi hin
    exact (P.torsionFree_iff_of_prop φ b (F.isSemistable_factor i hin)).mpr
      (le_of_not_gt fun hlt ↦ hi.not_gt ((h i hin).mpr hlt))

end HNFiltration

namespace HasHNProperty

variable (hP : HasHNProperty P φ) (b : T)

include hP

/-- Under the Harder–Narasimhan property every object has a torsion sequence at `b`,
presented by its torsion subobject. -/
theorem exists_torsion_subobject (X : C) :
    ∃ A : Subobject X, P.torsion φ b (A : C) ∧ P.torsionFree φ b (cokernel A.arrow) := by
  obtain ⟨F⟩ := hP.nonempty_hnFiltration X
  obtain ⟨k, _, h⟩ := F.exists_torsion_chain b
  exact ⟨F.chain k, h⟩

variable (Q : ObjectProperty C) [Q.ContainsZero] [Q.IsClosedUnderExtensions]

/-- The torsion class is the extension closure, including zero, of the semistable objects
of phase strictly greater than `b`. -/
theorem torsion_le_iff :
    P.torsion φ b ≤ Q ↔ ∀ X, P X → b < φ X → Q X := by
  refine ⟨fun h X hX hx ↦ h X ((P.torsion_iff_of_prop φ b hX).mpr hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hP.nonempty_hnFiltration X
  exact F.prop_of_forall_factor Q fun i hi ↦
    h _ (F.isSemistable_factor i hi) ((F.torsion_iff_forall_factor b).mp hX i hi)

/-- The torsion-free class is the extension closure, including zero, of the semistable
objects of phase at most `b`. -/
theorem torsionFree_le_iff :
    P.torsionFree φ b ≤ Q ↔ ∀ X, P X → φ X ≤ b → Q X := by
  refine ⟨fun h X hX hx ↦ h X ((P.torsionFree_iff_of_prop φ b hX).mpr hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hP.nonempty_hnFiltration X
  exact F.prop_of_forall_factor Q fun i hi ↦
    h _ (F.isSemistable_factor i hi) ((F.torsionFree_iff_forall_factor b).mp hX i hi)

/-- Under the Harder–Narasimhan property the two phase classes are mutual orthogonals.
Together with `exists_torsion_subobject` this gives the torsion pair at `b`. -/
theorem torsionTheory : TorsionTheory (P.torsion φ b) (P.torsionFree φ b) := by
  have h : P.torsion φ b ≤ (P.torsionFree φ b).leftOrthogonal := by
    rw [hP.torsion_le_iff b]
    exact fun X hX hx _ f hY ↦ hY f ⟨hX, hx⟩
  constructor
  · exact le_antisymm
      (fun _ hx Y f hy ↦ hx f ((P.torsionFree_iff_of_prop φ b hy.1).mpr hy.2)) h
  · exact le_antisymm (fun _ hy X f hx ↦ hy f ((P.torsion_iff_of_prop φ b hx.1).mpr hx.2))
      ((ObjectProperty.le_leftOrthogonal_iff_le_rightOrthogonal _ _).mp h)

end HasHNProperty

end Abelian

end CategoryTheory
