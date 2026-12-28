/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic
public import TauCeti.CategoryTheory.Abelian.HNFiltration
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.ObjectProperty.StrictSubobject

/-!
# Torsion pairs from Harder–Narasimhan filtrations

For a class of semistable objects `P` with phase function `φ`, cut the phases at `b`.
Define each class by orthogonality to the semistable objects on the opposite side of the cut.
When semistable objects are nonzero and satisfy Hom-vanishing, the torsion objects are those
whose factors all have phase strictly above `b`, and the torsion-free objects are those whose
factors all have phase at most `b`. Hom-vanishing alone suffices for the cut to give a torsion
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

/-- A semistable object of phase above the cut is torsion. -/
theorem torsion_of_prop_of_lt [Preorder T] [P.HomVanishing φ] (hX : P X) (hx : b < φ X) :
    P.torsion φ b X :=
  fun _ f hy ↦ HomVanishing.hom_eq_zero f hX hy.1 (hy.2.trans_lt hx)

/-- A semistable object of phase at most the cut is torsion-free. -/
theorem torsionFree_of_prop_of_le [Preorder T] [P.HomVanishing φ] (hX : P X) (hx : φ X ≤ b) :
    P.torsionFree φ b X :=
  fun _ f hy ↦ HomVanishing.hom_eq_zero f hy.1 hX (hx.trans_lt hy.2)

variable [LinearOrder T] [P.NotIsZero] [P.HomVanishing φ]

/-- A semistable object is torsion exactly when its phase is above the cut. -/
@[simp]
theorem torsion_iff_of_prop (hX : P X) : P.torsion φ b X ↔ b < φ X := by
  refine ⟨fun h ↦ lt_of_not_ge fun hx ↦ ?_, P.torsion_of_prop_of_lt φ b hX⟩
  exact NotIsZero.not_isZero hX ((IsZero.iff_id_eq_zero X).2 (h (𝟙 X) ⟨hX, hx⟩))

/-- A semistable object is torsion-free exactly when its phase is at most the cut. -/
@[simp]
theorem torsionFree_iff_of_prop (hX : P X) : P.torsionFree φ b X ↔ φ X ≤ b := by
  refine ⟨fun h ↦ le_of_not_gt fun hx ↦ ?_, P.torsionFree_of_prop_of_le φ b hX⟩
  exact NotIsZero.not_isZero hX ((IsZero.iff_id_eq_zero X).2 (h (𝟙 X) ⟨hX, hx⟩))

end ObjectProperty

namespace Abelian

variable [Abelian C] [LinearOrder T] {P : ObjectProperty C} {φ : C → T}
  [P.HomVanishing φ]

namespace HNFiltration

variable (F : HNFiltration P φ X) (b : T)

/-- A filtered object is torsion exactly when every factor has phase above the cut. -/
theorem torsion_iff_forall_factor [P.NotIsZero] :
    P.torsion φ b X ↔ ∀ i < F.n, b < φ (F.factor i) := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ F.prop_of_forall_factor _ fun i hi ↦
    (P.torsion_iff_of_prop φ b (F.isSemistable_factor i hi)).mpr (h i hi)⟩
  obtain ⟨p, hp⟩ := F.exists_epi_factor_last
  have hlast := F.isSemistable_factor (F.n - 1) (by omega)
  exact ((P.torsion_iff_of_prop φ b hlast).mp ((P.torsion φ b).prop_of_epi p h)).trans_le
    (F.phase_factor_le (by omega) (by omega))

/-- A filtered object is torsion-free exactly when every factor has phase at most the cut. -/
theorem torsionFree_iff_forall_factor [P.NotIsZero] :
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
      P.torsionFree φ b (cokernel (F.chain k).arrow) :=
  F.exists_chain_of_phase b _ _ (fun _ ↦ P.torsion_of_prop_of_lt φ b)
    (fun _ ↦ P.torsionFree_of_prop_of_le φ b)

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
  refine ⟨fun h X hX hx ↦ h X (P.torsion_of_prop_of_lt φ b hX hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hP.nonempty_hnFiltration X
  obtain ⟨k, _, hA, hB⟩ := F.exists_chain_of_phase b Q (P.torsion φ b).rightOrthogonal h
    (fun Y hY hy ↦ ObjectProperty.le_rightOrthogonal_leftOrthogonal _ Y ⟨hY, hy⟩)
  have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  have hz := IsZero.of_epi_eq_zero (cokernel.π (F.chain k).arrow) (hB _ hX)
  exact ObjectProperty.prop_of_mem_strictSubobjects (P := Q) (A := F.chain k)
    (Q.mem_strictSubobjects_iff.mpr ⟨hA, Q.prop_of_isZero hz⟩)

/-- The torsion-free class is the extension closure, including zero, of the semistable
objects of phase at most `b`. -/
theorem torsionFree_le_iff :
    P.torsionFree φ b ≤ Q ↔ ∀ X, P X → φ X ≤ b → Q X := by
  refine ⟨fun h X hX hx ↦ h X (P.torsionFree_of_prop_of_le φ b hX hx), fun h X hX ↦ ?_⟩
  obtain ⟨F⟩ := hP.nonempty_hnFiltration X
  obtain ⟨k, _, hA, hB⟩ := F.exists_chain_of_phase b (P.torsionFree φ b).leftOrthogonal Q
    (fun Y hY hy ↦ ObjectProperty.le_leftOrthogonal_rightOrthogonal _ Y ⟨hY, hy⟩) h
  have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  have hz := IsZero.of_mono_eq_zero (F.chain k).arrow (hA _ hX)
  exact ObjectProperty.prop_of_mem_strictSubobjects (P := Q) (A := F.chain k)
    (Q.mem_strictSubobjects_iff.mpr ⟨Q.prop_of_isZero hz, hB⟩)

/-- Under the Harder–Narasimhan property the two phase classes are mutual orthogonals.
Together with `exists_torsion_subobject` this gives the torsion pair at `b`. -/
theorem torsionTheory : TorsionTheory (P.torsion φ b) (P.torsionFree φ b) := by
  have h : P.torsion φ b ≤ (P.torsionFree φ b).leftOrthogonal := by
    rw [hP.torsion_le_iff b]
    exact fun X hX hx ↦ ObjectProperty.le_leftOrthogonal_rightOrthogonal _ X ⟨hX, hx⟩
  have heq : (P.torsionFree φ b).leftOrthogonal = P.torsion φ b :=
    le_antisymm (ObjectProperty.antitone_leftOrthogonal fun _ hy ↦
      P.torsionFree_of_prop_of_le φ b hy.1 hy.2) h
  rw [← heq]
  exact IsTorsionFreeClass.torsionTheory _

end HasHNProperty

end Abelian

end CategoryTheory
