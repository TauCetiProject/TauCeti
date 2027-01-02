/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Bounds on the vertices of a distinguished triangle

In a t-structure, a lower or upper bound passes to the first vertex if the second
vertex satisfies that bound and the third vertex satisfies the bound shifted by one, and to the
third vertex if the second satisfies that bound and the first satisfies the bound shifted by one.

Truncations keep bounds: if `X ≥ a` then `τ_{< b} X ≥ a`, and if `X ≤ b` then `τ_{≥ a} X ≤ b`,
for all `a` and `b` (`isGE_truncLT_obj`, `isLE_truncGE_obj`). Mathlib's instances for this take
`[IsTriangulated D]`; these take only `[Pretriangulated D]`. The first one is also stated for the
truncation `τ_{≤ b}` (`isGE_truncLE_obj`).

Retracts of bounded objects are bounded, since truncation functors preserve retracts.

The objects of the full subcategories of the aisle `t.le n` and of the coaisle `t.ge n` satisfy
their bound by instances.

A distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X ≤ n₀` and `Z ≥ n₁`, where `n₀ + 1 = n₁`, is
isomorphic to the truncation triangle `τ_{≤ n₀} Y ⟶ Y ⟶ τ_{≥ n₁} Y ⟶ …` of `Y`, by an isomorphism
which is the identity of `Y` (`exists_iso_triangleLEGE`).

We also record how lower bounds interact with a functor carrying a shift sequence: if `H`
vanishes on the objects `≥ b`, then `H.shift n` vanishes on the objects `≥ a` for `n + b ≤ a`
(`isZero_shift_obj_of_isGE`).
-/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

instance (n : ℤ) (X : (t.le n).FullSubcategory) : t.IsLE X.obj n := ⟨X.property⟩

instance (n : ℤ) (X : (t.ge n).FullSubcategory) : t.IsGE X.obj n := ⟨X.property⟩

/-- A retract of a bounded object is bounded for the same t-structure. -/
instance : t.bounded.IsStableUnderRetracts where
  of_retract {Y Z} r h := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    exact ⟨⟨a, (t.isGE_iff_isZero_truncLT_obj a Y).2
      (ObjectProperty.prop_of_retract IsZero (r.map (t.truncLT a))
        ((t.isGE_iff_isZero_truncLT_obj a Z).1 ha))⟩,
      ⟨b, (t.isLE_iff_isZero_truncGT_obj b Y).2
        (ObjectProperty.prop_of_retract IsZero (r.map (t.truncGT b))
          ((t.isLE_iff_isZero_truncGT_obj b Z).1 hb))⟩⟩

/-- The first vertex has lower bound `n` if the second has bound `n`
and the third has bound `n - 1`. -/
lemma isGE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsGE T.obj₂ n) (h₃ : t.IsGE T.obj₃ (n - 1)) : t.IsGE T.obj₁ n :=
  t.isGE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isGE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- The first vertex has upper bound `n` if the second has bound `n`
and the third has bound `n - 1`. -/
lemma isLE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsLE T.obj₂ n) (h₃ : t.IsLE T.obj₃ (n - 1)) : t.IsLE T.obj₁ n :=
  t.isLE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isLE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- The third vertex has lower bound `n` if the second has bound `n`
and the first has bound `n + 1`. -/
lemma isGE₃ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsGE T.obj₁ (n + 1)) (h₂ : t.IsGE T.obj₂ n) : t.IsGE T.obj₃ n := by
  simpa [h₂, t.isGE_shift_iff T.obj₁ (n + 1) 1 n, h₁] using
    t.isGE₂ T.rotate (rot_of_distTriang T hT) n

/-- The third vertex has upper bound `n` if the second has bound `n`
and the first has bound `n + 1`. -/
lemma isLE₃ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₁ : t.IsLE T.obj₁ (n + 1)) (h₂ : t.IsLE T.obj₂ n) : t.IsLE T.obj₃ n := by
  simpa [h₂, t.isLE_shift_iff T.obj₁ (n + 1) 1 n, h₁] using
    t.isLE₂ T.rotate (rot_of_distTriang T hT) n

/-- If `X ≥ a`, then its truncation `τ_{< b} X` is `≥ a`. -/
instance isGE_truncLT_obj (X : D) (a b : ℤ) [t.IsGE X a] : t.IsGE ((t.truncLT b).obj X) a := by
  obtain hab | hba := le_or_gt a b
  · -- `τ_{< b} X` is the first vertex of the truncation triangle, whose third is `≥ b ≥ a - 1`.
    have := t.isGE_truncGE_obj X b (a - 1)
    simpa using t.isGE₁ _ (t.triangleLTGE_distinguished b X) a (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  · have := t.isGE_of_ge X b a
    exact t.isGE_of_isZero (t.isZero_truncLT_obj_of_isGE b X) a

/-- If `X ≥ a`, then its truncation `τ_{≤ b} X` is `≥ a`. -/
instance isGE_truncLE_obj (X : D) (a b : ℤ) [t.IsGE X a] : t.IsGE ((t.truncLE b).obj X) a :=
  t.isGE_truncLT_obj X a (b + 1)

/-- If `X ≤ b`, then its truncation `τ_{≥ a} X` is `≤ b`. -/
instance isLE_truncGE_obj (X : D) (a b : ℤ) [t.IsLE X b] : t.IsLE ((t.truncGE a).obj X) b := by
  obtain hab | hba := le_or_gt a b
  · -- `τ_{≥ a} X` is the third vertex of the truncation triangle, whose first is `≤ a - 1 ≤ b + 1`.
    have := t.isLE_truncLT_obj X a (b + 1)
    simpa using t.isLE₃ _ (t.triangleLTGE_distinguished a X) b (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  · have := t.isLE_of_le X b (a - 1)
    exact t.isLE_of_isZero (t.isZero_truncGE_obj_of_isLE (a - 1) a (by lia) X) b

/-- A distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X ≤ n₀` and `Z ≥ n₁`, where `n₀ + 1 = n₁`,
is isomorphic to the truncation triangle `τ_{≤ n₀} Y ⟶ Y ⟶ τ_{≥ n₁} Y ⟶ …`, by an isomorphism
which is the identity of `Y`. -/
theorem exists_iso_triangleLEGE (T : Triangle D) (hT : T ∈ distTriang D) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) [t.IsLE T.obj₁ n₀] [t.IsGE T.obj₃ n₁] :
    ∃ e : T ≅ (t.triangleLEGE n₀ n₁ h).obj T.obj₂, e.hom.hom₂ = 𝟙 T.obj₂ := by
  obtain ⟨e, he⟩ := t.triangle_iso_exists hT (t.triangleLEGE_distinguished n₀ n₁ h _) (Iso.refl _)
    n₀ n₁ inferInstance inferInstance (by rw [triangleLEGE_obj_obj₁]; infer_instance)
    (by rw [triangleLEGE_obj_obj₃]; infer_instance)
  exact ⟨e, he.trans (Iso.refl_hom _)⟩

/-- If a functor `H` with a shift sequence vanishes on the objects `≥ b` of a t-structure, its
shift `H.shift n` vanishes on the objects `≥ a` for `n + b ≤ a`. -/
lemma isZero_shift_obj_of_isGE {A : Type*} [Category* A] (H : D ⥤ A) [H.ShiftSequence ℤ] {b : ℤ}
    (hH : ∀ Y : D, t.IsGE Y b → IsZero (H.obj Y)) (Y : D) {n a : ℤ} (hna : n + b ≤ a)
    [t.IsGE Y a] : IsZero ((H.shift n).obj Y) :=
  have := t.isGE_of_ge Y (n + b) a
  (hH _ (t.isGE_shift Y (n + b) n b)).of_iso ((H.isoShift n).app Y).symm

end CategoryTheory.Triangulated.TStructure
