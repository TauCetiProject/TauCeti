/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero objects and adjunctions

Let `L ⊣ R` be an adjunction. The identity of `L b` corresponds to a morphism `b ⟶ R (L b)`, and
the identity of `R c` corresponds to a morphism `L (R c) ⟶ c`. So `L b` is zero as soon as
`R (L b)` is zero, and `R c` is zero as soon as `L (R c)` is zero.

Likewise, if `L b` is zero then every morphism `b ⟶ R c` is zero, since it corresponds to a
morphism `L b ⟶ c`.

For two adjunctions, the same holds for the composites. In a recollement with `j_! ⊣ j* ⊣ j_*` and
`i* ⊣ i_* ⊣ i!`, the relation `j* i_* = 0` gives `i* j_! = 0` and `i! j_* = 0` in this way.

## Main results

* `CategoryTheory.Adjunction.eq_zero_of_isZero_right_obj`: a morphism `L b ⟶ c` is zero if `R c` is
  zero.
* `CategoryTheory.Adjunction.eq_zero_of_isZero_left_obj`: a morphism `b ⟶ R c` is zero if `L b` is
  zero.
* `CategoryTheory.Adjunction.isZero_left_obj`: `L b` is zero if `R (L b)` is zero.
* `CategoryTheory.Adjunction.isZero_right_obj`: `R c` is zero if `L (R c)` is zero.
* `CategoryTheory.Adjunction.eq_zero_of_isZero_obj`: every morphism `b ⟶ R c` is zero if `L b`
  is zero.
* `CategoryTheory.Adjunction.isZero_comp_left_obj`: for `F ⊣ G` and `L ⊣ R` with `G R = 0`, the
  composite `L F` is zero.
* `CategoryTheory.Adjunction.isZero_comp_right_obj`: for `G ⊣ H` and `R ⊣ S` with `G R = 0`, the
  composite `S H` is zero.
* `CategoryTheory.Adjunction.comp_unit_app_eq_zero_iff`: for `L ⊣ R` with `L` preserving zero
  morphisms, `f ≫ adj.unit.app Y = 0` iff `L.map f = 0`.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {B C : Type*} [Category* B] [Category* C] {L : B ⥤ C} {R : C ⥤ B}

/-- For an adjunction `L ⊣ R` whose left adjoint preserves zero morphisms, postcomposing `f` with
the unit vanishes if and only if `L` sends `f` to zero. -/
theorem comp_unit_app_eq_zero_iff [HasZeroMorphisms B] [HasZeroMorphisms C]
    [L.PreservesZeroMorphisms] (adj : L ⊣ R) {X Y : B} (f : X ⟶ Y) :
    f ≫ adj.unit.app Y = 0 ↔ L.map f = 0 := by
  rw [← adj.unit_naturality f, adj.unit_comp_map_eq_iff, L.map_zero, zero_comp]

/-- Every morphism from `L b` to an object killed by `R` is zero. -/
theorem eq_zero_of_isZero_right_obj [HasZeroMorphisms C] (adj : L ⊣ R) {b : B} {c : C}
    (hc : IsZero (R.obj c)) (f : L.obj b ⟶ c) : f = 0 :=
  (adj.homEquiv b c).injective (hc.eq_of_tgt _ _)

/-- Every morphism from an object killed by `L` to `R c` is zero. -/
theorem eq_zero_of_isZero_left_obj [HasZeroMorphisms B] (adj : L ⊣ R) {b : B} {c : C}
    (hb : IsZero (L.obj b)) (f : b ⟶ R.obj c) : f = 0 :=
  (adj.homEquiv b c).symm.injective (hb.eq_of_src _ _)

/-- For an adjunction `L ⊣ R`, the object `L b` is zero if `R (L b)` is zero. -/
theorem isZero_left_obj [HasZeroMorphisms C] (adj : L ⊣ R) (b : B)
    (h : IsZero (R.obj (L.obj b))) : IsZero (L.obj b) :=
  (IsZero.iff_id_eq_zero _).2 (adj.eq_zero_of_isZero_right_obj h _)

/-- For an adjunction `L ⊣ R`, the object `R c` is zero if `L (R c)` is zero. -/
theorem isZero_right_obj [HasZeroMorphisms B] (adj : L ⊣ R) (c : C)
    (h : IsZero (L.obj (R.obj c))) : IsZero (R.obj c) :=
  (IsZero.iff_id_eq_zero _).2 (adj.eq_zero_of_isZero_left_obj h _)

/-- For an adjunction `L ⊣ R`, every morphism `b ⟶ R c` is zero if `L b` is zero: it corresponds
to a morphism `L b ⟶ c`, which factors through `L` applied to `0 : b ⟶ b`. -/
theorem eq_zero_of_isZero_obj [HasZeroMorphisms B] (adj : L ⊣ R) {b : B} (hb : IsZero (L.obj b))
    {c : C} (f : b ⟶ R.obj c) : f = 0 := by
  have h : (adj.homEquiv b c).symm f = L.map 0 ≫ (adj.homEquiv b c).symm f := by
    rw [← hb.eq_of_src (𝟙 _) (L.map 0), Category.id_comp]
  rw [← (adj.homEquiv b c).apply_symm_apply f, h, adj.homEquiv_naturality_left, zero_comp]

variable {D U Z : Type*} [Category* D] [Category* U] [Category* Z] [HasZeroMorphisms Z]

/-- Let `F ⊣ G` and `L ⊣ R` with `G (R z)` zero for each `z`. Then `L (F u)` is zero for each `u`.
In a recollement this is `i* j_! = 0`. -/
theorem isZero_comp_left_obj {F : U ⥤ D} {G : D ⥤ U} {L : D ⥤ Z} {R : Z ⥤ D} (adj₁ : F ⊣ G)
    (adj₂ : L ⊣ R) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) : IsZero (L.obj (F.obj u)) :=
  (adj₁.comp adj₂).isZero_left_obj u (hGR _)

/-- Let `G ⊣ H` and `R ⊣ S` with `G (R z)` zero for each `z`. Then `S (H u)` is zero for each `u`.
In a recollement this is `i! j_* = 0`. -/
theorem isZero_comp_right_obj {G : D ⥤ U} {H : U ⥤ D} {R : Z ⥤ D} {S : D ⥤ Z} (adj₁ : G ⊣ H)
    (adj₂ : R ⊣ S) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) : IsZero (S.obj (H.obj u)) :=
  (adj₂.comp adj₁).isZero_right_obj u (hGR _)

end CategoryTheory.Adjunction
