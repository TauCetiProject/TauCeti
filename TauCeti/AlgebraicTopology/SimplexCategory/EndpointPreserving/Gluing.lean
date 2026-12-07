/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Gluing finite ordinals at a common endpoint

Gluing the greatest vertex of `⦋n⦌` to the least vertex of `⦋m⦌` gives `⦋n + m⦌`.
A greatest-vertex-preserving map on the first factor and a least-vertex-preserving
map on the second factor induce a monotone map on the glued ordinal. This defines
`EndpointGluing.functor : TopPreserving × BotPreserving ⥤ SimplexCategory`.

The two inclusions cover the glued ordinal and agree at the gluing vertex. The
map of `EndpointGluing.functor` is characterized by its restrictions to these inclusions.
Singleton ordinals are allowed on either side, including when both factors and
the glued ordinal have just one vertex. Restricting the first map to preserve
both endpoints gives `intervalBot : EndpointPreserving × BotPreserving ⥤ BotPreserving`;
restricting the second gives `topInterval : TopPreserving × EndpointPreserving ⥤ TopPreserving`.
These are the gluing operations for composition with a negative endomorphism
in the two mixed hom-categories. The singleton interval acts as the identity.

For `EndpointGluing.functor` in the finite-ordinal models of the walking adjunction,
the first factor models a path from minus to plus, and the second a path from
plus to minus. Reversing
these two factors gives the ordinal operation for composing the mixed paths
from plus through minus back to plus: the resulting ordinal has `n + m + 1`
vertices, corresponding to that many repetitions of the left-right loop.
The same reversal of factor order applies to `intervalBot` for paths from plus
through minus to minus, and to `topInterval` for paths from minus through minus
to plus. Identifying these ordinal operations with pasting of walking-adjunction
cells is separate from constructing the functors here.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.SimplexCategory.EndpointGluing

open _root_.SimplexCategory

private def mapOrderHom {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Fin (X.obj.len + Y.obj.len + 1) →o Fin (X'.obj.len + Y'.obj.len + 1) where
  toFun i := if h : i.val ≤ X.obj.len then
      ⟨(f.hom.toOrderHom ⟨i.val, by omega⟩).val, by
        have := (f.hom.toOrderHom ⟨i.val, by omega⟩).isLt
        omega⟩
    else
      ⟨X'.obj.len + (g.hom.toOrderHom ⟨i.val - X.obj.len, by omega⟩).val, by
        have := (g.hom.toOrderHom ⟨i.val - X.obj.len, by omega⟩).isLt
        omega⟩
  monotone' := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact f.hom.toOrderHom.monotone (by simpa using hij)
    · have := (f.hom.toOrderHom ⟨i.val, by omega⟩).isLt
      have := (g.hom.toOrderHom ⟨j.val - X.obj.len, by omega⟩).isLt
      apply Fin.le_def.mpr
      dsimp
      omega
    · exact False.elim (by have := Fin.le_def.mp hij; omega)
    · apply Nat.add_le_add_left
      exact g.hom.toOrderHom.monotone (by
        apply Fin.le_def.mpr
        exact Nat.sub_le_sub_right (Fin.le_def.mp hij) _)

private theorem mapOrderHom_inl {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (i : Fin (X.obj.len + 1)) :
    mapOrderHom f g ((gluingInl X.obj Y.obj).toOrderHom i) =
      (gluingInl X'.obj Y'.obj).toOrderHom (f.hom.toOrderHom i) := by
  rw [gluingInl_apply]
  unfold mapOrderHom
  -- Normalize the simplex dimension in the order-map coercion.
  erw [OrderHom.coe_mk]
  simp [Nat.le_of_lt_succ i.isLt]

private theorem mapOrderHom_inr {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (i : Fin (Y.obj.len + 1)) :
    mapOrderHom f g ((gluingInr X.obj Y.obj).toOrderHom i) =
      (gluingInr X'.obj Y'.obj).toOrderHom (g.hom.toOrderHom i) := by
  by_cases hi : i = 0
  · subst i
    rw [gluingInr_apply]
    unfold mapOrderHom
    -- Normalize the simplex dimension in the order-map coercion.
    erw [OrderHom.coe_mk]
    simp only [Fin.val_zero, Nat.add_zero]
    -- Simplifying the vertex leaves a definitionally equal decidability instance.
    erw [dite_eq_left le_rfl]
    apply Fin.ext
    simp only [BotPreserving.hom_toOrderHom_zero, gluingInr_apply, Fin.val_zero, Nat.add_zero]
    exact congrArg Fin.val (TopPreserving.hom_toOrderHom_last f)
  · rw [gluingInr_apply]
    unfold mapOrderHom
    -- Normalize the simplex dimension in the order-map coercion.
    erw [OrderHom.coe_mk]
    simp [hi]

/-- The monotone map induced by gluing the last vertex of the top-preserving
map to the first vertex of the bottom-preserving map. -/
def map {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ⦋X.obj.len + Y.obj.len⦌ ⟶ ⦋X'.obj.len + Y'.obj.len⦌ :=
  Hom.mk (mapOrderHom f g)

/-- Restricting the glued map to the first factor recovers its top-preserving map. -/
@[reassoc (attr := simp)]
theorem gluingInl_map {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    gluingInl X.obj Y.obj ≫ map f g = f.hom ≫ gluingInl X'.obj Y'.obj := by
  apply Hom.ext
  apply DFunLike.ext
  intro i
  exact mapOrderHom_inl f g i

/-- Restricting the glued map to the second factor recovers its bottom-preserving map. -/
@[reassoc (attr := simp)]
theorem gluingInr_map {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    gluingInr X.obj Y.obj ≫ map f g = g.hom ≫ gluingInr X'.obj Y'.obj := by
  apply Hom.ext
  apply DFunLike.ext
  intro i
  exact mapOrderHom_inr f g i

/-- On vertices in the first block, the glued map evaluates the top-preserving map. -/
theorem map_toOrderHom_val_of_le {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : Fin ((X.obj.len + Y.obj.len) + 1))
    (hj : j.val ≤ X.obj.len) :
    ((map f g).toOrderHom j).val = (f.hom.toOrderHom ⟨j.val, by omega⟩).val := by
  have h := congrArg (fun k ↦ (k.toOrderHom ⟨j.val, by omega⟩).val) (gluingInl_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, gluingInl_apply] at h
  have hj' : (⟨j.val, by omega⟩ : Fin (X.obj.len + Y.obj.len + 1)) = j := Fin.ext rfl
  rwa [hj'] at h

/-- On vertices at or after the gluing vertex, the glued map evaluates the shifted
bottom-preserving map. -/
theorem map_toOrderHom_val_of_ge {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : Fin ((X.obj.len + Y.obj.len) + 1))
    (hj : X.obj.len ≤ j.val) :
    ((map f g).toOrderHom j).val =
      X'.obj.len + (g.hom.toOrderHom ⟨j.val - X.obj.len, by omega⟩).val := by
  let j₀ : Fin (Y.obj.len + 1) := ⟨j.val - X.obj.len, by omega⟩
  have h := congrArg (fun k ↦ (k.toOrderHom j₀).val) (gluingInr_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, gluingInr_apply] at h
  have hj' : (⟨X.obj.len + j₀.val, by dsimp [j₀]; omega⟩ :
      Fin (X.obj.len + Y.obj.len + 1)) = j := Fin.ext (by dsimp [j₀]; omega)
  rwa [hj'] at h

@[simp]
theorem map_id (X : TopPreserving) (Y : BotPreserving) : map (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  apply gluing_hom_ext <;> simp

@[simp]
theorem map_comp {X X' X'' : TopPreserving} {Y Y' Y'' : BotPreserving}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  apply gluing_hom_ext <;> simp [Category.assoc]

/-- Glue a top-preserving ordinal to a bottom-preserving ordinal at their common
endpoint. Its object has dimension the sum of the two dimensions. The body is
exposed so the vertex types in its restriction formulas compute. -/
@[expose]
def functor : TopPreserving × BotPreserving ⥤ SimplexCategory where
  obj X := ⦋X.1.obj.len + X.2.obj.len⦌
  map fg := map fg.1 fg.2
  map_id X := map_id X.1 X.2
  map_comp fg hk := map_comp fg.1 hk.1 fg.2 hk.2

@[simp]
theorem functor_obj (X : TopPreserving) (Y : BotPreserving) :
    functor.obj (X, Y) = ⦋X.obj.len + Y.obj.len⦌ := (rfl)

@[simp]
theorem functor_map {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    functor.map (X := (X, Y)) (Y := (X', Y')) (f, g) = map f g := (rfl)

/-- The glued map is the unique map with the specified two restrictions. -/
theorem eq_map_iff {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ⦋X.obj.len + Y.obj.len⦌ ⟶ ⦋X'.obj.len + Y'.obj.len⦌) :
    h = map f g ↔
      gluingInl X.obj Y.obj ≫ h = f.hom ≫ gluingInl X'.obj Y'.obj ∧
        gluingInr X.obj Y.obj ≫ h = g.hom ≫ gluingInr X'.obj Y'.obj := by
  constructor
  · rintro rfl
    exact ⟨gluingInl_map f g, gluingInr_map f g⟩
  · rintro ⟨hl, hr⟩
    exact gluing_hom_ext (hl.trans (gluingInl_map f g).symm) (hr.trans (gluingInr_map f g).symm)

/-- The glued map preserves the bottom exactly when its first factor does. -/
@[simp]
theorem preservesBot_map_iff {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    preservesBot (map f g) ↔ preservesBot f.hom := by
  have h := congrArg (fun k ↦ (k.toOrderHom 0).val) (gluingInl_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInl_apply, Fin.val_mk] at h
  have hi : (⟨(0 : Fin (X.obj.len + 1)).val, by omega⟩ :
      Fin (X.obj.len + Y.obj.len + 1)) = 0 := Fin.ext rfl
  rw [hi] at h
  simp only [preservesBot_iff, Fin.ext_iff, Fin.val_zero]
  omega

/-- The glued map preserves the top exactly when its second factor does. -/
@[simp]
theorem preservesTop_map_iff {X X' : TopPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    preservesTop (map f g) ↔ preservesTop g.hom := by
  have h := congrArg (fun k ↦ (k.toOrderHom (Fin.last Y.obj.len)).val)
    (gluingInr_map f g)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInr_apply, Fin.val_mk, Fin.val_last] at h
  have hi : (⟨X.obj.len + (Fin.last Y.obj.len).val, by omega⟩ :
      Fin (X.obj.len + Y.obj.len + 1)) = Fin.last (X.obj.len + Y.obj.len) := Fin.ext rfl
  -- Default-transparency rewriting identifies the wide-category endpoint wrappers.
  erw [hi] at h
  simp only [preservesTop_iff, Fin.ext_iff, Fin.val_last]
  omega

/-- Glue an interval to the left of a bottom-preserving ordinal. Both endpoints
of the interval are preserved, so the glued map still preserves the bottom.
The object map computes to give literal vertex types in the restriction laws. -/
@[expose]
def intervalBot : EndpointPreserving × BotPreserving ⥤ BotPreserving where
  obj X := BotPreserving.mk (X.1.obj.len + X.2.obj.len)
  map fg := ⟨map (X := ⟨_⟩) (X' := ⟨_⟩)
    ⟨fg.1.hom, ((preservesEndpoints_iff _).1 fg.1.property).2⟩ fg.2,
    (preservesBot_map_iff _ _).2 ((preservesEndpoints_iff _).1 fg.1.property).1⟩
  map_id X := WideSubcategory.hom_ext _ (by exact map_id ⟨X.1.obj⟩ X.2)
  map_comp {X Y Z} fg hk := by
    apply WideSubcategory.hom_ext
    exact map_comp
      (X := ⟨X.1.obj⟩) (X' := ⟨Y.1.obj⟩) (X'' := ⟨Z.1.obj⟩)
      ⟨fg.1.hom, ((preservesEndpoints_iff _).1 fg.1.property).2⟩
      ⟨hk.1.hom, ((preservesEndpoints_iff _).1 hk.1.property).2⟩ fg.2 hk.2

/-- Glue an interval to the right of a top-preserving ordinal. Both endpoints
of the interval are preserved, so the glued map still preserves the top.
The object map computes to give literal vertex types in the restriction laws. -/
@[expose]
def topInterval : TopPreserving × EndpointPreserving ⥤ TopPreserving where
  obj X := TopPreserving.mk (X.1.obj.len + X.2.obj.len)
  map fg := ⟨map fg.1 (Y := ⟨_⟩) (Y' := ⟨_⟩)
    ⟨fg.2.hom, ((preservesEndpoints_iff _).1 fg.2.property).1⟩,
    (preservesTop_map_iff _ _).2 ((preservesEndpoints_iff _).1 fg.2.property).2⟩
  map_id X := WideSubcategory.hom_ext _ (by exact map_id X.1 ⟨X.2.obj⟩)
  map_comp {X Y Z} fg hk := by
    apply WideSubcategory.hom_ext
    exact map_comp (Y := ⟨X.2.obj⟩) (Y' := ⟨Y.2.obj⟩) (Y'' := ⟨Z.2.obj⟩) fg.1 hk.1
      ⟨fg.2.hom, ((preservesEndpoints_iff _).1 fg.2.property).1⟩
      ⟨hk.2.hom, ((preservesEndpoints_iff _).1 hk.2.property).1⟩

/-- Gluing adds the dimensions, identifying one endpoint. -/
@[simp]
theorem intervalBot_obj (X : EndpointPreserving) (Y : BotPreserving) :
    intervalBot.obj (X, Y) = BotPreserving.mk (X.obj.len + Y.obj.len) := (rfl)

/-- Gluing adds the dimensions, identifying one endpoint. -/
@[simp]
theorem topInterval_obj (X : TopPreserving) (Y : EndpointPreserving) :
    topInterval.obj (X, Y) = TopPreserving.mk (X.obj.len + Y.obj.len) := (rfl)

/-- The dimension of a bottom-interval gluing is the sum of the dimensions. -/
theorem len_intervalBot_obj (I : EndpointPreserving) (X : BotPreserving) :
    (intervalBot.obj (I, X)).obj.len = I.obj.len + X.obj.len := by
  simp only [intervalBot_obj, len_mk]

/-- The dimension of a top-interval gluing is the sum of the dimensions. -/
theorem len_topInterval_obj (X : TopPreserving) (Y : EndpointPreserving) :
    (topInterval.obj (X, Y)).obj.len = X.obj.len + Y.obj.len := by
  simp only [topInterval_obj, len_mk]

/-- The bottom-preserving gluing has the same underlying map as endpoint gluing. -/
@[simp]
theorem intervalBot_map_hom {X X' : EndpointPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (intervalBot.map (X := (X, Y)) (Y := (X', Y')) (f, g)).hom =
      map (X := ⟨X.obj⟩) (X' := ⟨X'.obj⟩)
        ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ g := (rfl)

/-- The top-preserving gluing has the same underlying map as endpoint gluing. -/
@[simp]
theorem topInterval_map_hom {X X' : TopPreserving} {Y Y' : EndpointPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (topInterval.map (X := (X, Y)) (Y := (X', Y')) (f, g)).hom =
      map f (Y := ⟨Y.obj⟩) (Y' := ⟨Y'.obj⟩)
        ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩ := (rfl)

/-- On vertices in the interval block, `intervalBot.map` evaluates the first factor. -/
theorem intervalBot_map_toOrderHom_val_of_le {I I' : EndpointPreserving} {X X' : BotPreserving}
    (f : I ⟶ I') (g : X ⟶ X') (j : Fin ((intervalBot.obj (I, X)).obj.len + 1))
    (hj : j.val ≤ I.obj.len) :
    ((intervalBot.map (X := (I, X)) (Y := (I', X')) (f, g)).hom.toOrderHom j).val =
      (f.hom.toOrderHom ⟨j.val, by omega⟩).val := by
  rw [intervalBot_map_hom]
  -- `intervalBot` is `@[expose]`, so `(intervalBot.obj (I, X)).obj.len` is definitionally
  -- `I.obj.len + X.obj.len`, matching the vertex domain of `map`.
  exact map_toOrderHom_val_of_le (X := ⟨I.obj⟩) (X' := ⟨I'.obj⟩)
    ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ g j hj

/-- On vertices at or after the gluing vertex, `intervalBot.map` evaluates the shifted
bottom-preserving map. -/
theorem intervalBot_map_toOrderHom_val_of_ge {I I' : EndpointPreserving} {X X' : BotPreserving}
    (f : I ⟶ I') (g : X ⟶ X') (j : Fin ((intervalBot.obj (I, X)).obj.len + 1))
    (hj : I.obj.len ≤ j.val) :
    ((intervalBot.map (X := (I, X)) (Y := (I', X')) (f, g)).hom.toOrderHom j).val =
      I'.obj.len + (g.hom.toOrderHom ⟨j.val - I.obj.len, by
        have := lt_of_lt_of_eq j.isLt (congrArg (· + 1) (len_intervalBot_obj I X))
        omega⟩).val := by
  rw [intervalBot_map_hom]
  -- `intervalBot` is `@[expose]`, so `(intervalBot.obj (I, X)).obj.len` is definitionally
  -- `I.obj.len + X.obj.len`, matching the vertex domain of `map`.
  exact map_toOrderHom_val_of_ge (X := ⟨I.obj⟩) (X' := ⟨I'.obj⟩)
    ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ g j hj

/-- On vertices in the top-preserving block, `topInterval.map` evaluates the first factor. -/
theorem topInterval_map_toOrderHom_val_of_le {X X' : TopPreserving} {I I' : EndpointPreserving}
    (f : X ⟶ X') (g : I ⟶ I') (j : Fin ((topInterval.obj (X, I)).obj.len + 1))
    (hj : j.val ≤ X.obj.len) :
    ((topInterval.map (X := (X, I)) (Y := (X', I')) (f, g)).hom.toOrderHom j).val =
      (f.hom.toOrderHom ⟨j.val, by omega⟩).val := by
  rw [topInterval_map_hom]
  -- `topInterval` is `@[expose]`, so `(topInterval.obj (X, I)).obj.len` is definitionally
  -- `X.obj.len + I.obj.len`, matching the vertex domain of `map`.
  exact map_toOrderHom_val_of_le f (Y := ⟨I.obj⟩) (Y' := ⟨I'.obj⟩)
    ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩ j hj

/-- On vertices at or after the gluing vertex, `topInterval.map` evaluates the shifted
interval map. -/
theorem topInterval_map_toOrderHom_val_of_ge {X X' : TopPreserving} {I I' : EndpointPreserving}
    (f : X ⟶ X') (g : I ⟶ I') (j : Fin ((topInterval.obj (X, I)).obj.len + 1))
    (hj : X.obj.len ≤ j.val) :
    ((topInterval.map (X := (X, I)) (Y := (X', I')) (f, g)).hom.toOrderHom j).val =
      X'.obj.len + (g.hom.toOrderHom ⟨j.val - X.obj.len, by
        have := lt_of_lt_of_eq j.isLt (congrArg (· + 1) (len_topInterval_obj X I))
        omega⟩).val := by
  rw [topInterval_map_hom]
  -- `topInterval` is `@[expose]`, so `(topInterval.obj (X, I)).obj.len` is definitionally
  -- `X.obj.len + I.obj.len`, matching the vertex domain of `map`.
  exact map_toOrderHom_val_of_ge f (Y := ⟨I.obj⟩) (Y' := ⟨I'.obj⟩)
    ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩ j hj

/-- A bottom-preserving map is the glued map exactly when its restrictions
are the given interval and bottom-preserving maps. -/
theorem eq_intervalBot_map_iff {X X' : EndpointPreserving} {Y Y' : BotPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : intervalBot.obj (X, Y) ⟶ intervalBot.obj (X', Y')) :
    h = intervalBot.map (f, g) ↔
      gluingInl X.obj Y.obj ≫ h.hom = f.hom ≫ gluingInl X'.obj Y'.obj ∧
        gluingInr X.obj Y.obj ≫ h.hom = g.hom ≫ gluingInr X'.obj Y'.obj := by
  constructor
  · rintro rfl
    rw [intervalBot_map_hom]
    exact ⟨gluingInl_map _ _, gluingInr_map _ _⟩
  · intro hh
    apply WideSubcategory.hom_ext
    rw [intervalBot_map_hom]
    exact (eq_map_iff (X := ⟨X.obj⟩) (X' := ⟨X'.obj⟩)
      ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ g h.hom).2 hh

/-- A top-preserving map is the glued map exactly when its restrictions
are the given top-preserving and interval maps. -/
theorem eq_topInterval_map_iff {X X' : TopPreserving} {Y Y' : EndpointPreserving}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : topInterval.obj (X, Y) ⟶ topInterval.obj (X', Y')) :
    h = topInterval.map (f, g) ↔
      gluingInl X.obj Y.obj ≫ h.hom = f.hom ≫ gluingInl X'.obj Y'.obj ∧
        gluingInr X.obj Y.obj ≫ h.hom = g.hom ≫ gluingInr X'.obj Y'.obj := by
  constructor
  · rintro rfl
    rw [topInterval_map_hom]
    exact ⟨gluingInl_map _ _, gluingInr_map _ _⟩
  · intro hh
    apply WideSubcategory.hom_ext
    rw [topInterval_map_hom]
    exact (eq_map_iff f (Y := ⟨Y.obj⟩) (Y' := ⟨Y'.obj⟩)
      ⟨g.hom, ((preservesEndpoints_iff _).1 g.property).1⟩ h.hom).2 hh

/-- The singleton interval is a left unit on bottom-preserving ordinal objects. -/
theorem intervalBot_obj_zero (Y : BotPreserving) :
    intervalBot.obj (EndpointPreserving.mk 0, Y) = Y := by
  apply WideSubcategory.ext
  simp only [intervalBot_obj, BotPreserving.mk, Nat.zero_add, mk_len]

/-- The singleton interval is a right unit on top-preserving ordinal objects. -/
theorem topInterval_obj_zero (X : TopPreserving) :
    topInterval.obj (X, EndpointPreserving.mk 0) = X := by
  apply WideSubcategory.ext
  simp only [topInterval_obj, TopPreserving.mk, Nat.add_zero, mk_len]

/-- Gluing the singleton interval on the left fixes every bottom-preserving
map, as an equality of functors. -/
theorem intervalBot_zero :
    ((Functor.const BotPreserving).obj (EndpointPreserving.mk 0)).prod'
      (𝟭 BotPreserving) ⋙ intervalBot = 𝟭 BotPreserving := by
  refine CategoryTheory.Functor.ext intervalBot_obj_zero fun X Y f ↦ ?_
  apply (wideSubcategoryInclusion preservesBot).map_injective
  -- Transport through the inclusion before reducing its map to the underlying morphism.
  simp only [Functor.map_comp, eqToHom_map]
  simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map,
    wideSubcategoryInclusion.map, intervalBot_map_hom]
  have h := gluingInr_map (𝟙 (TopPreserving.mk 0)) f
  simp only [gluingInr_mk_zero_left, eqToHom_comp_iff] at h
  exact h

/-- Gluing the singleton interval on the right fixes every top-preserving
map, as an equality of functors. -/
theorem topInterval_zero :
    (𝟭 TopPreserving).prod'
      ((Functor.const TopPreserving).obj (EndpointPreserving.mk 0)) ⋙ topInterval =
        𝟭 TopPreserving := by
  refine CategoryTheory.Functor.ext topInterval_obj_zero fun X Y f ↦ ?_
  apply (wideSubcategoryInclusion preservesTop).map_injective
  -- Transport through the inclusion before reducing its map to the underlying morphism.
  simp only [Functor.map_comp, eqToHom_map]
  simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map,
    wideSubcategoryInclusion.map, topInterval_map_hom]
  have h := gluingInl_map f (𝟙 (BotPreserving.mk 0))
  simp only [gluingInl_mk_zero_right, eqToHom_comp_iff] at h
  exact h

end TauCeti.SimplexCategory.EndpointGluing
