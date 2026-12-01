/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
the glued ordinal have just one vertex.

In the finite-ordinal models of the walking adjunction, the first factor models
a path from minus to plus, and the second a path from plus to minus. Reversing
these two factors gives the ordinal operation for composing the mixed paths
from plus through minus back to plus: the resulting ordinal has `n + m + 1`
vertices, corresponding to that many repetitions of the left-right loop.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

/-- The inclusion of the first ordinal into their endpoint gluing. -/
def gluingInl (X : SimplexCategory) (Y : SimplexCategory) :
    X ⟶ ⦋X.len + Y.len⦌ :=
  Hom.mk ⟨fun i ↦ ⟨i.val, by dsimp; omega⟩, fun _ _ h ↦ h⟩

/-- The inclusion of the second ordinal into their endpoint gluing. -/
def gluingInr (X : SimplexCategory) (Y : SimplexCategory) :
    Y ⟶ ⦋X.len + Y.len⦌ :=
  Hom.mk ⟨fun i ↦ ⟨X.len + i.val, by dsimp; omega⟩, fun _ _ h ↦ Nat.add_le_add_left h _⟩

@[simp]
theorem gluingInl_apply (X : SimplexCategory) (Y : SimplexCategory) (i : Fin (X.len + 1)) :
    (gluingInl X Y).toOrderHom i = ⟨i.val, by dsimp; omega⟩ := (rfl)

@[simp]
theorem gluingInr_apply (X : SimplexCategory) (Y : SimplexCategory) (i : Fin (Y.len + 1)) :
    (gluingInr X Y).toOrderHom i = ⟨X.len + i.val, by dsimp; omega⟩ := (rfl)

/-- The last vertex of the first factor is the first vertex of the second. -/
theorem gluingInl_last_eq_gluingInr_zero (X : SimplexCategory) (Y : SimplexCategory) :
    (gluingInl X Y).toOrderHom (Fin.last _) = (gluingInr X Y).toOrderHom 0 := by
  ext
  simp

/-- Maps out of the glued ordinal are determined by their two restrictions. -/
theorem gluing_hom_ext {X : SimplexCategory} {Y : SimplexCategory} {Z : SimplexCategory}
    {f g : ⦋X.len + Y.len⦌ ⟶ Z}
    (hl : gluingInl X Y ≫ f = gluingInl X Y ≫ g)
    (hr : gluingInr X Y ≫ f = gluingInr X Y ≫ g) : f = g := by
  apply Hom.ext
  apply DFunLike.ext
  intro i
  by_cases hi : i.val ≤ X.len
  · have h := congrArg (fun k ↦ k.toOrderHom ⟨i.val, by omega⟩) hl
    simpa using h
  · have hi' := i.isLt
    simp only [len_mk] at hi'
    have h := congrArg (fun k ↦ k.toOrderHom ⟨i.val - X.len, by omega⟩) hr
    have he : X.len + (i.val - X.len) = i.val := by omega
    simpa [he] using h

end SimplexCategory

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

end TauCeti.SimplexCategory.EndpointGluing
