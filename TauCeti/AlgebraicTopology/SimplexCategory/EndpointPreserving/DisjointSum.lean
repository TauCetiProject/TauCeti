/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Disjoint ordinal sum with both endpoints preserved

The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. The resulting functor `botTopOrdinalSum` takes `⦋n⦌, ⦋m⦌` to
`⦋n + m + 1⦌`. Its two blocks remain disjoint, including when either factor is
`⦋0⦌`. Restriction to the two blocks characterizes the resulting map.

This is the finite-ordinal operation for composing a top-preserving and a
bottom-preserving hom in the walking adjunction, with output in the interval
model of its negative endomorphisms. Diagrammatic composition reverses the
order of the factors: the bottom-preserving factor forms the first block.
The identification with walking-adjunction cells is separate from this
construction.

The underlying ordinal sum is Robin Carlier's monoidal structure on
`AugmentedSimplexCategory` in Mathlib; no new monotone-map construction is needed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory

/-- The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. -/
lemma preservesEndpoints_tensorHomOf
    {X Y : BotPreserving} {Z W : TopPreserving} (f : X ⟶ Y) (g : Z ⟶ W) :
    preservesEndpoints (tensorHomOf f.hom g.hom) := by
  rw [preservesEndpoints_iff, preservesBot_iff, preservesTop_iff]
  constructor
  · have h : inl' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        f.hom ≫ inl' Y.obj W.obj :=
      inl_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₀ := congrArg (fun k ↦ k.toOrderHom 0) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      BotPreserving.hom_toOrderHom_zero] at h₀
    convert h₀ using 2 <;>
      simp [inl'_eval, Fin.ext_iff]
  · have h : inr' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        g.hom ≫ inr' Y.obj W.obj :=
      inr_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₁ := congrArg (fun k ↦ k.toOrderHom (Fin.last Z.obj.len)) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      TopPreserving.hom_toOrderHom_last] at h₁
    convert h₁ using 2 <;>
      simp [inr'_eval, Fin.ext_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Disjoint ordinal sum, with the bottom-preserving factor first and the
top-preserving factor second, as a functor to endpoint-preserving ordinals. -/
-- The body is exposed because vertex types in the computation formulas depend
-- on the dimension of the output ordinal.
@[expose]
def botTopOrdinalSum : BotPreserving × TopPreserving ⥤ EndpointPreserving where
  obj X := ⟨tensorObjOf X.1.obj X.2.obj⟩
  map f := ⟨tensorHomOf f.1.hom f.2.hom, preservesEndpoints_tensorHomOf f.1 f.2⟩
  map_id X := by
    apply WideSubcategory.hom_ext
    exact tensor_id (WithInitial.of X.1.obj) (WithInitial.of X.2.obj)
  map_comp {X Y Z} f g := by
    apply WideSubcategory.hom_ext
    exact (tensorHom_comp_tensorHom
      (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
      (z₁ := WithInitial.of Z.1.obj) (x₂ := WithInitial.of X.2.obj)
      (y₂ := WithInitial.of Y.2.obj) (z₂ := WithInitial.of Z.2.obj)
      f.1.hom f.2.hom g.1.hom g.2.hom).symm

@[simp]
lemma botTopOrdinalSum_obj (X : BotPreserving × TopPreserving) :
    botTopOrdinalSum.obj X = EndpointPreserving.mk (X.1.obj.len + X.2.obj.len + 1) :=
  (rfl)

-- Keep sums folded during simplification so the block-restriction rules apply.
lemma botTopOrdinalSum_map_hom {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    (botTopOrdinalSum.map f).hom = tensorHomOf f.1.hom f.2.hom :=
  (rfl)

/-- Restricting the disjoint sum to its first block recovers the bottom-preserving map. -/
@[reassoc, simp]
lemma inl_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inl' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.1.hom ≫ inl' Y.1.obj Y.2.obj :=
  inl_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- Restricting the disjoint sum to its second block recovers the top-preserving map. -/
@[reassoc, simp]
lemma inr_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inr' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.2.hom ≫ inr' Y.1.obj Y.2.obj :=
  inr_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- A map between the output ordinals is the disjoint sum of two given maps
exactly when its restrictions to both blocks are those maps followed by the
respective inclusions. -/
lemma eq_botTopOrdinalSum_map_iff {X Y : BotPreserving × TopPreserving}
    (h : botTopOrdinalSum.obj X ⟶ botTopOrdinalSum.obj Y) (f : X ⟶ Y) :
    h = botTopOrdinalSum.map f ↔
      inl' X.1.obj X.2.obj ≫ h.hom = f.1.hom ≫ inl' Y.1.obj Y.2.obj ∧
      inr' X.1.obj X.2.obj ≫ h.hom = f.2.hom ≫ inr' Y.1.obj Y.2.obj := by
  constructor
  · rintro rfl
    exact ⟨inl_comp_botTopOrdinalSum_map f, inr_comp_botTopOrdinalSum_map f⟩
  · rintro ⟨hl, hr⟩
    apply WideSubcategory.hom_ext
    exact tensorObj_hom_ext
      (x := WithInitial.of X.1.obj) (y := WithInitial.of X.2.obj)
      (z := WithInitial.of (tensorObjOf Y.1.obj Y.2.obj)) h.hom
      (botTopOrdinalSum.map f).hom
      (hl.trans (inl_comp_botTopOrdinalSum_map f).symm)
      (hr.trans (inr_comp_botTopOrdinalSum_map f).symm)

end TauCeti.SimplexCategory
