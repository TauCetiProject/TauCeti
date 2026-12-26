/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Topology.Sets.Closeds
import TauCeti.Topology.Sets.Closeds

/-!
# Opens of a scheme over a base

For a scheme `T` over `S`, an open `W` of `T` is a scheme over `S` through `W ⟶ T ⟶ S`, and its
inclusion is a morphism over `S`. This file packages these as the functor
`AlgebraicGeometry.Scheme.overOpensFunctor`, its values `AlgebraicGeometry.Scheme.overOpens` and
the inclusions `AlgebraicGeometry.Scheme.overOpensι`. A morphism `f : T' ⟶ T` over `S` with
`f⁻¹ Z ⊆ Z'` for closed subsets `Z ⊆ T` and `Z' ⊆ T'` restricts to the complements,
`AlgebraicGeometry.Scheme.overComplMap : T' ∖ Z' ⟶ T ∖ Z`.

## Main declarations

* `AlgebraicGeometry.Scheme.overOpensFunctor`: the opens of `T` as schemes over `S`;
* `AlgebraicGeometry.Scheme.overOpens T W` and `AlgebraicGeometry.Scheme.overOpensι T W`: the open
  `W` of `T` as a scheme over `S`, with its inclusion into `T`;
* `AlgebraicGeometry.Scheme.overComplMap`: the restriction `T' ∖ Z' ⟶ T ∖ Z` of a morphism
  `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The opens `U` of a scheme `X` over `S`, as schemes over `S` through the inclusion
`U ⟶ X`, with the inclusions of opens as morphisms: Mathlib's `Scheme.restrictFunctor` followed by
composition with the structure morphism of `X`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def overOpensFunctor (X : Over S) : X.left.Opens ⥤ Over S :=
  X.left.restrictFunctor ⋙ Over.map X.hom

/-- An open subscheme `W` of an `S`-scheme `T`, as an `S`-scheme through `W ⟶ T ⟶ S`: the value
of `overOpensFunctor T` at `W` (`overOpensFunctor_obj`). -/
abbrev overOpens (T : Over S) (W : T.left.Opens) : Over S :=
  Over.mk (W.ι ≫ T.hom)

/-- The inclusion of an open subscheme of an `S`-scheme, as a morphism of `S`-schemes. -/
abbrev overOpensι (T : Over S) (W : T.left.Opens) : overOpens T W ⟶ T :=
  Over.homMk W.ι

/-- The values of `overOpensFunctor T` are the open subschemes `overOpens T W`. -/
lemma overOpensFunctor_obj (T : Over S) (W : T.left.Opens) :
    (overOpensFunctor T).obj W = overOpens T W :=
  (rfl)

instance (T : Over S) (W : T.left.Opens) : IsOpenImmersion (overOpensι T W).left :=
  inferInstanceAs (IsOpenImmersion W.ι)

instance (T : Over S) (W : T.left.Opens) : Mono (overOpensι T W) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono W.ι))

/-- If a morphism of schemes `f` maps the complement of a closed subset `Z'` of its source into the
complement of a closed subset `Z` of its target, that is if `f⁻¹ Z ⊆ Z'`, then the complement of
`Z'` lies in the preimage of the complement of `Z`. -/
lemma compl_le_preimage_compl {X Y : Scheme.{u}} (f : X ⟶ Y) {Z' : Closeds X} {Z : Closeds Y}
    (h : f ⁻¹' Z ⊆ Z') : Z'.compl ≤ f ⁻¹ᵁ Z.compl := fun _ hx ↦
  Closeds.mem_compl.2 fun hfx ↦ Closeds.mem_compl.1 hx (h hfx)

section complMap

variable {T' T : Over S} (f : T' ⟶ T) {Z' : Closeds T'.left} {Z : Closeds T.left}
  (h : f.left ⁻¹' Z ⊆ Z')

/-- For a morphism `f : T' ⟶ T` of `S`-schemes and closed subsets `Z ⊆ T` and `Z' ⊆ T'` with
`f⁻¹ Z ⊆ Z'`, the restriction `T' ∖ Z' ⟶ T ∖ Z` of `f`. -/
noncomputable def overComplMap : overOpens T' Z'.compl ⟶ overOpens T Z.compl :=
  Over.homMk (f.left.resLE Z.compl Z'.compl (compl_le_preimage_compl f.left h)) (by
    dsimp only [overOpens, Over.mk_hom]
    rw [Hom.resLE_comp_ι_assoc, Over.w])

@[reassoc (attr := simp)]
lemma overComplMap_comp_overOpensι :
    overComplMap f h ≫ overOpensι T Z.compl = overOpensι T' Z'.compl ≫ f := by
  ext1
  simp only [Over.comp_left, overComplMap, overOpensι, Over.homMk_left]
  rw [Hom.resLE_comp_ι]

@[simp]
lemma overComplMap_id (h : Over.Hom.left (𝟙 T) ⁻¹' Z ⊆ Z) : overComplMap (𝟙 T) h = 𝟙 _ := by
  rw [← cancel_mono (overOpensι T Z.compl), overComplMap_comp_overOpensι, Category.id_comp,
    Category.comp_id]

@[reassoc (attr := simp)]
lemma overComplMap_comp {T'' : Over S} (g : T'' ⟶ T') {Z'' : Closeds T''.left}
    (h' : g.left ⁻¹' Z' ⊆ Z'') :
    overComplMap g h' ≫ overComplMap f h =
      overComplMap (g ≫ f) (by intro x hx; exact h' (h (by simpa using hx))) := by
  rw [← cancel_mono (overOpensι T Z.compl), Category.assoc, overComplMap_comp_overOpensι,
    overComplMap_comp_overOpensι_assoc, overComplMap_comp_overOpensι]

end complMap

/-- The inclusion of an open `V` of an `S`-scheme `T` pulls a closed subset `Z ⊆ T` back to its
trace `Z ∩ V` on `V`, the closed subset `Z.preimage V.ι.continuous` of `V`. -/
lemma preimage_overOpensι_subset {T : Over S} (Z : Closeds T.left) (V : T.left.Opens) :
    (overOpensι T V).left ⁻¹' Z ⊆ (Z.preimage V.ι.continuous : Set V) := by
  simp

/-- For closed subsets `Z' ⊆ Z` of an `S`-scheme `T`, the identity of `T` pulls `Z'` back into `Z`.
-/
lemma preimage_id_subset {T : Over S} {Z' Z : Closeds T.left} (hZ : (Z' : Set T.left) ⊆ Z) :
    Over.Hom.left (𝟙 T) ⁻¹' Z' ⊆ Z := by
  intro x hx
  exact hZ (by simpa using hx)

end AlgebraicGeometry.Scheme
