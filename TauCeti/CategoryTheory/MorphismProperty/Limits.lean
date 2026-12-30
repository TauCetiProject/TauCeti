/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Whiskering
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Base changes of base changes

Let `P` be a property of morphisms stable under base change. If the base change
`pullback.snd f k` of `f` along `k` has `P`, then so does every further base change of `f` along a
morphism factoring through `k`: this file records the forms of this used when reducing a property
of morphisms of schemes to an affine base. Mathlib's `MorphismProperty.pullback_snd` is the case
where `f` itself has `P`. If `P` is moreover stable under composition, then the product of two
morphisms of `Over S` has `P` on underlying morphisms whenever both factors do and the source,
target, and intermediate binary products exist. The same holds for the composite `f ≫ Δ_g` of `f`
with the diagonal of `g` whenever `f` and the diagonal of `f ≫ g` have the property, and for the
map `A₁ ×_B A₂ ⟶ X₁ ×_Z X₂` between fibre products over different bases whenever `A₁ ⟶ X₁` and
`A₂ ⟶ X₂ ×_Z B` have the property.
The arrow comparisons also identify successive base changes and base-changed diagonals.

The file also states Mathlib's `MorphismProperty.IsStableUnderCobaseChangeAgainst` and
`MorphismProperty.IsStableUnderBaseChangeAgainst` on pushout and pullback squares, and shows that
passing to opposite categories exchanges the two and that both pass to inverse images under
functors preserving the relevant pushouts or pullbacks.

## Main results

* For a multiplicative class with right cancellation, if pullbacks of two arrows in the
  class exist and both projections belong to the class, the wide subcategory has pullbacks.
  The inclusion preserves them (`hasPullbacks_wideSubcategory` and
  `preservesLimitsOfShape_wideSubcategoryInclusion`).
* `CategoryTheory.MorphismProperty.isStableUnderCobaseChangeAgainst_iff`,
  `CategoryTheory.MorphismProperty.isStableUnderBaseChangeAgainst_iff`: stability under cobase
  change (base change) against `P'`, stated on pushout (pullback) squares.
* `CategoryTheory.MorphismProperty.isStableUnderCobaseChangeAgainst_op_iff`,
  `CategoryTheory.MorphismProperty.isStableUnderBaseChangeAgainst_op_iff`: `P.op` is stable under
  cobase change against `P'.op` exactly when `P` is stable under base change against `P'`, and
  dually; the corresponding `op` and `unop` instances follow.
* `CategoryTheory.MorphismProperty.IsStableUnderCobaseChangeAgainst.inverseImage`,
  `CategoryTheory.MorphismProperty.IsStableUnderBaseChangeAgainst.inverseImage`: the inverse
  images of `P` and `P'` under a functor preserving the pushouts (pullbacks) of spans (cospans)
  with legs in `P` and `P'` inherit stability under cobase change (base change).
* `CategoryTheory.MorphismProperty.IsStableUnderBaseChangeAgainst.of_isIso`: if `P` and `P'`
  contain identities and `P` is stable under base change against `P'`, then every isomorphism has
  `P`.
* `CategoryTheory.MorphismProperty.pullback_snd_comp`: `P (pullback.snd f k)` implies
  `P (pullback.snd f (e ≫ k))`; `pullback_snd_of_comp_eq` is the same for a morphism equal to
  `e ≫ k`.
* `CategoryTheory.MorphismProperty.pullback_fst_comp`: `P (pullback.fst k f)` implies
  `P (pullback.fst (e ≫ k) f)`, the same with the factors of the pullback swapped.
* `CategoryTheory.MorphismProperty.pullback_snd_pullback_fst_comp`: the base change of `f` along
  `Y ×_S T ⟶ Y` passes its property to the base change along `Y ×_S T' ⟶ Y` for any `T' ⟶ T`.
* `CategoryTheory.MorphismProperty.pullback_snd_pullback_snd`: `P (pullback.snd f k)` implies
  `P (pullback.snd (pullback.snd f v) a)` whenever `a ≫ v` factors through `k`.
* `CategoryTheory.MorphismProperty.pullback_snd_pullback_fst_of_isPullback`: transfer a
  property from a map between chosen pullbacks to any further base change.
* `CategoryTheory.MorphismProperty.pullbackLift_comp_of_isPullback`: a property stable under base
  change and composition passes to the map `A₁ ×_B A₂ ⟶ X₁ ×_Z X₂` when `A₁ ⟶ X₁` and
  `A₂ ⟶ X₂ ×_Z B` have it.
* `CategoryTheory.MorphismProperty.pullback_snd_comp_of_iterated_pullback`: a property invariant
  under isomorphism passes from an iterated pullback to the pullback along the composite.
* `CategoryTheory.MorphismProperty.overPullbackMap_comp_iff`: an isomorphism-invariant
  property holds for successive base changes exactly when it holds for the composite.
* `CategoryTheory.MorphismProperty.overPullbackMap_homMk_iff`: the base change along `t` of
  `q : X ⟶ Y`, viewed as a morphism `Over.mk q ⟶ Over.mk (𝟙 Y)`, has an isomorphism-invariant
  property exactly when `pullback.snd q t` does.
* `CategoryTheory.MorphismProperty.exists_overPullback_comp_iff`: existence of a morphism
  satisfying the property is equivalent for composite and successive base changes.
* `CategoryTheory.MorphismProperty.overPullbackMap_comp`: base change of an over-category
  morphism along `b` passes the property to base change along `a ≫ b`.
* `CategoryTheory.MorphismProperty.overPullback_diagonal_iff`: the base change of a diagonal
  has the property exactly when the diagonal of the base-changed morphism does.
* `CategoryTheory.MorphismProperty.pullbackMap_iff_overPullbackMap`: the two presentations
  of a base-changed morphism satisfy the same isomorphism-invariant properties.
* `CategoryTheory.MorphismProperty.exists_overPullbackMap_of_pullbackMap`: for a property
  invariant under isomorphism, inheritance from a cone leg to a transition map transfers from
  base-first pullbacks to the over category.
* `CategoryTheory.MorphismProperty.pullback_snd_comp_left`: if `P` is moreover stable under
  composition, `P e` and `P (pullback.snd f k)` imply `P (pullback.snd (e ≫ f) k)`.
* `CategoryTheory.MorphismProperty.prod_map_left`: if `P` is moreover stable under composition,
  `P f.left` and `P g.left` imply `P (prod.map f g).left` for morphisms `f` and `g` of `Over S`,
  assuming the source, target, and intermediate binary products exist.
* `CategoryTheory.MorphismProperty.comp_diagonal`: if `P` is moreover stable under composition,
  `P f` and `P Δ_{f ≫ g}` imply `P (f ≫ Δ_g)`.
* `CategoryTheory.MorphismProperty.diagonal_hasOfPostcompProperty`: `P Δ_{f ≫ g}` implies `P Δ_f`.
* `CategoryTheory.MorphismProperty.diagonal_iff_diag`: for `f : X ⟶ Y` with `Y` terminal, `P Δ_f`
  says that `P` holds for the diagonal `X ⟶ X ⨯ X`.
* `CategoryTheory.MorphismProperty.mem_iff_diagonal_mem_of_isPullback`: a morphism to a pullback
  whose two components are isomorphisms satisfies `P` exactly when the diagonal does.
* `CategoryTheory.MorphismProperty.diagonal_mem_of_hasOfPostcompProperty`: right cancellation gives
  the condition on diagonals, for a class that contains the identities.
* `CategoryTheory.MorphismProperty.hasOfPostcompProperty_iff_forall_diagonal`: if `P` is moreover
  multiplicative, `Q` is stable under base change along its own morphisms, each morphism of `Q` has
  a pullback along itself, and the pullbacks of morphisms of `Q` along morphisms of `P` exist, right
  cancellation of `P` along `Q` means that `P` contains the diagonals of the morphisms of `Q`.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] {P : MorphismProperty C}
  {X Y W W' : C}

/-- The pullback of an isomorphism along every morphism exists. -/
instance : (isomorphisms C).HasPullbacks :=
  ⟨fun {_ _ _ f} g (_ : IsIso f) ↦ hasPullback_of_left_iso f g⟩

attribute [local instance] hasPullback_symmetry in
/-- The pullback map with the base first and the base change in the over category satisfy
the same properties invariant under arrow isomorphisms. -/
theorem pullbackMap_iff_overPullbackMap (P : MorphismProperty C) [P.RespectsIso]
    {S T : C} (t : T ⟶ S) [HasPullbacksAlong t] {X Y : Over S} (f : X ⟶ Y) :
    P (pullback.map t X.hom t Y.hom (𝟙 _) f.left (𝟙 _) (by simp) (by simp)) ↔
      P ((Over.pullback t).map f).left :=
  P.arrow_mk_iso_iff (Over.pullbackMapIso t f)

/-- Let `c` be a cone over `D` in a category with pullbacks. Suppose that for maps from
`p` to `q` over `D.obj j`, an isomorphism-invariant property `P` of the base change along
the cone leg at `j` passes to the base change along some transition into `j`. If this holds
with the base as the first pullback factor, it also holds for `Over.pullback` applied to
any `v : A ⟶ B` with `A ≅ Over.mk p` and `B ≅ Over.mk q`. -/
theorem exists_overPullbackMap_of_pullbackMap [HasPullbacks C]
    {I : Type*} [Category* I] {D : I ⥤ C} {c : Cone D} {j : I}
    {A B : Over (D.obj j)} {X Y : C} {p : X ⟶ D.obj j} {q : Y ⟶ D.obj j}
    (P : MorphismProperty C) [P.RespectsIso] (eX : A ≅ Over.mk p) (eY : B ≅ Over.mk q)
    (hP : ∀ (g : X ⟶ Y) (hg : g ≫ q = p),
      P (pullback.map (c.π.app j) p (c.π.app j) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) →
        ∃ (k : I) (t : k ⟶ j),
          P (pullback.map (D.map t) p (D.map t) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])))
    (v : A ⟶ B)
    (hv : P ((Over.pullback (c.π.app j)).map v).left) :
    ∃ (k : I) (t : k ⟶ j), P ((Over.pullback (D.map t)).map v).left := by
  let w := eX.homCongr eY v
  have hw := Over.w w
  have h {T : C} (t : T ⟶ D.obj j) := P.pullbackMap_iff_overPullbackMap t w
  simp only [w, Iso.homCongr_apply, Over.mk_hom, Functor.map_comp, Over.comp_left,
    P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso] at h hw
  obtain ⟨k, t, ht⟩ := hP _ hw ((h (c.π.app j)).mpr hv)
  exact ⟨k, t, (h (D.map t)).mp ht⟩

/-- A property invariant under isomorphism passes from an iterated pullback to the pullback
along the composite. -/
theorem pullback_snd_comp_of_iterated_pullback [P.RespectsIso] {Y' T : C}
    (f : X ⟶ Y) (v : Y' ⟶ Y) (a : T ⟶ Y') [HasPullback f v]
    [HasPullback (pullback.snd f v) a] [HasPullback f (a ≫ v)]
    (h : P (pullback.snd (pullback.snd f v) a)) : P (pullback.snd f (a ≫ v)) := by
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd f v a]
  exact (P.cancel_left_of_respectsIso _ _).2 h

/-- An isomorphism-invariant property of an over-category morphism holds after successive
base changes along `b` and `a` exactly when it holds after base change along `d = a ≫ b`. -/
theorem overPullbackMap_comp_eq_iff {S T U : C} (P : MorphismProperty C) [P.RespectsIso]
    {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] {X Y : Over S} (f : X ⟶ Y) (h : a ≫ b = d) :
    P ((Over.pullback a).map ((Over.pullback b).map f)).left ↔
      P ((Over.pullback d).map f).left :=
  P.arrow_mk_iso_iff (Arrow.isoOfNatIso
    (Functor.isoWhiskerRight (Over.pullbackCompIsoOfEq h) (Over.forget U)) (Arrow.mk f))

private theorem over_iso_comp_iff (P : MorphismProperty C) [P.RespectsIso] {S : C}
    {A B A' B' : Over S} (eA : A' ≅ A) (eB : B' ≅ B) (f : A ⟶ B) :
    P (eA.hom ≫ f ≫ eB.inv).left ↔ P f.left := by
  simp only [Over.comp_left, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

/-- Transport from composite to successive base change preserves and reflects a property
that respects isomorphisms. -/
theorem overPullback_comp_hom_iff (P : MorphismProperty C) [P.RespectsIso]
    {S T U : C} {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] (h : a ≫ b = d) {A B : Over S}
    (u : (Over.pullback d).obj A ⟶ (Over.pullback d).obj B) :
    P ((Over.pullbackCompIsoOfEq h).hom.app A ≫
      u ≫ (Over.pullbackCompIsoOfEq h).inv.app B).left ↔ P u.left := by
  let e := Over.pullbackCompIsoOfEq h
  exact P.over_iso_comp_iff (e.app A) (e.app B) u

/-- A morphism with an isomorphism-invariant property between two composite base changes
exists exactly when one exists between the corresponding successive base changes. -/
theorem exists_overPullback_comp_iff (P : MorphismProperty C) [P.RespectsIso]
    {S T U : C} {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] (h : a ≫ b = d) {A B : Over S} :
    (∃ u : (Over.pullback d).obj A ⟶ (Over.pullback d).obj B, P u.left) ↔
      ∃ v : (Over.pullback b ⋙ Over.pullback a).obj A ⟶
        (Over.pullback b ⋙ Over.pullback a).obj B, P v.left := by
  let e := Over.pullbackCompIsoOfEq h
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, (P.overPullback_comp_hom_iff h u).2 hu⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, (P.over_iso_comp_iff (e.app A).symm (e.app B).symm v).2 hv⟩

/-- An isomorphism-invariant property of an over-category morphism holds after successive
base changes exactly when it holds after base change along their composite. -/
theorem overPullbackMap_comp_iff {S T U : C} (P : MorphismProperty C) [P.RespectsIso]
    (a : U ⟶ T) (b : T ⟶ S) [HasPullbacksAlong a] [HasPullbacksAlong b]
    {X Y : Over S} (f : X ⟶ Y) :
    P ((Over.pullback a).map ((Over.pullback b).map f)).left ↔
      P ((Over.pullback (a ≫ b)).map f).left :=
  P.overPullbackMap_comp_eq_iff f rfl

/-- Viewing `q : X ⟶ Y` as a morphism `Over.mk q ⟶ Over.mk (𝟙 Y)` over `Y`, its base change along
`t` satisfies an isomorphism-invariant property exactly when the second projection
`pullback.snd q t` does. -/
theorem overPullbackMap_homMk_iff (P : MorphismProperty C) [P.RespectsIso] {T : C} (q : X ⟶ Y)
    (t : T ⟶ Y) [HasPullbacksAlong t] :
    P ((Over.pullback t).map (Over.homMk q : Over.mk q ⟶ Over.mk (𝟙 Y))).left ↔
      P (pullback.snd q t) := by
  rw [← P.cancel_right_of_respectsIso _ (pullback.snd (𝟙 Y) t)]
  congr!
  simp

section Against

variable (P P' : MorphismProperty C)

/-- `P` is stable under cobase change against `P'` exactly when, in every pushout square
`IsPushout t l r b` whose map `l` satisfies `P'` and whose map `t` satisfies `P`, the map `b`
parallel to `t` satisfies `P`. -/
lemma isStableUnderCobaseChangeAgainst_iff :
    P.IsStableUnderCobaseChangeAgainst P' ↔
      ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
        IsPushout t l r b → P' l → P t → P b :=
  ⟨fun H _ _ _ _ _ l _ _ h hl ht ↦ (H.isStableUnderCobaseChangeAlong l hl).of_isPushout h.flip ht,
    fun H ↦ ⟨fun _ _ _ hl ↦ ⟨fun h ht ↦ H h.flip hl ht⟩⟩⟩

/-- `P` is stable under base change against `P'` exactly when, in every pullback square
`IsPullback t l r b` whose map `r` satisfies `P'` and whose map `b` satisfies `P`, the map `t`
parallel to `b` satisfies `P`. -/
lemma isStableUnderBaseChangeAgainst_iff :
    P.IsStableUnderBaseChangeAgainst P' ↔
      ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
        IsPullback t l r b → P' r → P b → P t :=
  ⟨fun H _ _ _ _ _ _ r _ h hr hb ↦ (H.isStableUnderBaseChangeAlong r hr).of_isPullback h.flip hb,
    fun H ↦ ⟨fun _ _ _ hr ↦ ⟨fun h hb ↦ H h.flip hr hb⟩⟩⟩

/-- If `P` and `P'` contain identities and `P` is stable under base change against `P'`, then
every isomorphism has `P`. -/
lemma IsStableUnderBaseChangeAgainst.of_isIso [P.ContainsIdentities] [P'.ContainsIdentities]
    [P.IsStableUnderBaseChangeAgainst P'] {X Y : C} (f : X ⟶ Y) [IsIso f] : P f :=
  -- Base change of an identity along an identity gives every isomorphism.
  (isStableUnderBaseChangeAgainst_iff P P').1 ‹_›
    (.of_horiz_isIso ⟨rfl⟩ : IsPullback f f (𝟙 Y) (𝟙 Y)) (P'.id_mem Y) (P.id_mem Y)

/-- The opposite of `P` is stable under cobase change against the opposite of `P'` exactly when
`P` is stable under base change against `P'`. -/
lemma isStableUnderCobaseChangeAgainst_op_iff :
    P.op.IsStableUnderCobaseChangeAgainst P'.op ↔ P.IsStableUnderBaseChangeAgainst P' := by
  rw [isStableUnderCobaseChangeAgainst_iff, isStableUnderBaseChangeAgainst_iff]
  exact ⟨fun H _ _ _ _ _ _ _ _ h ↦ H h.op, fun H _ _ _ _ _ _ _ _ h ↦ H h.unop⟩

/-- The opposite of `P` is stable under base change against the opposite of `P'` exactly when
`P` is stable under cobase change against `P'`. -/
lemma isStableUnderBaseChangeAgainst_op_iff :
    P.op.IsStableUnderBaseChangeAgainst P'.op ↔ P.IsStableUnderCobaseChangeAgainst P' := by
  rw [isStableUnderCobaseChangeAgainst_iff, isStableUnderBaseChangeAgainst_iff]
  exact ⟨fun H _ _ _ _ _ _ _ _ h ↦ H h.op, fun H _ _ _ _ _ _ _ _ h ↦ H h.unop⟩

instance IsStableUnderBaseChangeAgainst.op [P.IsStableUnderBaseChangeAgainst P'] :
    P.op.IsStableUnderCobaseChangeAgainst P'.op :=
  (isStableUnderCobaseChangeAgainst_op_iff P P').2 ‹_›

instance IsStableUnderCobaseChangeAgainst.op [P.IsStableUnderCobaseChangeAgainst P'] :
    P.op.IsStableUnderBaseChangeAgainst P'.op :=
  (isStableUnderBaseChangeAgainst_op_iff P P').2 ‹_›

instance IsStableUnderBaseChangeAgainst.unop {P P' : MorphismProperty Cᵒᵖ}
    [P.IsStableUnderBaseChangeAgainst P'] : P.unop.IsStableUnderCobaseChangeAgainst P'.unop :=
  (isStableUnderBaseChangeAgainst_op_iff P.unop P'.unop).1 ‹_›

instance IsStableUnderCobaseChangeAgainst.unop {P P' : MorphismProperty Cᵒᵖ}
    [P.IsStableUnderCobaseChangeAgainst P'] : P.unop.IsStableUnderBaseChangeAgainst P'.unop :=
  (isStableUnderCobaseChangeAgainst_op_iff P.unop P'.unop).1 ‹_›

variable {D : Type*} [Category* D] (F : C ⥤ D)

/-- If `P` is stable under cobase change against `P'`, then so is the inverse image of `P` under
a functor `F` against the inverse image of `P'`, provided that `F` preserves the pushout of every
span whose legs `F` sends to morphisms satisfying `P` and `P'`. -/
lemma IsStableUnderCobaseChangeAgainst.inverseImage {P P' : MorphismProperty D}
    [P.IsStableUnderCobaseChangeAgainst P']
    (hF : ∀ ⦃A B X : C⦄ (t : A ⟶ B) (l : A ⟶ X), P (F.map t) → P' (F.map l) →
      PreservesColimit (span t l) F) :
    (P.inverseImage F).IsStableUnderCobaseChangeAgainst (P'.inverseImage F) :=
  (isStableUnderCobaseChangeAgainst_iff _ _).2 fun _ _ _ _ t l _ _ h hl ht ↦
    have := hF t l ht hl
    (isStableUnderCobaseChangeAgainst_iff P P').1 ‹_› (h.map F) hl ht

/-- If `P` is stable under base change against `P'`, then so is the inverse image of `P` under a
functor `F` against the inverse image of `P'`, provided that `F` preserves the pullback of every
cospan whose legs `F` sends to morphisms satisfying `P` and `P'`. -/
lemma IsStableUnderBaseChangeAgainst.inverseImage {P P' : MorphismProperty D}
    [P.IsStableUnderBaseChangeAgainst P']
    (hF : ∀ ⦃B X Y : C⦄ (b : X ⟶ Y) (r : B ⟶ Y), P (F.map b) → P' (F.map r) →
      PreservesLimit (cospan r b) F) :
    (P.inverseImage F).IsStableUnderBaseChangeAgainst (P'.inverseImage F) :=
  (isStableUnderBaseChangeAgainst_iff _ _).2 fun _ _ _ _ _ _ r b h hr hb ↦
    have := hF b r hb hr
    (isStableUnderBaseChangeAgainst_iff P P').1 ‹_› (h.map F) hr hb

end Against

/-! ### Pullbacks in the wide subcategory -/

section

variable {E : MorphismProperty C} [E.IsMultiplicative] [E.HasPullbacksAgainst E]
  [E.IsStableUnderBaseChangeAgainst E] [E.HasOfPostcompProperty E]

/-- A cospan of admissible arrows has a common pullback in both categories. -/
private theorem exists_isPullback_hom {X Y S : WideSubcategory E}
    (f : X ⟶ S) (g : Y ⟶ S) :
    ∃ (P : WideSubcategory E) (p : P ⟶ X) (q : P ⟶ Y),
      IsPullback p q f g ∧ IsPullback p.hom q.hom f.hom g.hom := by
  have := hasPullback_ofHasPullbacksAgainst f.property g.property
  have : E.IsStableUnderBaseChangeAlong f.hom :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f.hom f.property
  have : E.IsStableUnderBaseChangeAlong g.hom :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong g.hom g.property
  let P : WideSubcategory E := ⟨pullback f.hom g.hom⟩
  let p : P ⟶ X := ⟨_, E.pullback_fst f.hom g.hom g.property⟩
  let q : P ⟶ Y := ⟨_, E.pullback_snd f.hom g.hom f.property⟩
  have h : IsPullback p.hom q.hom f.hom g.hom := .of_hasPullback _ _
  refine ⟨P, p, q, IsPullback.mk' (WideSubcategory.hom_ext E h.w) ?_ ?_, h⟩
  · intro T a b hp hq
    exact WideSubcategory.hom_ext E (h.hom_ext (congrArg (·.hom) hp) (congrArg (·.hom) hq))
  · intro T a b w
    obtain ⟨l, hl, hr⟩ := h.exists_lift a.hom b.hom (congrArg (·.hom) w)
    have hlE := E.of_postcomp (W' := E) l p.hom p.property (by rw [hl]; exact a.property)
    exact ⟨⟨l, hlE⟩, WideSubcategory.hom_ext E hl, WideSubcategory.hom_ext E hr⟩

/-- A multiplicative class with right cancellation and pullbacks stable within the class
forms a wide subcategory with pullbacks. -/
instance hasPullbacks_wideSubcategory :
    HasPullbacks (WideSubcategory E) := by
  have {X Y S : WideSubcategory E} {f : X ⟶ S} {g : Y ⟶ S} : HasLimit (cospan f g) := by
    obtain ⟨_, _, _, h, _⟩ := exists_isPullback_hom f g
    exact h.hasPullback
  exact hasPullbacks_of_hasLimit_cospan _

/-- For a multiplicative class with right cancellation and pullbacks stable within the class,
the inclusion of the wide subcategory preserves pullbacks. -/
instance preservesLimitsOfShape_wideSubcategoryInclusion :
    PreservesLimitsOfShape WalkingCospan (wideSubcategoryInclusion E) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    exists_isPullback_hom f g

end

/-- The inverse image of a property stable under base change along a functor preserving pullbacks is
stable under base change. -/
instance IsStableUnderBaseChange.inverseImage {D : Type*} [Category* D] (P : MorphismProperty D)
    [P.IsStableUnderBaseChange] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    (P.inverseImage F).IsStableUnderBaseChange where
  of_isPullback sq h := P.of_isPullback (sq.map F) h

variable [P.IsStableUnderBaseChange]

/-- A stable property of a morphism pulled back along `b` persists after further pullback
along `a`, through the canonical identification with pullback along `a ≫ b`. -/
theorem overPullbackMap_comp {S T U : C} (P : MorphismProperty C)
    [P.IsStableUnderBaseChange] (a : U ⟶ T) (b : T ⟶ S)
    [HasPullbacksAlong a] [HasPullbacksAlong b] {X Y : Over S} (f : X ⟶ Y)
    (h : P ((Over.pullback b).map f).left) :
    P ((Over.pullback (a ≫ b)).map f).left :=
  (P.overPullbackMap_comp_iff a b f).mp (P.overPullbackMap a ((Over.pullback b).map f) h)

/-- The base change of a diagonal satisfies `P` exactly when the diagonal of the base-changed
morphism does, by `CategoryTheory.Limits.diagonal_pullback_fst`. -/
theorem overPullback_diagonal_iff [HasPullbacks C] (P : MorphismProperty C) [P.RespectsIso]
    {S T X : C} (g : T ⟶ S) (p : X ⟶ S) :
    P (((Over.pullback g).map
      (Over.homMk (pullback.diagonal p) : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p))).left) ↔
      P.diagonal (pullback.fst g p) := by
  rw [MorphismProperty.diagonal, diagonal_pullback_fst,
    cancel_left_of_respectsIso (P := P), cancel_right_of_respectsIso (P := P)]

/-- The diagonal of the pullback with the base second satisfies `P` exactly when the
base change of the diagonal in the over category does. -/
theorem diagonal_pullback_snd_iff_overPullback [HasPullbacks C]
    (P : MorphismProperty C) [P.RespectsIso] {S T X : C} (t : T ⟶ S) (p : X ⟶ S) :
    P.diagonal (pullback.snd p t) ↔
      P (((Over.pullback t).map
        (Over.homMk (pullback.diagonal p) : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p))).left) := by
  rw [P.overPullback_diagonal_iff t p, ← pullbackSymmetry_hom_comp_fst p t,
    P.diagonal.cancel_left_of_respectsIso]

/-- A base change of `pullback.snd f k` along `e` is the base change of `f` along `e ≫ k`, so it
inherits every property stable under base change. -/
theorem pullback_snd_comp (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W) [HasPullback f k]
    [HasPullback f (e ≫ k)] (h : P (pullback.snd f k)) : P (pullback.snd f (e ≫ k)) :=
  P.of_isPullback ((IsPullback.of_hasPullback f (e ≫ k)).of_right' (.of_hasPullback f k)) h

/-- A base change of `pullback.fst k f` along `e` is the base change of `f` along `e ≫ k`, so it
inherits every property stable under base change. This is `pullback_snd_comp` with the factors of
the pullback swapped: for a point `k` of the base, the fibre of `f` over `e ≫ k` inherits the
properties of the fibre over `k`. -/
theorem pullback_fst_comp (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W) [HasPullback k f]
    [HasPullback (e ≫ k) f] (h : P (pullback.fst k f)) : P (pullback.fst (e ≫ k) f) :=
  P.of_isPullback ((IsPullback.of_hasPullback (e ≫ k) f).flip.of_right'
    (IsPullback.of_hasPullback k f).flip) h

/-- A form of `pullback_snd_comp` for a morphism `a` known to factor as `e ≫ k`. Its conclusion
does not mention the composite, so it can be applied where rewriting with the factorisation inside
`pullback` is not possible. -/
theorem pullback_snd_of_comp_eq (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W) {a : W' ⟶ Y}
    [HasPullback f k] [HasPullback f a] (hfac : e ≫ k = a) (h : P (pullback.snd f k)) :
    P (pullback.snd f a) := by
  subst hfac
  exact pullback_snd_comp f k e h

/-- If the base change of `f` along `Y ×_S T ⟶ Y` has `P`, then so does its base change along
`Y ×_S T' ⟶ Y` for every `t : T' ⟶ T`, since the latter factors through the former. -/
theorem pullback_snd_pullback_fst_comp {S T T' : C} (f : X ⟶ Y) (g : Y ⟶ S) (r : T ⟶ S)
    (t : T' ⟶ T) [HasPullback g r] [HasPullback g (t ≫ r)]
    [HasPullback f (pullback.fst g r)] [HasPullback f (pullback.fst g (t ≫ r))]
    (h : P (pullback.snd f (pullback.fst g r))) :
    P (pullback.snd f (pullback.fst g (t ≫ r))) :=
  pullback_snd_of_comp_eq f _
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t) (by simp [pullback.condition]))
    (pullback.lift_fst _ _ _) h

/-- If `a ≫ v` factors as `e ≫ k`, then the base change of `pullback.snd f v` along `a` inherits
from `pullback.snd f k` every property stable under base change. -/
theorem pullback_snd_pullback_snd {Y' T : C} (f : X ⟶ Y) (v : Y' ⟶ Y) (a : T ⟶ Y')
    (k : W ⟶ Y) (e : T ⟶ W) [HasPullback f v] [HasPullback (pullback.snd f v) a] [HasPullback f k]
    (hfac : a ≫ v = e ≫ k) (h : P (pullback.snd f k)) : P (pullback.snd (pullback.snd f v) a) :=
  P.of_isPullback (.lift_of_comp_eq (.of_hasPullback _ a) (.of_hasPullback f v)
    (.of_hasPullback f k) hfac.symm) h

/-- If the map induced by `f` between chosen pullbacks over `T` has `P`, then the base change
of `f` along `Y ×_S T' ⟶ Y` has `P` for any morphism `T' ⟶ T` over `S`. -/
theorem pullback_snd_pullback_fst_of_isPullback {S T T' X' Y' : C}
    {x : X ⟶ S} {y : Y ⟶ S} {a : T ⟶ S} {a' : T' ⟶ S} (e : T' ⟶ T) (ha : e ≫ a = a')
    {u : X' ⟶ X} {p : X' ⟶ T} (hX : IsPullback u p x a)
    {v : Y' ⟶ Y} {q : Y' ⟶ T} (hY : IsPullback v q y a)
    {f : X ⟶ Y} {l : X' ⟶ Y'} (hf : f ≫ y = x)
    (hl : l ≫ v = u ≫ f) (hlq : l ≫ q = p) [HasPullback y a']
    [HasPullback f (pullback.fst y a')] (hP : P l) :
    P (pullback.snd f (pullback.fst y a')) := by
  have h : IsPullback u l f v := .of_bot (by rw [hlq, hf]; exact hX) hl.symm hY
  let w := hY.lift (pullback.fst y a') (pullback.snd y a' ≫ e)
    (by rw [Category.assoc, ha, pullback.condition])
  have hp : IsPullback (pullback.fst f (pullback.fst y a'))
      (pullback.snd f (pullback.fst y a')) f (w ≫ v) := by
    rw [show w ≫ v = pullback.fst y a' from hY.lift_fst _ _ _]
    exact IsPullback.of_hasPullback _ _
  exact P.of_isPullback (hp.of_right' h) hP

/-- For a property stable under base change and composition, precomposing `f` with a morphism
having the property keeps the property of `pullback.snd f k`. -/
theorem pullback_snd_comp_left [P.IsStableUnderComposition] {X' : C} (f : X ⟶ Y) (k : W ⟶ Y)
    (e : X' ⟶ X) [HasPullback f k] [HasPullback (e ≫ f) k] (he : P e) (h : P (pullback.snd f k)) :
    P (pullback.snd (e ≫ f) k) := by
  simpa using P.comp_mem _ _ (P.of_isPullback
    ((IsPullback.of_hasPullback (e ≫ f) k).of_bot' (.of_hasPullback f k)) he) h

/-- For a property stable under base change and composition, a product `prod.map f g` of morphisms
`f : X ⟶ X'` and `g : Y ⟶ Y'` in `Over S` has the property on underlying morphisms when both
factors do and the source product `X ⨯ Y`, target product `X' ⨯ Y'`, and intermediate product
`X' ⨯ Y` exist. This parallels Mathlib's `MorphismProperty.pullbackMap`, which treats
`pullback.map`. -/
theorem prod_map_left [P.IsStableUnderComposition] {S : C} {X Y X' Y' : Over S}
    [HasBinaryProduct X Y] [HasBinaryProduct X' Y] [HasBinaryProduct X' Y'] (f : X ⟶ X')
    (g : Y ⟶ Y') (hf : P f.left) (hg : P g.left) : P (prod.map f g).left := by
  have h₁ : P (prod.map f (𝟙 Y)).left :=
    P.of_isPullback ((IsPullback.of_prod_fst_with_id f Y).map (Over.forget S)) hf
  have h₂ : P (prod.map (𝟙 X') g).left :=
    P.of_isPullback ((IsPullback.of_prod_snd_with_id X' g).map (Over.forget S)) hg
  simpa [← Over.comp_left] using P.comp_mem _ _ h₁ h₂

/-- **Maps of fibre products over different bases.** Let `A₁ ⟶ B` and `A₂ ⟶ B` lie over
`X₁ ⟶ Z` and `X₂ ⟶ Z` along `q : B ⟶ Z`. If `p₁ : A₁ ⟶ X₁` and the map `A₂ ⟶ X₂ ×_Z B` have a
property stable under base change and composition, then so does `A₁ ×_B A₂ ⟶ X₁ ×_Z X₂`.
Mathlib's `MorphismProperty.pullbackMap` treats the case of one base `B = Z`. -/
theorem pullbackLift_comp_of_isPullback [P.IsStableUnderComposition] {X₁ X₂ Z B A₁ A₂ W : C}
    {f₁ : X₁ ⟶ Z} {f₂ : X₂ ⟶ Z} {q : B ⟶ Z} {p₁ : A₁ ⟶ X₁} {p₂ : A₂ ⟶ X₂} {b₁ : A₁ ⟶ B}
    {b₂ : A₂ ⟶ B} {g₁ : W ⟶ A₁} {g₂ : W ⟶ A₂} [HasPullback f₁ f₂] [HasPullback f₂ q]
    [HasPullback (p₁ ≫ f₁) f₂] (hW : IsPullback g₁ g₂ b₁ b₂) (h₁ : p₁ ≫ f₁ = b₁ ≫ q)
    (h₂ : p₂ ≫ f₂ = b₂ ≫ q) (hp₁ : P p₁) (hp₂ : P (pullback.lift p₂ b₂ h₂)) :
    P (pullback.lift (f := f₁) (g := f₂) (g₁ ≫ p₁) (g₂ ≫ p₂)
      (by simp only [Category.assoc, h₁, h₂, hW.w_assoc])) := by
  have := hasPullback_symmetry f₂ q
  have : HasPullback (b₁ ≫ q) f₂ := h₁ ▸ ‹HasPullback (p₁ ≫ f₁) f₂›
  have hp₂' : P (pullback.lift b₂ p₂ h₂.symm) := by
    rw [← P.cancel_right_of_respectsIso _ (pullbackSymmetry q f₂).hom]
    convert hp₂ using 1
    ext <;> simp
  -- Factor through `A₁ ×_Z X₂`, which is the base change of `B ×_Z X₂ ⟶ B` along `b₁`.
  convert P.comp_mem _ _ (P.of_isPullback (hW.flip.pullbackLift_pullbackLift h₂) hp₂')
    (pullbackLift_fst_snd f₂ h₁.symm hp₁) using 1
  ext <;> simp

/-- For a property stable under base change and composition, `P f` and `P Δ_{f ≫ g}` imply
`P (f ≫ Δ_g)`: by `pullback.comp_diagonal`, `f ≫ Δ_g` is `Δ_{f ≫ g}` followed by the map
`f ×_Z f`, which has the property by Mathlib's `MorphismProperty.pullbackMap`. -/
theorem comp_diagonal [P.IsStableUnderComposition] [HasPullbacks C] {Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : P f) (h : P (pullback.diagonal (f ≫ g))) :
    P (f ≫ pullback.diagonal g) := by
  rw [pullback.comp_diagonal]
  exact P.comp_mem _ _ h (P.pullbackMap hf hf rfl rfl)

/-- Let `P` be stable under base change. If the diagonal of `f ≫ g` satisfies `P`, then so does the
diagonal of `f`: it is the base change along the monomorphism `X ×_Y X ⟶ X ×_Z X`. -/
instance diagonal_hasOfPostcompProperty [HasPullbacks C] (P : MorphismProperty C)
    [P.IsStableUnderBaseChange] : P.diagonal.HasOfPostcompProperty ⊤ where
  of_postcomp {X _ _} f g _ h :=
    P.of_isPullback (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (g := pullback.mapDesc f f g)
      ⟨by ext <;> simp⟩) h

omit [P.IsStableUnderBaseChange] in
/-- For `Y` terminal, the diagonal `X ⟶ X ×_Y X` of `f : X ⟶ Y` satisfies `P` exactly when the
diagonal `X ⟶ X ⨯ X` does. -/
theorem diagonal_iff_diag [P.RespectsIso] [HasPullbacks C] [HasBinaryProduct X X]
    (hY : IsTerminal Y) {f : X ⟶ Y} : P.diagonal f ↔ P (diag X) := by
  obtain rfl := hY.hom_ext f (hY.from X)
  have h : IsPullback (prod.fst : X ⨯ X ⟶ X) prod.snd (hY.from X) (hY.from X) :=
    .of_isLimit_binaryFan_of_isTerminal (prodIsProd X X) hY
  have he : pullback.diagonal (hY.from X) ≫ h.isoPullback.inv = diag X := by
    apply prod.hom_ext <;> simp
  rw [diagonal_iff, ← he, P.cancel_right_of_respectsIso]

omit [P.IsStableUnderBaseChange] in
/-- Let `Z` be a pullback of `f : X ⟶ Y` and `g : X' ⟶ Y`. A morphism `l : W ⟶ Z` whose components
`W ⟶ X` and `W ⟶ X'` are isomorphisms is the diagonal of `f` up to isomorphism, so it satisfies `P`
exactly when the diagonal does. -/
theorem mem_iff_diagonal_mem_of_isPullback [P.RespectsIso] {X' Z : C} {a : Z ⟶ X} {b : Z ⟶ X'}
    {f : X ⟶ Y} {g : X' ⟶ Y} (sq : IsPullback a b f g) [HasPullback f f] (l : W ⟶ Z)
    [IsIso (l ≫ a)] [IsIso (l ≫ b)] : P l ↔ P (pullback.diagonal f) := by
  let j : X ⟶ X' := inv (l ≫ a) ≫ l ≫ b
  have hj : j ≫ g = f := by
    simp only [j, Category.assoc, ← sq.w]
    rw [← Category.assoc l, IsIso.inv_hom_id_assoc]
  have sq' : IsPullback a (b ≫ inv j) f f :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (asIso j).symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hj])
  have hl : l = (l ≫ a) ≫ pullback.diagonal f ≫ sq'.isoPullback.inv := by
    have h : l ≫ b ≫ inv j = l ≫ a := by
      rw [← Category.assoc, IsIso.comp_inv_eq]
      simp [j]
    refine sq'.hom_ext (by simp) ?_
    simp only [h, Category.assoc, sq'.isoPullback_inv_snd, pullback.diagonal_snd, Category.comp_id]
  rw [hl, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

omit [P.IsStableUnderBaseChange] in
/-- If `P` contains the identities and has the of-postcomp property with respect to `Q`, and `Q` is
stable under base change along `f`, then the diagonal of a morphism `f` of `Q` is in `P`. -/
theorem diagonal_mem_of_hasOfPostcompProperty [P.ContainsIdentities] {Q : MorphismProperty C}
    [P.HasOfPostcompProperty Q] (f : X ⟶ Y) [Q.IsStableUnderBaseChangeAlong f] [HasPullback f f]
    (hf : Q f) : P (pullback.diagonal f) :=
  P.of_postcomp (W' := Q) _ _ (Q.pullback_fst f f hf) (by simpa using P.id_mem X)

/-- Let `P` be multiplicative and stable under base change, and let `Q` be stable under base change
along its own morphisms. If each morphism of `Q` has a pullback along itself, and the pullbacks of
morphisms of `Q` along morphisms of `P` exist, then `P` has the of-postcomp property with respect to
`Q` exactly when the diagonal of every morphism of `Q` is in `P`. Mathlib's
`CategoryTheory.MorphismProperty.hasOfPostcompProperty_iff_le_diagonal` is the case where `C` has
all pullbacks and `Q` is stable under base change along every morphism. -/
theorem hasOfPostcompProperty_iff_forall_diagonal {P Q : MorphismProperty C} [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChangeAgainst Q] [Q.HasPullbacksAgainst P]
    (hself : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Q f → HasPullback f f) :
    P.HasOfPostcompProperty Q ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [HasPullback f f], Q f → P (pullback.diagonal f) := by
  refine ⟨fun _ _ _ f _ hf ↦ ?_, fun h ↦ ⟨fun {_ _ _} g f hf hgf ↦ ?_⟩⟩
  · have := IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P := Q) f hf
    exact diagonal_mem_of_hasOfPostcompProperty f hf
  have := hself f hf
  have : HasPullback f (g ≫ f) := hasPullback_ofHasPullbacksAgainst (P := Q) (P' := P) hf hgf
  have : HasPullback (g ≫ f) f := hasPullback_symmetry f (g ≫ f)
  -- `g` is its graph followed by a projection, and the graph is a base change of the diagonal.
  simpa using P.comp_mem _ _
    (P.of_isPullback (IsPullback.diagonal_lift (k := pullback.lift (𝟙 _) g (by simp)) .of_id_fst
      (by simpa using IsPullback.of_hasPullback (g ≫ f) f) (by simp) (by simp)) (h f hf))
    (P.pullback_snd (g ≫ f) f hgf)

end CategoryTheory.MorphismProperty
