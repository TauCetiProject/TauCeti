/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.CategoryTheory.MorphismProperty.Compactification
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# Compactifications over a category of indices

For a natural transformation `η : X ⟶ Y`, a relative compactification consists of an index
`d` and a compactification of `η.app d`. A morphism is a change of index together with
a compatible map of the intermediate objects. In particular, the intermediate objects
form a diagram factoring the restriction of `η` to this category.

Under the hypotheses for cofilteredness of compactifications of a single morphism, this
construction preserves cofilteredness of the indexing category. A compactification can
be refined along any change of index by pulling back its second arrow and factoring the
induced map. This permits iteration when adjoining entries to a diagram of compactifications.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.21.
-/

@[expose] public section

open CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (E₂ E₁ : MorphismProperty C) {X Y : D ⥤ C} (η : X ⟶ Y)

/-- A compactification of a component of a natural transformation, with its index. -/
structure RelativeCompactification where
  /-- The index of the component. -/
  index : D
  /-- A compactification of the selected component. -/
  data : MapFactorizationData E₂ E₁ (η.app index)

namespace RelativeCompactification

variable {E₂ E₁ η}

/-- A morphism of relative compactifications is a map of indices and a compatible
map between the intermediate objects. -/
@[ext]
protected structure Hom (A B : RelativeCompactification E₂ E₁ η) where
  /-- The change of index. -/
  base : A.index ⟶ B.index
  /-- The map between the intermediate objects. -/
  mid : A.data.Z ⟶ B.data.Z
  /-- Compatibility with the first arrows. -/
  i_mid : A.data.i ≫ mid = X.map base ≫ B.data.i
  /-- Compatibility with the second arrows. -/
  mid_p : mid ≫ B.data.p = A.data.p ≫ Y.map base

attribute [reassoc (attr := simp)] Hom.i_mid Hom.mid_p

instance : Quiver (RelativeCompactification E₂ E₁ η) where
  Hom := RelativeCompactification.Hom

@[simps]
instance : Category (RelativeCompactification E₂ E₁ η) where
  id A := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.base ≫ g.base, f.mid ≫ g.mid, by simp, by simp⟩

section

variable (E₂ E₁ η)

/-- Forget the compactification, retaining only its index. -/
@[simps]
def baseFunctor : RelativeCompactification E₂ E₁ η ⥤ D where
  obj A := A.index
  map f := f.base

/-- The diagram of intermediate objects of the compactifications. -/
@[simps]
def midFunctor : RelativeCompactification E₂ E₁ η ⥤ C where
  obj A := A.data.Z
  map f := f.mid

/-- The first arrows of the compactifications form a natural transformation. -/
@[simps]
def ι : baseFunctor E₂ E₁ η ⋙ X ⟶ midFunctor E₂ E₁ η where
  app A := A.data.i
  naturality _ _ f := f.i_mid.symm

/-- The second arrows of the compactifications form a natural transformation. -/
@[simps]
def π : midFunctor E₂ E₁ η ⟶ baseFunctor E₂ E₁ η ⋙ Y where
  app A := A.data.p
  naturality _ _ f := f.mid_p

@[reassoc (attr := simp)]
lemma ι_π : ι E₂ E₁ η ≫ π E₂ E₁ η = Functor.whiskerLeft (baseFunctor E₂ E₁ η) η :=
  NatTrans.ext (funext fun A ↦ A.data.fac)

end

/-- Regard a morphism of compactifications of one component as lying over the identity. -/
@[simps]
def ofFiberHom {d : D} {A B : MapFactorizationData E₂ E₁ (η.app d)} (f : A ⟶ B) :
    (⟨d, A⟩ : RelativeCompactification E₂ E₁ η) ⟶ ⟨d, B⟩ :=
  ⟨𝟙 _, f.hom.h, by rw [Functor.map_id, Category.id_comp]; exact f.hom.ι_h,
    by rw [Functor.map_id, Category.comp_id]; exact f.hom.h_π⟩

variable (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))

include h₁

/-- If the change of index acts on the target by a map in the second class, so does
the induced change of intermediate object. -/
lemma Hom.mid_mem {A B : RelativeCompactification E₂ E₁ η} (f : A ⟶ B)
    (hb : E₁ (Y.map f.base)) : E₁ f.mid := by
  rw [← h₁ _ _ B.data.hp, f.mid_p, h₁ _ _ hb]
  exact A.data.hp

variable [HasPullbacks C] [E₁.IsStableUnderBaseChange]
  (hfac : ∀ ⦃U V : C⦄ (g : U ⟶ V),
    ∃ (Z : C) (q : U ⟶ Z) (p : Z ⟶ V), E₂ q ∧ E₁ p ∧ q ≫ p = g)

include hfac

/-- A compactification admits a refinement along any morphism of indices. -/
theorem exists_hom_over (B : RelativeCompactification E₂ E₁ η) {d : D} (b : d ⟶ B.index) :
    ∃ (A : MapFactorizationData E₂ E₁ (η.app d))
      (f : (⟨d, A⟩ : RelativeCompactification E₂ E₁ η) ⟶ B), f.base = b := by
  have w : η.app d ≫ Y.map b = (X.map b ≫ B.data.i) ≫ B.data.p := by
    rw [Category.assoc, B.data.fac, η.naturality]
  obtain ⟨Z, i, p, hi, hp, e⟩ := hfac (pullback.lift _ _ w)
  let a := p ≫ pullback.fst (Y.map b) B.data.p
  let k := p ≫ pullback.snd (Y.map b) B.data.p
  have ha : i ≫ a = η.app d := by rw [← Category.assoc, e, pullback.lift_fst]
  have hk : i ≫ k = X.map b ≫ B.data.i := by rw [← Category.assoc, e, pullback.lift_snd]
  have h : k ≫ B.data.p = a ≫ Y.map b := by
    simp only [a, k, Category.assoc, pullback.condition]
  exact ⟨⟨Z, i, a, ha, hi, (h₁ _ _ (pullback_fst _ _ B.data.hp)).mpr hp⟩, ⟨b, k, hk, h⟩, rfl⟩

variable [E₁.ContainsIdentities]

/-- Parallel maps lying over the same change of index can be equalized without
changing the source index. -/
theorem exists_equalizing_refinement {A B : RelativeCompactification E₂ E₁ η}
    (f g : A ⟶ B) (h : f.base = g.base) :
    ∃ (T : MapFactorizationData E₂ E₁ (η.app A.index)) (k : T ⟶ A.data),
      ofFiberHom k ≫ f = ofFiberHom k ≫ g := by
  have e : f.mid ≫ B.data.p = g.mid ≫ B.data.p := by rw [f.mid_p, g.mid_p, h]
  have e' : A.data.i ≫ f.mid = A.data.i ≫ g.mid := by rw [f.i_mid, g.i_mid, h]
  have := hasEqualizer_of_hasPullback_diagonal B.data.p e
  have hd : E₁ (pullback.diagonal B.data.p) :=
    (h₁ _ _ (pullback_fst _ _ B.data.hp)).mp (by simpa using E₁.id_mem B.data.Z)
  have he := of_isPullback (isPullback_equalizer_diagonal B.data.p e).flip hd
  obtain ⟨Z, i, p, hi, hp, w⟩ := hfac (equalizer.lift A.data.i e')
  let k := p ≫ equalizer.ι f.mid g.mid
  have hk : i ≫ k = A.data.i := by rw [← Category.assoc, w, equalizer.lift_ι]
  let T : MapFactorizationData E₂ E₁ (η.app A.index) :=
    ⟨Z, i, k ≫ A.data.p, by rw [← Category.assoc, hk, A.data.fac], hi,
      (h₁ _ _ A.data.hp).mpr ((h₁ _ _ he).mpr hp)⟩
  refine ⟨T, ⟨⟨k, hk, rfl⟩⟩, ?_⟩
  apply Hom.ext
  · simp only [comp_base, h]
  · change k ≫ f.mid = k ≫ g.mid
    rw [Category.assoc, Category.assoc, equalizer.condition f.mid g.mid]

/-- Compactification of a component at a varying index preserves cofilteredness. -/
theorem isCofiltered [IsCofiltered D] (η : X ⟶ Y) :
    IsCofiltered (RelativeCompactification E₂ E₁ η) where
  nonempty := by
    obtain ⟨d⟩ := IsCofiltered.nonempty (C := D)
    obtain ⟨Z, i, p, hi, hp, w⟩ := hfac (η.app d)
    exact ⟨⟨d, Z, i, p, w, hi, hp⟩⟩
  cone_objs A B := by
    obtain ⟨d, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs A.index B.index
    obtain ⟨U, f, _⟩ := exists_hom_over h₁ hfac A a
    obtain ⟨V, g, _⟩ := exists_hom_over h₁ hfac B b
    have := MapFactorizationData.isCofiltered h₁ hfac (η.app d)
    obtain ⟨T, k, l, _⟩ := IsCofilteredOrEmpty.cone_objs U V
    exact ⟨⟨d, T⟩, ofFiberHom k ≫ f, ofFiberHom l ≫ g, trivial⟩
  cone_maps A B f g := by
    obtain ⟨d, b, hb⟩ := IsCofilteredOrEmpty.cone_maps f.base g.base
    obtain ⟨U, u, hu⟩ := exists_hom_over h₁ hfac A b
    obtain ⟨T, k, hk⟩ := exists_equalizing_refinement h₁ hfac (u ≫ f) (u ≫ g)
      (by rw [comp_base, comp_base, hu, hb])
    exact ⟨⟨d, T⟩, ofFiberHom k ≫ u, by rw [Category.assoc, Category.assoc]; exact hk⟩

end RelativeCompactification

end CategoryTheory.MorphismProperty
