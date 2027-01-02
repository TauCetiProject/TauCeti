/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Factorisation
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# The category of compactifications of a morphism

For two classes of morphisms `E₂` and `E₁`, the category of compactifications of
`f : X ⟶ Y` is the full subcategory of `Factorisation f` on factorizations
`f = i ≫ p` with `E₂ i` and `E₁ p`. We use `MapFactorizationData E₂ E₁ f` as its
type of objects.

Suppose that every morphism admits such a factorization, pullbacks along arrows in
`E₁` exist, and `E₁` is stable under base change and composition and admits cancellation
on the right. The category of compactifications is then cofiltered. For two objects,
factor the map to the pullback of their second arrows. For two parallel morphisms,
factor the map to their equalizer, whose inclusion belongs to `E₁` by base change
of a relative diagonal.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.21, for a single morphism of an ordinary category.
-/

public section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty.MapFactorizationData

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
  {X Y : C} {f : X ⟶ Y}

/-- Forget the conditions on the two arrows of a factorization. -/
@[expose, simps]
def toFactorisation (A : MapFactorizationData E₂ E₁ f) : Factorisation f :=
  ⟨A.Z, A.i, A.p, A.fac⟩

/-- A morphism of compactifications is a map of the middle objects commuting with the
two arrows. -/
instance instCategoryCompactification : Category.{max u v} (MapFactorizationData E₂ E₁ f) :=
  inferInstanceAs (Category (InducedCategory (Factorisation f)
    (toFactorisation (E₁ := E₁) (E₂ := E₂))))

/-- Every map of compactifications belongs to the class of second arrows. -/
lemma hom_mem [E₁.HasOfPostcompProperty E₁] {A B : MapFactorizationData E₂ E₁ f}
    (g : A ⟶ B) : E₁ g.hom.h :=
  E₁.of_postcomp _ B.p B.hp (g.hom.h_π.symm ▸ A.hp)

variable [E₁.HasPullbacks] [E₁.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃U V : C⦄ (g : U ⟶ V),
    ∃ (Z : C) (q : U ⟶ Z) (p : Z ⟶ V), E₂ q ∧ E₁ p ∧ q ≫ p = g)

include h₁ hfac

/-- Two maps from the middle object that agree on the first leg and become equal after
postcomposition with an arrow in `E₁` can be equalized by refining the compactification. -/
theorem exists_equalizing_refinement (A : MapFactorizationData E₂ E₁ f)
    {U V : C} {t : U ⟶ V} (ht : E₁ t) {a b : A.Z ⟶ U}
    (e : a ≫ t = b ≫ t) (e' : A.i ≫ a = A.i ≫ b) :
    ∃ (D : MapFactorizationData E₂ E₁ f) (k : D ⟶ A), k.hom.h ≫ a = k.hom.h ≫ b := by
  have := E₁.hasPullback t ht
  have hd : E₁ (pullback.diagonal t) :=
    (h₁ _ _ (pullback_fst _ _ ht)).mp (by
      apply (h₁ _ _ ht).mp
      simpa using ht)
  have := E₁.hasPullback (pullback.lift a b e) hd
  have := hasPullback_symmetry (pullback.diagonal t) (pullback.lift a b e)
  have := hasEqualizer_of_hasPullback_diagonal t e
  have he := of_isPullback (isPullback_equalizer_diagonal t e).flip hd
  obtain ⟨Z, i, p, hi, hp, w⟩ := hfac (equalizer.lift A.i e')
  let k := p ≫ equalizer.ι a b
  have hk : i ≫ k = A.i := by rw [← Category.assoc, w, equalizer.lift_ι]
  let D : MapFactorizationData E₂ E₁ f :=
    ⟨Z, i, k ≫ A.p, by rw [← Category.assoc, hk, A.fac], hi,
      (h₁ _ _ A.hp).mpr ((h₁ _ _ he).mpr hp)⟩
  refine ⟨D, ⟨⟨k, hk, rfl⟩⟩, ?_⟩
  change k ≫ a = k ≫ b
  rw [Category.assoc, Category.assoc, equalizer.condition a b]

/-- Compactifications of a morphism form a cofiltered category. Only the second
class needs to satisfy the admissibility conditions. -/
theorem isCofiltered (f : X ⟶ Y) : IsCofiltered (MapFactorizationData E₂ E₁ f) where
  nonempty := by
    obtain ⟨Z, i, p, hi, hp, w⟩ := hfac f
    exact ⟨⟨Z, i, p, w, hi, hp⟩⟩
  cone_objs A B := by
    have := E₁.hasPullback B.p A.hp
    obtain ⟨Z, i, p, hi, hp, w⟩ := hfac (pullback.lift A.i B.i (A.fac.trans B.fac.symm))
    let a := p ≫ pullback.fst A.p B.p
    let b := p ≫ pullback.snd A.p B.p
    have ha : i ≫ a = A.i := by rw [← Category.assoc, w, pullback.lift_fst]
    have hb : i ≫ b = B.i := by rw [← Category.assoc, w, pullback.lift_snd]
    let D : MapFactorizationData E₂ E₁ f :=
      ⟨Z, i, a ≫ A.p, by rw [← Category.assoc, ha, A.fac], hi,
        (h₁ _ _ A.hp).mpr ((h₁ _ _ (pullback_fst A.p B.p B.hp)).mpr hp)⟩
    have h : b ≫ B.p = a ≫ A.p := by
      simp only [a, b, Category.assoc, pullback.condition]
    exact ⟨D, ⟨⟨a, ha, rfl⟩⟩, ⟨⟨b, hb, h⟩⟩, trivial⟩
  cone_maps A B g h := by
    let a : A.Z ⟶ B.Z := g.hom.h
    let b : A.Z ⟶ B.Z := h.hom.h
    have e : a ≫ B.p = b ≫ B.p := g.hom.h_π.trans h.hom.h_π.symm
    have e' : A.i ≫ a = A.i ≫ b := g.hom.ι_h.trans h.hom.ι_h.symm
    obtain ⟨D, k, hk⟩ := exists_equalizing_refinement h₁ hfac A B.hp e e'
    exact ⟨D, k, InducedCategory.hom_ext (Factorisation.Hom.ext hk)⟩

end CategoryTheory.MorphismProperty.MapFactorizationData
