/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization

/-!
# The simplex category as a slice of the cyclic category

The inclusion of the simplex category in Connes' cyclic category lifts to an equivalence
`Δ ≌ Over (mk 0)` by equipping each simplex with the image of its unique map to `⦋0⦌`.
The triangle condition in the slice forces the rotation part of a cyclic map to vanish.
Conversely, a map to `mk 0` can be put in standard form by a rotation of its source.

This is Corollary B.2 of T. Nikolaus and P. Scholze, *On topological cyclic homology*,
Acta Math. 221 (2018), 203–409. Their cyclic ordinal of cardinality one is `mk 0`.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.CyclicCategory

/-- Lift the inclusion `Δ ⥤ Λ` to the slice over the one-element cyclic ordinal. -/
@[expose, simps! obj_left obj_hom map_left]
def fromSimplexOver : SimplexCategory ⥤ Over (mk 0) :=
  Over.lift fromSimplex (X := fromSimplex.obj ⦋0⦌)
    { app m := fromSimplex.map (m.const ⦋0⦌ 0)
      naturality m n f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, ← Functor.map_comp]
        exact congrArg _ (SimplexCategory.eq_const_to_zero _) }

@[simp]
lemma fromSimplexOver_comp_forget : fromSimplexOver ⋙ Over.forget (mk 0) = fromSimplex := rfl

/-- A cyclic map respects the standard arrows to the one-element cyclic ordinal precisely
when it comes from a simplicial map. -/
lemma comp_const_eq_iff {m n : ℕ} (f : mk m ⟶ mk n) :
    f ≫ ofSimplex (⦋n⦌.const ⦋0⦌ 0) = ofSimplex (⦋m⦌.const ⦋0⦌ 0) ↔
      ∃ φ : ⦋m⦌ ⟶ ⦋n⦌, ofSimplex φ = f := by
  constructor
  · obtain ⟨⟨k, φ⟩, rfl⟩ := (homEquiv m n).symm.surjective f
    rw [homEquiv_symm_apply, Category.assoc, ← ofSimplex_comp]
    intro h
    have hk := homEquiv_τZModPow_comp 0 (⦋m⦌.const ⦋0⦌ 0)
    rw [τZModPow_zero, Category.id_comp, ← h, homEquiv_τZModPow_comp] at hk
    have : k = 0 := congrArg Prod.fst hk
    exact ⟨φ, by simp [this]⟩
  · rintro ⟨φ, rfl⟩
    rw [← ofSimplex_comp, SimplexCategory.eq_const_to_zero (φ ≫ _)]

/-- **Nikolaus–Scholze, Corollary B.2**. The simplex category is equivalent to the slice
of the cyclic category over the one-element cyclic ordinal. -/
instance isEquivalence_fromSimplexOver : fromSimplexOver.IsEquivalence where
  faithful := ⟨fun h ↦ fromSimplex.map_injective (congrArg Over.Hom.left h)⟩
  full := by
    constructor
    intro m n f
    have h := comp_const_eq_iff (m := m.len) (n := n.len) f.left
    simp only [ofSimplex_eq] at h
    obtain ⟨φ, hφ⟩ := h.mp (Over.w f)
    exact ⟨φ, Over.OverMorphism.ext hφ⟩
  essSurj := by
    constructor
    intro X
    obtain ⟨⟨k, φ⟩, h⟩ := (homEquiv X.left.len 0).symm.surjective X.hom
    let e := asIso (τZModPow X.left.len k)
    refine ⟨⦋X.left.len⦌, ⟨(Over.isoMk (f := X) (g := fromSimplexOver.obj ⦋X.left.len⦌) e ?_).symm⟩⟩
    rw [homEquiv_symm_apply, SimplexCategory.eq_const_to_zero φ, ofSimplex_eq] at h
    exact h

end TauCeti.CyclicCategory
