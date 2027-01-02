/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Basic

/-!
# Restriction of marked diagrams as a trivial fibration

Restriction of marked diagrams from `S` to a subcomplex `L` is a trivial fibration as soon as
marked families extend relative to any subcomplex of the parameters. This is the adjoint form
of the lifting property against monomorphisms.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet.markedDiagrams

variable {S Q : SSet.{u}} {W : Set (S _⦋1⦌)} {L : S.Subcomplex}

/-- If marked families extend from `T ⊗ S ∪ R ⊗ L` to `R ⊗ S` for every subcomplex `T` of every
simplicial set `R`, restriction of marked diagrams to `L` is a trivial fibration. -/
theorem rlp_monomorphisms_pre
    (h : ∀ (R : SSet.{u}) (T : R.Subcomplex) (f : (T.unionProd L : SSet) ⟶ Q),
      (∀ (r : R _⦋1⦌) (w : S _⦋1⦌) (hr : (r, w) ∈ (T.unionProd L).obj _), w ∈ W →
        (Edge.mk' (f.app _ ⟨(r, w), hr⟩)).IsEquivalence) →
      ∃ t : R ⊗ S ⟶ Q, (T.unionProd L).ι ≫ t = f ∧
        ∀ (r : R _⦋1⦌), ∀ w ∈ W, (Edge.mk' (t.app _ (r, w))).IsEquivalence) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pre (W := W) (W' := {w | L.ι.app _ w ∈ W}) Q L.ι (fun _ h ↦ h)) := by
  intro A R i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let T := Subcomplex.range i
  let e : A ≅ (T : SSet) := asIso (Subcomplex.toRange i)
  have he : e.hom ≫ T.ι = i := Subcomplex.toRange_ι i
  let a' : (T : SSet) ⊗ S ⟶ Q :=
    (β_ _ _).hom ≫ S ◁ e.inv ≫ uncurry (a ≫ (markedDiagrams W Q).ι)
  let b' : R ⊗ (L : SSet) ⟶ Q := (β_ _ _).hom ≫ uncurry (b ≫ (markedDiagrams _ Q).ι)
  have comm : L.ι ▷ A ≫ uncurry (a ≫ (markedDiagrams W Q).ι) =
      (L : SSet) ◁ i ≫ uncurry (b ≫ (markedDiagrams _ Q).ι) := by
    apply curry_injective
    rw [← curry_pre_app, curry_uncurry, curry_natural_left, curry_uncurry,
      ← Category.assoc, ← sq.w, Category.assoc, Category.assoc, pre_ι]
  have w : (T : SSet) ◁ L.ι ≫ a' = T.ι ▷ (L : SSet) ≫ b' := by
    have := (L : SSet) ◁ e.inv ≫= comm
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← he, e.inv_hom_id_assoc,
      whisker_exchange_assoc] at this
    simp only [a', b']
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, this]
  have po := Subcomplex.unionProd.isPushout T L
  let f : (T.unionProd L : SSet) ⟶ Q := po.desc b' a' w.symm
  have h₁ : Subcomplex.unionProd.ι₁ T L ≫ f = b' := po.inl_desc _ _ _
  have h₂ : Subcomplex.unionProd.ι₂ T L ≫ f = a' := po.inr_desc _ _ _
  obtain ⟨t, ht, ht'⟩ := h R T f (by
    intro r w hr hw
    rcases (Subcomplex.mem_unionProd_iff T L (r, w)).mp hr with hl | hl
    · refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
        (isEquivalence_uncurry b (w := (⟨w, hl⟩ : (L : SSet) _⦋1⦌)) hw r)
      exact (congrArg (fun g ↦ g.app _ (r, (⟨w, hl⟩ : (L : SSet) _⦋1⦌))) h₁).symm
    · refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
        (isEquivalence_uncurry a hw (e.inv.app _ (⟨r, hl⟩ : (T : SSet) _⦋1⦌)))
      exact (congrArg (fun g ↦ g.app _ ((⟨r, hl⟩ : (T : SSet) _⦋1⦌), w)) h₂).symm)
  have t₁ : R ◁ L.ι ≫ t = b' := by
    rw [← h₁, ← ht, Subcomplex.unionProd.ι₁_ι_assoc]
  have t₂ : T.ι ▷ S ≫ t = a' := by
    rw [← h₂, ← ht, Subcomplex.unionProd.ι₂_ι_assoc]
  have hm (w : S _⦋1⦌) (hw : w ∈ W) (r : R _⦋1⦌) :
      (Edge.mk' (((β_ S R).hom ≫ t).app _ (w, r))).IsEquivalence := ht' r w hw
  refine ⟨⟨⟨lift ((β_ S R).hom ≫ t) hm, hom_ext ?_, hom_ext ?_⟩⟩⟩
  · rw [Category.assoc, lift_ι, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, ← he,
      comp_whiskerRight_assoc, t₂, BraidedCategory.braiding_naturality_left_assoc,
      SymmetricCategory.symmetry_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      e.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, pre_ι, lift_ι_assoc, curry_pre_app]
    apply uncurry_injective
    rw [uncurry_curry, BraidedCategory.braiding_naturality_left_assoc, t₁,
      SymmetricCategory.symmetry_assoc]

end SSet.markedDiagrams
