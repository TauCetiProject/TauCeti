/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Reassoc

/-!
# The companion–conjoint formula for Beck–Chevalley

For two commuting tight squares, the Beck–Chevalley comparison is the loose composite of
one comparison for each square and the identity of the middle loose arrow. A single
five-arrow associator identifies the parenthesizations of its source and target. Only the
displayed companions and conjoints are required.

The single-square binding-cell pasting is the comparison used by Aleiferi, §5.2.
Lambert, §7, Lemma 7.1, relates internal and external Beck–Chevalley conditions.
Here the explicit factorization is proved for arbitrary commuting squares, without
pullback, cartesianness, or invertibility assumptions.

The single-square comparisons and pasting proof are adapted from Tau Ceti
[PR #62206](https://github.com/TauCetiProject/TauCeti/pull/62206). The reassociations here
are the same explicit associator construction at both ends.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*,
  PhD thesis (2018), [arXiv:1809.06940](https://arxiv.org/abs/1809.06940), §5.2.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), §7, Lemma 7.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  {a' b' a b c' d' c d : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ c'} {g : b' ⟶ d'}
  {p : a ⟶ c} {q : b ⟶ d} {u : c' ⟶ c} {v : d' ⟶ d}

/-- The comparison `f^* ⊙ h_! ⇒ u_! ⊙ p^*` of one commuting tight square. -/
noncomputable def companionConjointSquareComparison
    (H : Companion h) (F : Conjoint f) (P : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) : Globular (F.loose ⊙ H.loose) (U.loose ⊙ P.loose) :=
  (Restriction.ofCompanion H).beckChevalley (Extension.ofConjoint P)
    (Extension.ofConjointLeft F H.loose) (Restriction.ofCompanionLeft U P.loose)
    s ⟨by simp⟩

/-- The comparison `k^* ⊙ g_! ⇒ q_! ⊙ v^*` of one commuting tight square. -/
noncomputable def conjointCompanionSquareComparison
    (K : Conjoint k) (G : Companion g) (Q : Companion q) (V : Conjoint v)
    (t : CommSq k g q v) : Globular (K.loose ⊙ G.loose) (Q.loose ⊙ V.loose) :=
  (companionConjointSquareComparison
    ((Companion.looseOpEquivConjoint k).symm K)
    ((Conjoint.looseOpEquivCompanion g).symm G)
    ((Conjoint.looseOpEquivCompanion q).symm Q)
    ((Companion.looseOpEquivConjoint v).symm V)
    (LooseOp.lopFunctor.map_commSq t)).unlop

/-- The first single-square comparison is the generic Beck–Chevalley comparison with an
identity square in the second coordinate. -/
theorem companionConjointSquareComparison_def
    (H : Companion h) (F : Conjoint f) (P : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) :
    companionConjointSquareComparison H F P U s =
      (Restriction.ofCompanion H).beckChevalley (Extension.ofConjoint P)
        (Extension.ofConjointLeft F H.loose) (Restriction.ofCompanionLeft U P.loose)
        s ⟨by simp⟩ := (rfl)

/-- Pasting the single-square comparison with its one-sided universal cells recovers the
binding-cell pasting. -/
@[simp]
theorem cell_vcomp_companionConjointSquareComparison_vcomp_cell
    (H : Companion h) (F : Conjoint f) (P : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) :
    vcomp
        (vcomp (leftUnitorInv H.loose) (hcomp F.unit (cellId H.loose))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (vcomp (companionConjointSquareComparison H F P U s)
          (vcomp (hcomp U.counit (cellId P.loose)) (leftUnitor P.loose)
            (Category.comp_id u) (Category.comp_id (𝟙 a)))
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P.unit rfl (Category.id_comp (𝟙 a)) := by
  rw [← Extension.ofConjointLeft_cell, ← Restriction.ofCompanionLeft_cell]
  -- The generic equation has final frame identity composed with identity.
  apply (Cell.cast_inj rfl (Category.id_comp (𝟙 a)).symm).mp
  simp only [PseudoDoubleCategory.cast_vcomp, companionConjointSquareComparison]
  -- Conversion identifies the bundled loose-arrow projections with their concrete endpoints.
  convert Restriction.cell_vcomp_beckChevalley_vcomp_cell (Restriction.ofCompanion H)
    (Extension.ofConjoint P) (Extension.ofConjointLeft F H.loose)
    (Restriction.ofCompanionLeft U P.loose) s ⟨by simp⟩ using 1
  · simp only [Restriction.ofCompanion_loose, Extension.ofConjoint_loose]
  · apply heq_of_eq
    -- The cell projections retain the one-sided bundled loose endpoints.
    erw [PseudoDoubleCategory.cast_vcomp]
    rfl
  · rfl

/-- Pasting the dual single-square comparison with its one-sided universal cells recovers the
binding-cell pasting. -/
@[simp]
theorem cell_vcomp_conjointCompanionSquareComparison_vcomp_cell
    (K : Conjoint k) (G : Companion g) (Q : Companion q) (V : Conjoint v)
    (t : CommSq k g q v) :
    vcomp
        (vcomp (rightUnitorInv K.loose) (hcomp (cellId K.loose) G.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp g))
        (vcomp (conjointCompanionSquareComparison K G Q V t)
          (vcomp (hcomp (cellId Q.loose) V.counit) (rightUnitor Q.loose)
            (Category.comp_id (𝟙 b)) (Category.comp_id v))
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K.counit Q.unit (Category.id_comp (𝟙 b)) rfl := by
  exact congrArg LooseOp.Cell.unlop
    (cell_vcomp_companionConjointSquareComparison_vcomp_cell
      ((Companion.looseOpEquivConjoint k).symm K)
      ((Conjoint.looseOpEquivCompanion g).symm G)
      ((Conjoint.looseOpEquivCompanion q).symm Q)
      ((Companion.looseOpEquivConjoint v).symm V)
      (LooseOp.lopFunctor.map_commSq t))

/-- The binding-cell pasting equation determines the comparison of the first tight square. -/
theorem companionConjointSquareComparison_unique
    (H : Companion h) (F : Conjoint f) (P : Conjoint p) (U : Companion u)
    (s : CommSq h f p u)
    (β : Globular (F.loose ⊙ H.loose) (U.loose ⊙ P.loose))
    (hβ : vcomp
        (vcomp (leftUnitorInv H.loose) (hcomp F.unit (cellId H.loose))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (vcomp β
          (vcomp (hcomp U.counit (cellId P.loose)) (leftUnitor P.loose)
            (Category.comp_id u) (Category.comp_id (𝟙 a)))
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P.unit rfl (Category.id_comp (𝟙 a))) :
    β = companionConjointSquareComparison H F P U s := by
  apply (Restriction.ofCompanion H).beckChevalley_unique (Extension.ofConjoint P)
    (Extension.ofConjointLeft F H.loose) (Restriction.ofCompanionLeft U P.loose)
    s ⟨by simp⟩
  -- Cast the concrete identity boundary to the generic comparison's composite identity frame.
  have hβ' := congrArg (fun α ↦ Cell.cast α rfl (Category.id_comp (𝟙 a)).symm) hβ
  simp only [PseudoDoubleCategory.cast_vcomp, Extension.ofConjointLeft_cell,
    Restriction.ofCompanionLeft_cell, Restriction.ofCompanion_cell,
    Extension.ofConjoint_cell] at hβ' ⊢
  -- The bundled restriction and extension endpoints reduce at default transparency.
  convert hβ' using 1
  · simp only [Restriction.ofCompanion_loose, Extension.ofConjoint_loose]
  · rfl
  · rfl

/-- The binding-cell pasting equation determines the comparison of the second tight square. -/
theorem conjointCompanionSquareComparison_unique
    (K : Conjoint k) (G : Companion g) (Q : Companion q) (V : Conjoint v)
    (t : CommSq k g q v)
    (β : Globular (K.loose ⊙ G.loose) (Q.loose ⊙ V.loose))
    (hβ : vcomp
        (vcomp (rightUnitorInv K.loose) (hcomp (cellId K.loose) G.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp g))
        (vcomp β
          (vcomp (hcomp (cellId Q.loose) V.counit) (rightUnitor Q.loose)
            (Category.comp_id (𝟙 b)) (Category.comp_id v))
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K.counit Q.unit (Category.id_comp (𝟙 b)) rfl) :
    β = conjointCompanionSquareComparison K G Q V t := by
  have h := companionConjointSquareComparison_unique
    ((Companion.looseOpEquivConjoint k).symm K)
    ((Conjoint.looseOpEquivCompanion g).symm G)
    ((Conjoint.looseOpEquivCompanion q).symm Q)
    ((Companion.looseOpEquivConjoint v).symm V)
    (LooseOp.lopFunctor.map_commSq t) (LooseOp.Cell.lop β) (LooseOp.cell_ext hβ)
  exact congrArg LooseOp.Cell.unlop h

/-- The second single-square comparison is the generic Beck–Chevalley comparison with an
identity square in the first coordinate. -/
theorem conjointCompanionSquareComparison_eq_beckChevalley
    (K : Conjoint k) (G : Companion g) (Q : Companion q) (V : Conjoint v)
    (t : CommSq k g q v) :
    conjointCompanionSquareComparison K G Q V t =
      (Restriction.ofConjoint K).beckChevalley (Extension.ofCompanion Q)
        (Extension.ofCompanionRight K.loose G) (Restriction.ofConjointRight Q.loose V)
        ⟨by simp⟩ t := by
  apply (Restriction.ofConjoint K).beckChevalley_unique (Extension.ofCompanion Q)
    (Extension.ofCompanionRight K.loose G) (Restriction.ofConjointRight Q.loose V)
    ⟨by simp⟩ t
  have hβ := cell_vcomp_conjointCompanionSquareComparison_vcomp_cell K G Q V t
  have hβ' := congrArg (fun α ↦ Cell.cast α (Category.id_comp (𝟙 b)).symm rfl) hβ
  simp only [PseudoDoubleCategory.cast_vcomp, Extension.ofCompanionRight_cell,
    Restriction.ofConjointRight_cell, Restriction.ofConjoint_cell,
    Extension.ofCompanion_cell] at hβ' ⊢
  -- Identify the bundled endpoints with the concrete loose arrows.
  convert hβ' using 1
  · simp only [Restriction.ofConjoint_loose, Extension.ofCompanion_loose]
  · rfl
  · rfl

private theorem binding_pasting (H : Companion h) (K : Conjoint k)
    (P : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (m := (H.loose ⊙ m) ⊙ K.loose) (p := (P.loose ⊙ m) ⊙ Q.loose)
        (Restriction.ofCompanionConjoint H m K).cell
        (Extension.ofConjointCompanion P m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K.counit)
        (hcomp (hcomp P.unit (cellId m)) Q.unit) rfl rfl := by
  -- The restriction removes the unit padding and the extension inserts it again.
  rw [Restriction.ofCompanionConjoint_cell_eq, Extension.ofConjointCompanion_cell_eq]
  rw [PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ rfl rfl]
  simp only [PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.vcomp_globular_vcomp]
  simp only [← PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.rightUnitor_vcomp_inv,
    PseudoDoubleCategory.id_vcomp]

private theorem square_comparisons_pasting
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (m := (H.loose ⊙ m) ⊙ K.loose)
        (n := ((F.loose ⊙ H.loose) ⊙ m) ⊙ (K.loose ⊙ G.loose))
        (p := (P.loose ⊙ m) ⊙ Q.loose)
        (hcomp (hcomp (Extension.ofConjointLeft F H.loose).cell (cellId m))
          (Extension.ofCompanionRight K.loose G).cell)
        (vcomp (m := ((F.loose ⊙ H.loose) ⊙ m) ⊙ (K.loose ⊙ G.loose))
          (n := ((U.loose ⊙ P.loose) ⊙ m) ⊙ (Q.loose ⊙ V.loose))
          (p := (P.loose ⊙ m) ⊙ Q.loose)
          (hcomp (hcomp (companionConjointSquareComparison H F P U s) (cellId m))
            (conjointCompanionSquareComparison K G Q V t))
          (hcomp (hcomp (Restriction.ofCompanionLeft U P.loose).cell (cellId m))
            (Restriction.ofConjointRight Q.loose V).cell)
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp (hcomp (hcomp H.counit (cellId m)) K.counit)
        (hcomp (hcomp P.unit (cellId m)) Q.unit) rfl rfl := by
  have hL := cell_vcomp_companionConjointSquareComparison_vcomp_cell H F P U s
  have hR := cell_vcomp_conjointCompanionSquareComparison_vcomp_cell K G Q V t
  -- Normalize the one-sided universal-cell endpoints before using interchange.
  simp only [Extension.ofConjointLeft_cell, Extension.ofCompanionRight_cell,
    Restriction.ofCompanionLeft_cell, Restriction.ofConjointRight_cell]
  simp only [← PseudoDoubleCategory.interchange, Category.id_comp]
  -- Interchange retains the one-sided cell projections in hidden arguments.
  erw [hL, hR, PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp]

/-- In companion–conjoint coordinates, Beck–Chevalley is the loose composite of the
comparison of the first tight square, the middle identity, and the comparison of the second
tight square, between the canonical source and target isomorphisms. -/
theorem Restriction.beckChevalley_ofCompanionConjoint_eq_comp_hcomp
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K).beckChevalley
        (Extension.ofConjointCompanion P m Q)
        (Extension.ofConjointCompanion F ((H.loose ⊙ m) ⊙ K.loose) G)
        (Restriction.ofCompanionConjoint U ((P.loose ⊙ m) ⊙ Q.loose) V) s t =
      Globular.comp (reassocFiveIso F.loose H.loose m K.loose G.loose).hom
        (Globular.comp
          (hcomp (hcomp (companionConjointSquareComparison H F P U s) (cellId m))
            (conjointCompanionSquareComparison K G Q V t))
          (reassocFiveIso U.loose P.loose m Q.loose V.loose).inv) := by
  symm
  apply (Restriction.ofCompanionConjoint H m K).beckChevalley_unique
    (Extension.ofConjointCompanion P m Q)
    (Extension.ofConjointCompanion F ((H.loose ⊙ m) ⊙ K.loose) G)
    (Restriction.ofCompanionConjoint U ((P.loose ⊙ m) ⊙ Q.loose) V) s t
  -- The domain of each comparison still contains the bundled two-sided loose projections.
  erw [Globular.comp_def, Globular.comp_def,
    PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.globular_vcomp_vcomp]
  -- Identify the target iso's concrete endpoint with the bundled restriction endpoint.
  erw [Restriction.reassocFiveIso_inv_vcomp_cell]
  -- The source iso's codomain is the concrete three-piece split extension.
  erw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm]
  -- The extension cell retains its bundled loose-arrow projection.
  erw [Extension.cell_vcomp_reassocFiveIso_hom]
  -- The one-sided universal cells retain their bundled loose-arrow projections.
  erw [square_comparisons_pasting]
  exact (binding_pasting H K P Q m).symm

/-- The chosen equipment Beck–Chevalley comparison is the loose composite of the two
single-square comparisons and the identity of the loose arrow, up to the canonical
source and target isomorphisms. -/
theorem IsEquipment.beckChevalley_eq_comp_hcomp [IsEquipment D]
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    IsEquipment.beckChevalley s t m =
      Globular.comp
        (reassocFiveIso (Conjoint.choose f).loose
          (Companion.choose h).loose m (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp
          (hcomp
            (hcomp (companionConjointSquareComparison (Companion.choose h) (Conjoint.choose f)
              (Conjoint.choose p) (Companion.choose u) s) (cellId m))
            (conjointCompanionSquareComparison (Conjoint.choose k) (Companion.choose g)
              (Companion.choose q) (Conjoint.choose v) t))
          (reassocFiveIso (Companion.choose u).loose
            (Conjoint.choose p).loose m (Companion.choose q).loose
            (Conjoint.choose v).loose).inv) := by
  symm
  apply IsEquipment.beckChevalley_unique s t m
  have hpaste := Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f)
      (((Companion.choose h).loose ⊙ m) ⊙ (Conjoint.choose k).loose) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u)
      (((Conjoint.choose p).loose ⊙ m) ⊙ (Companion.choose q).loose) (Conjoint.choose v)) s t
  rw [Restriction.beckChevalley_ofCompanionConjoint_eq_comp_hcomp] at hpaste
  simp only [IsEquipment.restrictCell_eq_ofCompanionConjoint,
    IsEquipment.extendCell_eq_ofConjointCompanion]
  -- Normalize the chosen restrict/extend endpoints and the bundled loose-arrow projections.
  exact hpaste

end TauCeti
