/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley.Basic

/-!
# The companion–conjoint formula for Beck–Chevalley

For two commuting tight squares, the Beck–Chevalley comparison is the loose composite of
one comparison for each square and the identity of the middle loose arrow. Canonical
isomorphisms obtained from the universal cells identify the parenthesizations of its source
and target. Only the displayed companions and conjoints are required.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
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
  (Restriction.ofConjoint K).beckChevalley (Extension.ofCompanion Q)
    (Extension.ofCompanionRight K.loose G) (Restriction.ofConjointRight Q.loose V)
    ⟨by simp⟩ t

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
  rw [← Extension.ofCompanionRight_cell, ← Restriction.ofConjointRight_cell]
  -- The generic equation has final frame identity composed with identity.
  apply (Cell.cast_inj (Category.id_comp (𝟙 b)).symm rfl).mp
  simp only [PseudoDoubleCategory.cast_vcomp, conjointCompanionSquareComparison]
  -- Conversion identifies the bundled loose-arrow projections with their concrete endpoints.
  convert Restriction.cell_vcomp_beckChevalley_vcomp_cell (Restriction.ofConjoint K)
    (Extension.ofCompanion Q) (Extension.ofCompanionRight K.loose G)
    (Restriction.ofConjointRight Q.loose V) ⟨by simp⟩ t using 1
  · simp only [Restriction.ofConjoint_loose, Extension.ofCompanion_loose]
  · apply heq_of_eq
    -- The cell projections retain the one-sided bundled loose endpoints.
    erw [PseudoDoubleCategory.cast_vcomp]
    rfl
  · rfl

/-- The binding-cell pasting equation determines the comparison of the first tight square. -/
theorem eq_companionConjointSquareComparison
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
  apply IsCartesianCell.vcomp_ext (Restriction.ofCompanionLeft U P.loose).cell
    (Category.id_comp u) (Category.id_comp (𝟙 a))
  apply IsOpcartesianCell.vcomp_ext (Extension.ofConjointLeft F H.loose).cell
    s.w.symm (Category.id_comp (𝟙 a))
  exact hβ.trans (cell_vcomp_companionConjointSquareComparison_vcomp_cell H F P U s).symm

/-- The binding-cell pasting equation determines the comparison of the second tight square. -/
theorem eq_conjointCompanionSquareComparison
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
  apply IsCartesianCell.vcomp_ext (Restriction.ofConjointRight Q.loose V).cell
    (Category.id_comp (𝟙 b)) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext (Extension.ofCompanionRight K.loose G).cell
    (Category.id_comp (𝟙 b)) t.w.symm
  exact hβ.trans (cell_vcomp_conjointCompanionSquareComparison_vcomp_cell K G Q V t).symm

private noncomputable def splitExtension (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    Extension f ((l ⊙ m) ⊙ r) g := by
  let L := Extension.ofConjointLeft F l
  let M := Extension.id m
  let R := Extension.ofCompanionRight r G
  letI := isOpcartesianCell_hcomp_of_extension F (Companion.id b) L M
  let LM : Extension f (l ⊙ m) (𝟙 b) :=
    Extension.ofIsOpcartesianCell (hcomp L.cell M.cell)
  letI := isOpcartesianCell_hcomp_of_extension F G LM R
  exact Extension.ofIsOpcartesianCell (hcomp LM.cell R.cell)

private noncomputable def splitRestriction (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    Restriction u ((l ⊙ m) ⊙ r) v := by
  let L := Restriction.ofCompanionLeft U l
  let M := Restriction.id m
  let R := Restriction.ofConjointRight r V
  letI := isCartesianCell_hcomp_of_restriction U (Conjoint.id b) L M
  let LM : Restriction u (l ⊙ m) (𝟙 b) :=
    Restriction.ofIsCartesianCell (hcomp L.cell M.cell)
  letI := isCartesianCell_hcomp_of_restriction U V LM R
  exact Restriction.ofIsCartesianCell (hcomp LM.cell R.cell)

private theorem splitExtension_cell (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    (splitExtension F G l m r).cell =
      hcomp (hcomp (Extension.ofConjointLeft F l).cell (cellId m))
        (Extension.ofCompanionRight r G).cell := by
  simp only [splitExtension, Extension.ofIsOpcartesianCell_cell, Extension.id_cell]
  rfl

private theorem splitRestriction_cell (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    (splitRestriction U V l m r).cell =
      hcomp (hcomp (Restriction.ofCompanionLeft U l).cell (cellId m))
        (Restriction.ofConjointRight r V).cell := by
  simp only [splitRestriction, Restriction.ofIsCartesianCell_cell, Restriction.id_cell]
  rfl

/-- The source rebracketing in the companion–conjoint Beck–Chevalley formula, characterized
by compatibility with the extension cells. -/
noncomputable def beckChevalleySourceIso (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    GlobularIso ((F.loose ⊙ ((l ⊙ m) ⊙ r)) ⊙ G.loose)
      (((F.loose ⊙ l) ⊙ m) ⊙ (r ⊙ G.loose)) :=
  (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).uniqueUpToIso
    (splitExtension F G l m r)

/-- The target rebracketing in the companion–conjoint Beck–Chevalley formula, characterized
by compatibility with the restriction cells. -/
noncomputable def beckChevalleyTargetIso (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    GlobularIso ((U.loose ⊙ ((l ⊙ m) ⊙ r)) ⊙ V.loose)
      (((U.loose ⊙ l) ⊙ m) ⊙ (r ⊙ V.loose)) :=
  (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V).uniqueUpToIso
    (splitRestriction U V l m r)

/-- The source isomorphism sends the extension cell to the loose composite of the two
one-sided extension cells and the middle identity. -/
@[simp]
theorem cell_vcomp_beckChevalleySourceIso_hom (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    vcomp (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).cell
        (beckChevalleySourceIso F G l m r).hom (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp (Extension.ofConjointLeft F l).cell (cellId m))
        (Extension.ofCompanionRight r G).cell := by
  unfold beckChevalleySourceIso
  exact (Extension.cell_vcomp_uniqueUpToIso_hom
    (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G) (splitExtension F G l m r)).trans
      (splitExtension_cell F G l m r)

/-- The inverse target isomorphism sends the loose composite of one-sided restriction cells
to the two-sided restriction cell. -/
@[simp]
theorem beckChevalleyTargetIso_inv_vcomp_cell (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    vcomp (beckChevalleyTargetIso U V l m r).inv
        (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V).cell
        (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp (Restriction.ofCompanionLeft U l).cell (cellId m))
        (Restriction.ofConjointRight r V).cell := by
  unfold beckChevalleyTargetIso
  exact (Restriction.uniqueUpToIso_inv_vcomp_cell
    (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V) (splitRestriction U V l m r)).trans
      (splitRestriction_cell U V l m r)

/-- The inverse source isomorphism sends the split extension cell back to the two-sided cell. -/
@[simp]
theorem cell_vcomp_beckChevalleySourceIso_inv (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b') :
    vcomp
        (hcomp
          (hcomp (vcomp (leftUnitorInv l) (hcomp F.unit (cellId l))
            (Category.id_comp f) (Category.id_comp (𝟙 a))) (cellId m))
          (vcomp (rightUnitorInv r) (hcomp (cellId r) G.unit)
            (Category.id_comp (𝟙 b)) (Category.id_comp g)))
        (beckChevalleySourceIso F G l m r).inv (Category.comp_id f) (Category.comp_id g) =
      (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).cell := by
  rw [← Extension.ofConjointLeft_cell, ← Extension.ofCompanionRight_cell]
  unfold beckChevalleySourceIso
  exact (splitExtension_cell F G l m r) ▸
    (Extension.cell_vcomp_uniqueUpToIso_inv
      (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G) (splitExtension F G l m r))

/-- Compatibility with the extension cells uniquely determines the source isomorphism's hom. -/
theorem eq_beckChevalleySourceIso_hom (F : Conjoint f) (G : Companion g)
    (l : Loose a' a) (m : Loose a b) (r : Loose b b')
    (β : Globular ((F.loose ⊙ ((l ⊙ m) ⊙ r)) ⊙ G.loose)
      (((F.loose ⊙ l) ⊙ m) ⊙ (r ⊙ G.loose)))
    (hβ : vcomp (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).cell β
      (Category.comp_id f) (Category.comp_id g) =
        hcomp (hcomp (Extension.ofConjointLeft F l).cell (cellId m))
          (Extension.ofCompanionRight r G).cell) :
    β = (beckChevalleySourceIso F G l m r).hom := by
  unfold beckChevalleySourceIso
  refine Extension.uniqueUpToIso_unique_hom
    (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G) (splitExtension F G l m r) β ?_
  exact hβ.trans (splitExtension_cell F G l m r).symm

/-- Pasting the target isomorphism with the split restriction cell recovers the two-sided cell. -/
@[simp]
theorem beckChevalleyTargetIso_hom_vcomp_cell (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d) :
    vcomp (beckChevalleyTargetIso U V l m r).hom
        (hcomp
          (hcomp (vcomp (hcomp U.counit (cellId l)) (leftUnitor l)
            (Category.comp_id u) (Category.comp_id (𝟙 a))) (cellId m))
          (vcomp (hcomp (cellId r) V.counit) (rightUnitor r)
            (Category.comp_id (𝟙 b)) (Category.comp_id v)))
        (Category.id_comp u) (Category.id_comp v) =
      (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V).cell := by
  rw [← Restriction.ofCompanionLeft_cell, ← Restriction.ofConjointRight_cell]
  unfold beckChevalleyTargetIso
  exact (splitRestriction_cell U V l m r) ▸
    (Restriction.uniqueUpToIso_hom_vcomp_cell
      (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V) (splitRestriction U V l m r))

/-- Compatibility with the restriction cells uniquely determines the target isomorphism's hom. -/
theorem eq_beckChevalleyTargetIso_hom (U : Companion u) (V : Conjoint v)
    (l : Loose c a) (m : Loose a b) (r : Loose b d)
    (β : Globular ((U.loose ⊙ ((l ⊙ m) ⊙ r)) ⊙ V.loose)
      (((U.loose ⊙ l) ⊙ m) ⊙ (r ⊙ V.loose)))
    (hβ : vcomp β (hcomp (hcomp (Restriction.ofCompanionLeft U l).cell (cellId m))
      (Restriction.ofConjointRight r V).cell) (Category.id_comp u) (Category.id_comp v) =
        (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V).cell) :
    β = (beckChevalleyTargetIso U V l m r).hom := by
  unfold beckChevalleyTargetIso
  refine Restriction.uniqueUpToIso_unique_hom
    (Restriction.ofCompanionConjoint U ((l ⊙ m) ⊙ r) V) (splitRestriction U V l m r) β ?_
  exact (splitRestriction_cell U V l m r).symm ▸ hβ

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
theorem Restriction.beckChevalley_ofCompanionConjoint
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K).beckChevalley
        (Extension.ofConjointCompanion P m Q)
        (Extension.ofConjointCompanion F ((H.loose ⊙ m) ⊙ K.loose) G)
        (Restriction.ofCompanionConjoint U ((P.loose ⊙ m) ⊙ Q.loose) V) s t =
      Globular.comp (beckChevalleySourceIso F G H.loose m K.loose).hom
        (Globular.comp
          (hcomp (hcomp (companionConjointSquareComparison H F P U s) (cellId m))
            (conjointCompanionSquareComparison K G Q V t))
          (beckChevalleyTargetIso U V P.loose m Q.loose).inv) := by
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
  erw [beckChevalleyTargetIso_inv_vcomp_cell]
  -- The source iso's codomain is the concrete three-piece split extension.
  erw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm]
  -- The extension cell retains its bundled loose-arrow projection.
  erw [cell_vcomp_beckChevalleySourceIso_hom]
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
        (beckChevalleySourceIso (Conjoint.choose f) (Companion.choose g)
          (Companion.choose h).loose m (Conjoint.choose k).loose).hom
        (Globular.comp
          (hcomp
            (hcomp (companionConjointSquareComparison (Companion.choose h) (Conjoint.choose f)
              (Conjoint.choose p) (Companion.choose u) s) (cellId m))
            (conjointCompanionSquareComparison (Conjoint.choose k) (Companion.choose g)
              (Companion.choose q) (Conjoint.choose v) t))
          (beckChevalleyTargetIso (Companion.choose u) (Conjoint.choose v)
            (Conjoint.choose p).loose m (Companion.choose q).loose).inv) := by
  symm
  apply IsEquipment.beckChevalley_unique s t m
  have hpaste := Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f)
      (((Companion.choose h).loose ⊙ m) ⊙ (Conjoint.choose k).loose) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u)
      (((Conjoint.choose p).loose ⊙ m) ⊙ (Companion.choose q).loose) (Conjoint.choose v)) s t
  rw [Restriction.beckChevalley_ofCompanionConjoint] at hpaste
  simp only [IsEquipment.restrictCell_eq_ofCompanionConjoint,
    IsEquipment.extendCell_eq_ofConjointCompanion]
  -- Normalize the chosen restrict/extend endpoints and the bundled loose-arrow projections.
  exact hpaste

end TauCeti
