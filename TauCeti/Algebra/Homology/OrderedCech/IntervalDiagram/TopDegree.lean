/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.Map
public import TauCeti.Algebra.Homology.TotalComplex.TopDegree
public import TauCeti.Algebra.Homology.Embedding.Restriction.Colimits

/-!
# Changing the top degree of a flag total

For a cochain diagram read in chain degrees `N - •`, lowering the top degree to `N - 1`
deletes row zero of the flag bicomplex. We compare the remaining rows with the flag complex
formed after restriction. The projection `HomologicalComplex₂.dropRowZero` then compares
the totals, and is invertible when the discarded row is zero.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset ComplexShape

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

open HomologicalComplex HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (A : IntervalDiagram S (CochainComplex C ℤ)) {N M : ℤ} (h : M + 1 = N)

/-- The flags formed in chain degrees `M - •` are the rows starting at row one of the
flags formed in degrees `N - •`, for `M + 1 = N`. -/
def flagComplexRowsSuccIso :
    flagComplex (A ⋙ (embeddingUpIntLE M).restrictionFunctor C) ≅
      rowsSucc (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) :=
  asIso (A.flagComplexComp ((embeddingUpIntLE M).restrictionFunctor C)) ≪≫
    (restrictionRowsSuccIso C (e' := embeddingUpIntLE M) (e := embeddingUpIntLE N)
      (fun q ↦ by simp only [embeddingUpIntLE_f]; omega)).app A.flagComplex ≪≫
    (rowsSuccFunctor C).mapIso
      (asIso (A.flagComplexComp ((embeddingUpIntLE N).restrictionFunctor C))).symm

/-- The row comparison uses the flag comparisons at the two top degrees, with the
identification of the restricted bicomplexes between them. -/
theorem flagComplexRowsSuccIso_hom :
    (A.flagComplexRowsSuccIso h).hom =
      A.flagComplexComp ((embeddingUpIntLE M).restrictionFunctor C) ≫
        (restrictionRowsSuccIso C (e' := embeddingUpIntLE M) (e := embeddingUpIntLE N)
          (fun q ↦ by simp only [embeddingUpIntLE_f]; omega)).hom.app A.flagComplex ≫
        (rowsSuccFunctor C).map (inv
          (A.flagComplexComp ((embeddingUpIntLE N).restrictionFunctor C))) := (rfl)

/-- The row comparison respects morphisms of cochain diagrams. -/
@[reassoc]
theorem flagComplexRowsSuccIso_hom_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)}
    (f : A ⟶ B) :
    flagComplexMap (Functor.whiskerRight f ((embeddingUpIntLE M).restrictionFunctor C)) ≫
        (B.flagComplexRowsSuccIso h).hom =
      (A.flagComplexRowsSuccIso h).hom ≫ rowsSuccMap (flagComplexMap
        (Functor.whiskerRight f ((embeddingUpIntLE N).restrictionFunctor C))) := by
  let e := restrictionRowsSuccIso C (e' := embeddingUpIntLE M) (e := embeddingUpIntLE N)
    (fun q ↦ by simp only [embeddingUpIntLE_f]; omega)
  have sq (n : ℤ) := CommSq.mk (flagComplexComp_naturality
    ((embeddingUpIntLE n).restrictionFunctor C) f)
  have mid := CommSq.mk (e.hom.naturality (flagComplexMap f))
  have last := CommSq.vert_inv
    (g := asIso (A.flagComplexComp ((embeddingUpIntLE N).restrictionFunctor C)))
    (h := asIso (B.flagComplexComp ((embeddingUpIntLE N).restrictionFunctor C))) (sq N)
  exact ((sq M).vert_comp (mid.vert_comp ((rowsSuccFunctor C).map_commSq last))).w

/-- On a surviving flag the inverse comparison identifies degree `N - (q + 1)`
with `M - q` without a sign. -/
@[reassoc (attr := simp)]
theorem flagComplexι_f_flagComplexRowsSuccIso_inv_f_f {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) (q : ℕ) :
    (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f (q + 1) ≫
        ((A.flagComplexRowsSuccIso h).inv.f p).f q =
      ((A.obj (op (flagInterval hs))).XIsoOfEq
        (show N - ((q + 1 : ℕ) : ℤ) = M - (q : ℤ) by omega)).hom ≫
        (flagComplexι (A ⋙ (embeddingUpIntLE M).restrictionFunctor C) hs hp).f q := by
  let a (n : ℤ) (r : ℕ) :=
    ((A.flagComplexComp ((embeddingUpIntLE n).restrictionFunctor C)).f p).f r
  have ha (n : ℤ) (r : ℕ) :
      (flagComplexι (A ⋙ (embeddingUpIntLE n).restrictionFunctor C) hs hp).f r ≫ a n r =
        (A.flagComplexι hs hp).f (n - (r : ℤ)) :=
    congr_hom (A.flagComplexι_flagComplexComp_f ((embeddingUpIntLE n).restrictionFunctor C)
      hs hp) r
  have hq : N - ((q + 1 : ℕ) : ℤ) = M - (q : ℤ) := by omega
  have he : ((A.flagComplexRowsSuccIso h).inv.f p).f q =
      a N (q + 1) ≫ ((A.flagComplex.X p).XIsoOfEq hq).hom ≫ inv (a M q) := by
    let e := restrictionRowsSuccIso C (e' := embeddingUpIntLE M) (e := embeddingUpIntLE N)
      (fun r ↦ by simp only [embeddingUpIntLE_f]; omega)
    have he' : ((e.inv.app A.flagComplex).f p).f q = ((A.flagComplex.X p).XIsoOfEq hq).hom :=
      restrictionRowsSuccIso_inv_app_f_f _ _ _ _ _
    rw [← Category.assoc, ← he']
    simp only [flagComplexRowsSuccIso, Iso.trans_inv, asIso_inv, comp_f, Hom.inv_f_apply]
    rfl
  have lower := (IsIso.comp_inv_eq (a M q)).mpr (ha M q).symm
  simp only [he, reassoc_of% (ha N (q + 1)), XIsoOfEq_hom_naturality_assoc, lower]

variable [HasZeroObject C] [HasFiniteCoproducts C]

/-- Deleting row zero from the total, with the induced identification of the surviving rows.
Extension along `n ↦ n + 1` keeps their original total degrees. -/
def totalDropRowZero :
    total (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) ⟶
      (total (A ⋙ (embeddingUpIntLE M).restrictionFunctor C)).extend (embeddingDownAdd 1) :=
  dropRowZero _ ≫ extendMap
    (HomologicalComplex₂.total.map (A.flagComplexRowsSuccIso h).inv (.down ℕ)) (embeddingDownAdd 1)

theorem totalDropRowZero_def :
    A.totalDropRowZero h = dropRowZero _ ≫ extendMap
      (HomologicalComplex₂.total.map (A.flagComplexRowsSuccIso h).inv (.down ℕ))
      (embeddingDownAdd 1) := (rfl)

/-- Flags in the discarded top degree project to zero. -/
@[reassoc (attr := simp)]
theorem flagComplexι_f_ιTotal_totalDropRowZero_f_zero {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) (n : ℕ) (hn) :
    (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f 0 ≫
        ιTotal (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (.down ℕ)
          p 0 n hn ≫ (A.totalDropRowZero h).f n = 0 := by
  simp only [totalDropRowZero_def, comp_f, ιTotal_dropRowZero_f_zero_assoc, zero_comp, comp_zero]

/-- A surviving flag retains its cochain degree and its inclusion in the total. -/
@[reassoc (attr := simp)]
theorem flagComplexι_f_ιTotal_totalDropRowZero_f_succ {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) (q n : ℕ) (hn) :
    (flagComplexι (A ⋙ (embeddingUpIntLE N).restrictionFunctor C) hs hp).f (q + 1) ≫
        ιTotal (flagComplex (A ⋙ (embeddingUpIntLE N).restrictionFunctor C)) (.down ℕ)
          p (q + 1) (n + 1) hn ≫ (A.totalDropRowZero h).f (n + 1) =
      ((A.obj (op (flagInterval hs))).XIsoOfEq
        (show N - ((q + 1 : ℕ) : ℤ) = M - (q : ℤ) by omega)).hom ≫
        (flagComplexι (A ⋙ (embeddingUpIntLE M).restrictionFunctor C) hs hp).f q ≫
        ιTotal (flagComplex (A ⋙ (embeddingUpIntLE M).restrictionFunctor C)) (.down ℕ)
          p q n (by simp at hn ⊢; omega) ≫
        ((total (A ⋙ (embeddingUpIntLE M).restrictionFunctor C)).extendXIso
          (embeddingDownAdd 1) (embeddingDownAdd_f 1 n)).inv := by
  simp only [totalDropRowZero_def, comp_f, ιTotal_dropRowZero_f_succ_assoc,
    extendMap_f _ (embeddingDownAdd 1) (embeddingDownAdd_f 1 n), Iso.inv_hom_id_assoc,
    ιTotal_map_assoc, flagComplexι_f_flagComplexRowsSuccIso_inv_f_f_assoc]

/-- Deleting row zero commutes with every map of interval diagrams. -/
@[reassoc]
theorem totalDropRowZero_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)} (f : A ⟶ B) :
    totalMap (Functor.whiskerRight f ((embeddingUpIntLE N).restrictionFunctor C)) ≫
        B.totalDropRowZero h = A.totalDropRowZero h ≫ extendMap
      (totalMap (Functor.whiskerRight f ((embeddingUpIntLE M).restrictionFunctor C)))
      (embeddingDownAdd 1) := by
  have sq := CommSq.mk (flagComplexRowsSuccIso_hom_naturality h f)
  have proj := CommSq.mk (dropRowZero_naturality
    (flagComplexMap (Functor.whiskerRight f ((embeddingUpIntLE N).restrictionFunctor C))))
  let F := HomologicalComplex₂.totalFunctor C (.down ℕ) (.down ℕ) (.down ℕ) ⋙
    (embeddingDownAdd 1).extendFunctor C
  rw [totalMap_eq, totalMap_eq, totalDropRowZero_def, totalDropRowZero_def]
  exact (proj.vert_comp (F.map_commSq sq.vert_inv)).w

/-- The projection is natural after extending back to cochain degrees and comparing
the successive extensions with extension from the lower bound. -/
theorem totalDropRowZero_commSq {A B : IntervalDiagram S (CochainComplex C ℤ)} (f : A ⟶ B)
    (e : (embeddingDownAdd 1).extendFunctor C ⋙ (embeddingUpIntLE N).extendFunctor C ⟶
      (embeddingUpIntLE M).extendFunctor C) :
    CommSq
      (extendMap (totalMap (Functor.whiskerRight f ((embeddingUpIntLE N).restrictionFunctor C)))
        (embeddingUpIntLE N))
      (extendMap (A.totalDropRowZero h) (embeddingUpIntLE N) ≫ e.app _)
      (extendMap (B.totalDropRowZero h) (embeddingUpIntLE N) ≫ e.app _)
      (extendMap (totalMap (Functor.whiskerRight f ((embeddingUpIntLE M).restrictionFunctor C)))
        (embeddingUpIntLE M)) := by
  have sq := CommSq.mk (totalDropRowZero_naturality h f)
  have lower := CommSq.mk (e.naturality (totalMap
    (Functor.whiskerRight f ((embeddingUpIntLE M).restrictionFunctor C))))
  exact (((embeddingUpIntLE N).extendFunctor C).map_commSq sq).vert_comp lower

/-- If all interval values vanish in degree `N`, deleting that row loses no summands. -/
theorem isIso_totalDropRowZero (h₀ : ∀ i, IsZero ((A.obj i).X N)) :
    IsIso (A.totalDropRowZero h) := by
  let B : IntervalDiagram S (ChainComplex C ℕ) := A ⋙ (embeddingUpIntLE N).restrictionFunctor C
  have hB (i) : IsZero ((B.obj i).X 0) := by
    simp only [B, Functor.comp_obj, Embedding.restrictionFunctor_obj, restriction_X,
      embeddingUpIntLE_f, Nat.cast_zero, sub_zero]
    exact h₀ i
  have hz : IsIso (dropRowZero B.flagComplex) := by
    refine isIso_dropRowZero _ fun p ↦ (IsZero.iff_id_eq_zero _).2 ?_
    have hc := isColimitOfPreserves (eval C (.down ℕ) 0) (B.isColimitFlagComplexCofan p)
    exact hc.hom_ext fun s ↦ (hB _).eq_of_src _ _
  rw [totalDropRowZero_def]
  exact IsIso.comp_isIso' hz
    (((embeddingDownAdd (1 : ℕ)).extendFunctor C).map_isIso
      (HomologicalComplex₂.total.mapIso (A.flagComplexRowsSuccIso h) (.down ℕ)).inv)

end TauCeti.IntervalDiagram
