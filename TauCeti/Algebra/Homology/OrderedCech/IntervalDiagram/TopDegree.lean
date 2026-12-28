/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.ShortExact
public import TauCeti.Algebra.Homology.TotalComplex.TopDegree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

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

universe w v v' u u'

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

section Map

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D]
  (A : IntervalDiagram S C) (F : C ⥤ D) [F.Additive]

/-- The comparison from the flag complex after applying an additive functor to the image
of the flag complex. On each summand it is the image of the flag inclusion. -/
def flagComplexComp :
    flagComplex (A ⋙ F) ⟶ (F.mapHomologicalComplex (.down ℕ)).obj A.flagComplex where
  f p := flagComplexDesc (A ⋙ F) fun _ hs hp ↦ F.map (A.flagComplexι hs hp)
  comm' := by
    rintro _ p rfl
    refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
    simp only [flagComplexι_d_assoc _ hs hp, Preadditive.sum_comp, Preadditive.zsmul_comp,
      Category.assoc, flagComplexι_flagComplexDesc, Functor.mapHomologicalComplex_obj_d,
      Functor.comp_map]
    rw [← Category.assoc, flagComplexι_flagComplexDesc, ← F.map_comp, flagComplexι_d _ hs hp]
    simp only [Functor.map_sum, Functor.map_zsmul, Functor.map_comp]

@[reassoc (attr := simp)]
theorem flagComplexι_flagComplexComp_f {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ F) hs hp ≫ (A.flagComplexComp F).f p =
      F.map (A.flagComplexι hs hp) :=
  flagComplexι_flagComplexDesc _ _ _ _

/-- The flag comparison is natural for morphisms of interval diagrams. -/
@[reassoc]
theorem flagComplexComp_naturality {A B : IntervalDiagram S C} (f : A ⟶ B) :
    flagComplexMap (Functor.whiskerRight f F) ≫ B.flagComplexComp F =
      A.flagComplexComp F ≫ (F.mapHomologicalComplex (.down ℕ)).map (flagComplexMap f) := by
  ext p : 1
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  simp only [HomologicalComplex.comp_f, flagComplexι_flagComplexMap_f_assoc,
    flagComplexι_flagComplexComp_f, flagComplexι_flagComplexComp_f_assoc,
    Functor.mapHomologicalComplex_map_f, ← F.map_comp, flagComplexι_flagComplexMap_f,
    Functor.whiskerRight_app]

/-- Finite flag complexes commute with additive functors. -/
instance [Finite S] : IsIso (A.flagComplexComp F) := by
  have := Fintype.ofFinite (LinearExtension S)
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro p
  let hc := isColimitMapCoconeCofanMkEquiv F _ _
    (isColimitOfPreserves F (A.isColimitFlagComplexCofan p))
  let e := (isColimitFlagComplexCofan (A ⋙ F) p).coconePointUniqueUpToIso hc
  have he : (A.flagComplexComp F).f p = e.hom := by
    refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
    rw [flagComplexι_flagComplexComp_f]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitFlagComplexCofan (A ⋙ F) p) hc ⟨⟨s, hs, hp⟩⟩).symm
  rw [he]
  infer_instance

end Map

open HomologicalComplex HomologicalComplex₂

section Rows

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [Finite S]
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
  erw [flagComplexRowsSuccIso_hom, flagComplexRowsSuccIso_hom, flagComplexComp_naturality_assoc,
    e.hom.naturality_assoc, Functor.comp_map]
  -- The target uses rowsSucc directly, while the composite uses rowsSuccFunctor.
  erw [Category.assoc, Category.assoc, ← Functor.map_comp,
    ← (rowsSuccFunctor C).map_comp _ (flagComplexMap (Functor.whiskerRight f _))]
  congr 3
  rw [IsIso.comp_inv_eq, Category.assoc, flagComplexComp_naturality, IsIso.inv_hom_id_assoc]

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

/-- Deleting row zero commutes with every map of interval diagrams. -/
@[reassoc]
theorem totalDropRowZero_naturality {A B : IntervalDiagram S (CochainComplex C ℤ)} (f : A ⟶ B) :
    totalMap (Functor.whiskerRight f ((embeddingUpIntLE N).restrictionFunctor C)) ≫
        B.totalDropRowZero h = A.totalDropRowZero h ≫ extendMap
      (totalMap (Functor.whiskerRight f ((embeddingUpIntLE M).restrictionFunctor C)))
      (embeddingDownAdd 1) := by
  rw [totalDropRowZero_def, totalDropRowZero_def, totalMap_eq, totalMap_eq,
    dropRowZero_naturality_assoc, Category.assoc, ← extendMap_comp, ← extendMap_comp,
    ← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
  congr 3
  rw [Iso.comp_inv_eq, Category.assoc, flagComplexRowsSuccIso_hom_naturality,
    Iso.inv_hom_id_assoc]

end Rows

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [Finite S]
  (A : IntervalDiagram S (CochainComplex C ℤ)) {N M : ℤ} (h : M + 1 = N)

/-- If all interval values vanish in degree `N`, deleting that row loses no summands. -/
theorem isIso_totalDropRowZero (h₀ : ∀ i, IsZero ((A.obj i).X N)) :
    IsIso (A.totalDropRowZero h) := by
  let B : IntervalDiagram S (ChainComplex C ℕ) := A ⋙ (embeddingUpIntLE N).restrictionFunctor C
  have hB (i) : IsZero ((B.obj i).X 0) := by
    simp only [B, Functor.comp_obj, Embedding.restrictionFunctor_obj, restriction_X,
      embeddingUpIntLE_f, Nat.cast_zero, sub_zero]
    exact h₀ i
  have hz : IsIso (dropRowZero B.flagComplex) := by
    refine (rowZeroShortComplex_shortExact B.flagComplex).isIso_g_iff.mpr ?_
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext p : 1
    have hc := isColimitOfPreserves (eval C (.down ℕ) 0) (B.isColimitFlagComplexCofan p)
    exact hc.hom_ext fun s ↦ (hB _).eq_of_src _ _
  rw [totalDropRowZero_def]
  exact IsIso.comp_isIso' hz
    (((embeddingDownAdd (1 : ℕ)).extendFunctor C).map_isIso
      (HomologicalComplex₂.total.mapIso (A.flagComplexRowsSuccIso h) (.down ℕ)).inv)

end TauCeti.IntervalDiagram
