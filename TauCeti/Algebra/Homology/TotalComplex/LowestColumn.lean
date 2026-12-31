/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# The lowest column of a double complex

Let `K` be a double complex in a preadditive category with finite coproducts. Suppose its columns
vanish in positions `p < -b` and both `K` and its upper truncation `K.upperColumns b` admit total
complexes (`K.HasTotal (.up ℤ)` and `(K.upperColumns b).HasTotal (.up ℤ)`).

The column in position `-b` is a quotient of `K`, so the total complex of
`K` projects to the shift `(K.X (-b))⟦b⟧`. The kernel is the total complex of the columns in
positions `p > -b`, and the sequence is split in each degree. After projection to the next column
and identification of the shifts, the connecting map is the shift by `b` of the horizontal
differential of `K` from position `-b` to position `-b + 1`.

## Main definitions

* `HomologicalComplex₂.totalToColumn`: the projection of the total complex to the lowest column.
* `HomologicalComplex₂.upperColumns`: the double complex of the other columns.
* `HomologicalComplex₂.upperColumnsι` and `HomologicalComplex₂.upperColumnsRetraction`: the
  inclusion and its retraction on each column.
* `HomologicalComplex₂.lowestColumnShortComplex`: the short complex of the projection.
* `HomologicalComplex₂.lowestColumnSplitting`: the splitting in each degree.

## Main results

* `HomologicalComplex₂.homOfDegreewiseSplit_comp_shift_totalToColumn`: the connecting map and
  the horizontal differential.

## Implementation notes

The short complex is the image of `HomologicalComplex₂.totalShortComplex` of the brutal truncation
`CochainComplex.stupidTruncShortComplex K (-b)` of `K` in its columns, and its splitting is the
image of `HomologicalComplex₂.totalShortComplexSplitting`. The total complex of the lowest column is
identified with the shifted column by `HomologicalComplex₂.shiftIsoTotalOfIsZero`.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (b : ℤ)

/-- The double complex of the columns of `K` in positions `p > -b`. -/
noncomputable abbrev upperColumns :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE (-b + 1))

/-- The inclusion of the columns in positions `p > -b`. -/
noncomputable abbrev upperColumnsι : K.upperColumns b ⟶ K :=
  K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (-b + 1))

/-- The projection to the columns in positions `p > -b`. It need not commute with the horizontal
differentials. -/
noncomputable def upperColumnsRetraction (p : ℤ) : K.X p ⟶ (K.upperColumns b).X p :=
  (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).r

/-- The projection to the upper columns is a retraction of the inclusion. -/
@[reassoc (attr := simp)]
lemma upperColumnsι_upperColumnsRetraction (p : ℤ) :
    (K.upperColumnsι b).f p ≫ K.upperColumnsRetraction b p = 𝟙 _ :=
  -- Evaluating the first arrow gives the inclusion component, and r is the retraction.
  (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).f_r

/-- In positions `p > -b` the projection to the upper columns is inverse to the inclusion. -/
@[reassoc (attr := simp)]
lemma upperColumnsRetraction_upperColumnsι {p : ℤ} (hp : -b < p) :
    K.upperColumnsRetraction b p ≫ (K.upperColumnsι b).f p = 𝟙 _ := by
  let σ := CochainComplex.stupidTruncShortComplexSplitting K (-b) p
  have hs : σ.s = 0 :=
    (CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X K (-b) hp).eq_of_src _ _
  have h := σ.r_f
  rw [hs, comp_zero, sub_zero] at h
  -- The evaluated first arrow is the inclusion and σ.r is upperColumnsRetraction.
  exact h

/-- The retraction to the upper columns vanishes at the cutoff. -/
private lemma upperColumnsRetraction_lowest_eq_zero : K.upperColumnsRetraction b (-b) = 0 :=
  (isZero_stupidTrunc_embeddingUpIntGE_X K (-b + 1) (i := -b) (by lia)).eq_of_tgt _ _

section Total

variable [HasFiniteCoproducts C] [K.HasTotal (ComplexShape.up ℤ)]
  (hK : ∀ p, p < -b → IsZero (K.X p))

/-- The brutal truncation of `K` in positions `≤ -b`, concentrated at `-b` under the bound `hK`. -/
private noncomputable abbrev lowestColumn :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  K.stupidTrunc (ComplexShape.embeddingUpIntLE (-b))

omit [HasFiniteCoproducts C] [K.HasTotal (ComplexShape.up ℤ)] in
include hK in
private lemma isZero_lowestColumn_X {p : ℤ} (hp : p ≠ -b) : IsZero ((K.lowestColumn b).X p) :=
  CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero K (-b) (-b) hK (by lia)

omit [K.HasTotal (ComplexShape.up ℤ)] in
include hK in
private lemma hasTotal_lowestColumn : (K.lowestColumn b).HasTotal (ComplexShape.up ℤ) :=
  hasTotal_of_isZero_X _ (-b) (-b) fun _ hp ↦ K.isZero_lowestColumn_X b hK (by lia)

/-- The total complex of the brutal truncation of `K` in positions `≤ -b`, which is concentrated
in position `-b`, is the shift of the column `K.X (-b)` by `b`. -/
private noncomputable def lowestColumnTotalIso :
    haveI := K.hasTotal_lowestColumn b hK
    (K.lowestColumn b).total (ComplexShape.up ℤ) ≅ (K.X (-b))⟦b⟧ :=
  haveI := K.hasTotal_lowestColumn b hK
  haveI := K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE (-b)) (i := 0) (i' := -b)
    (by simp)
  (shiftIsoTotalOfIsZero _ (-b) fun _ hp ↦ K.isZero_lowestColumn_X b hK hp).symm ≪≫
    (CategoryTheory.shiftFunctor _ (-(-b))).mapIso
      (asIso ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f (-b))).symm ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b 0 (-(-b)) (by lia)).app _ ≪≫
    (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app _

omit [K.HasTotal (ComplexShape.up ℤ)] in
private lemma lowestColumnTotalIso_inv_f (n : ℤ) :
    haveI := K.hasTotal_lowestColumn b hK
    (K.lowestColumnTotalIso b hK).inv.f n =
      ((K.X (-b)).XIsoOfEq (by lia : n + b = n + -(-b))).hom ≫
        ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f (-b)).f (n + -(-b)) ≫
          (K.lowestColumn b).ιTotal (ComplexShape.up ℤ) (-b) (n + -(-b)) n (by simp) := by
  simp [lowestColumnTotalIso, shiftFunctorAdd'_inv_app_f', shiftFunctorZero_inv_app_f,
    XIsoOfEq_shift]

/-- The projection of the total complex of a double complex to its lowest column. If the columns of
`K` vanish in positions `p < -b`, this is a chain map to the shift by `b` of the column in position
`-b`. -/
noncomputable def totalToColumn : K.total (ComplexShape.up ℤ) ⟶ (K.X (-b))⟦b⟧ :=
  haveI := K.hasTotal_lowestColumn b hK
  total.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))) (ComplexShape.up ℤ) ≫
    (K.lowestColumnTotalIso b hK).hom

/-- The projection to the lowest column is the identity on that column. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToColumn_f (q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (-b, q) = n) :
    K.ιTotal (ComplexShape.up ℤ) (-b) q n h ≫ (K.totalToColumn b hK).f n =
      ((K.X (-b)).XIsoOfEq (by simp only [ComplexShape.π_def] at h; lia : q = n + b)).hom := by
  have := K.hasTotal_lowestColumn b hK
  obtain rfl : q = n + -(-b) := by simp only [ComplexShape.π_def] at h; lia
  rw [← cancel_mono ((K.lowestColumnTotalIso b hK).inv.f n), Category.assoc, ← comp_f]
  simp [totalToColumn, lowestColumnTotalIso_inv_f]

/-- The projection to the lowest column vanishes on the other columns. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToColumn_f_of_ne {p q n : ℤ}
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (hp : p ≠ -b) :
    K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (K.totalToColumn b hK).f n = 0 := by
  have := K.hasTotal_lowestColumn b hK
  have h₀ : ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f p).f q = 0 :=
    ((eval C _ q).map_isZero (K.isZero_lowestColumn_X b hK hp)).eq_of_tgt _ _
  rw [totalToColumn, comp_f, ιTotal_map_assoc, h₀, zero_comp]

/-- If all the other columns vanish, projection to the shifted lowest column is an isomorphism. -/
lemma isIso_totalToColumn_of_isZero_X (h : ∀ p, -b < p → IsZero (K.X p)) :
    IsIso (K.totalToColumn b hK) := by
  have := K.hasTotal_lowestColumn b hK
  let π := K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))
  have (n : ℤ) : IsIso ((total.map π (ComplexShape.up ℤ)).f n) :=
    K.isIso_total_map_πStupidTrunc_f (-b) n fun p hp ↦
      (eval C _ _).map_isZero (h p hp)
  have := HomologicalComplex.Hom.isIso_of_components (total.map π (ComplexShape.up ℤ))
  unfold totalToColumn
  infer_instance

variable [(K.upperColumns b).HasTotal (ComplexShape.up ℤ)]

/-- The projection to the lowest column vanishes on the total complex of the other columns. -/
@[reassoc (attr := simp)]
lemma total_map_upperColumnsι_totalToColumn :
    total.map (K.upperColumnsι b) (ComplexShape.up ℤ) ≫ K.totalToColumn b hK = 0 := by
  have := K.hasTotal_lowestColumn b hK
  have h : total.map (K.upperColumnsι b) (ComplexShape.up ℤ) ≫
      total.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))) (ComplexShape.up ℤ) = 0 :=
    (totalShortComplex (ComplexShape.up ℤ) (CochainComplex.stupidTruncShortComplex K (-b))).zero
  rw [totalToColumn, reassoc_of% h, zero_comp]

/-- The total complex of the upper columns, the total complex of `K` and the shifted lowest column
form a short complex. -/
noncomputable abbrev lowestColumnShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk _ _ (K.total_map_upperColumnsι_totalToColumn b hK)

/-- The short complex of the lowest column is isomorphic to the short complex of total complexes
of the brutal truncations of `K`. -/
private noncomputable def lowestColumnShortComplexIso :
    haveI := K.hasTotal_lowestColumn b hK
    totalShortComplex (ComplexShape.up ℤ) (CochainComplex.stupidTruncShortComplex K (-b)) ≅
      K.lowestColumnShortComplex b hK :=
  haveI := K.hasTotal_lowestColumn b hK
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (K.lowestColumnTotalIso b hK) (by simp)
    (by simp [totalToColumn])

/-- The short complex of the lowest column is split in each degree by the inclusion of that
column. -/
noncomputable def lowestColumnSplitting (n : ℤ) :
    ((K.lowestColumnShortComplex b hK).map (eval C _ n)).Splitting :=
  haveI := K.hasTotal_lowestColumn b hK
  (totalShortComplexSplitting (ComplexShape.up ℤ) (CochainComplex.stupidTruncShortComplex K (-b))
    (fun p q ↦ (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).map (eval C _ q))
      n).ofIso ((eval C _ n).mapShortComplex.mapIso (K.lowestColumnShortComplexIso b hK))

/-- The retraction from the coproduct is induced by the columnwise retractions followed by
the corresponding summand inclusions in the total of the upper columns. -/
@[simp]
lemma lowestColumnSplitting_r (n : ℤ) :
    (K.lowestColumnSplitting b hK n).r = K.totalDesc fun p q h ↦
      (K.upperColumnsRetraction b p).f q ≫
        (K.upperColumns b).ιTotal (ComplexShape.up ℤ) p q n h := by
  have := K.hasTotal_lowestColumn b hK
  refine total.hom_ext _ fun p q h ↦ ?_
  rw [lowestColumnSplitting, ShortComplex.Splitting.ofIso_r]
  dsimp [lowestColumnShortComplexIso, ShortComplex.isoMk, ShortComplex.homMk]
  rw [Category.id_comp, Category.comp_id, ι_totalDesc]
  rw [ιTotal_totalShortComplexSplitting_r _ (CochainComplex.stupidTruncShortComplex K (-b)),
    ShortComplex.Splitting.map_r]
  simp only [upperColumnsRetraction, eval_map]

/-- The section of the splitting is the inclusion of the lowest column. -/
@[simp]
lemma lowestColumnSplitting_s (n : ℤ) :
    (K.lowestColumnSplitting b hK n).s = K.ιTotal (ComplexShape.up ℤ) (-b) (n + b) n (by simp) := by
  have h := congrArg (K.ιTotal (ComplexShape.up ℤ) (-b) (n + b) n (by simp) ≫ ·)
    (K.lowestColumnSplitting b hK n).g_s
  simpa [lowestColumnShortComplex, upperColumnsRetraction_lowest_eq_zero] using h

/-- **The connecting map of the lowest column.** From the column in position `-b` shifted by
`b`, take the connecting map into the total of the upper columns shifted by one. Follow it by
the shifted projection to the next column and its identification with the original column in
position `-b'`. This gives the horizontal differential shifted by `b`, with its target reindexed
by the shift addition isomorphism. -/
lemma homOfDegreewiseSplit_comp_shift_totalToColumn {b' : ℤ} (hb : b' + 1 = b) :
    homOfDegreewiseSplit _ (K.lowestColumnSplitting b hK) ≫
        ((K.upperColumns b).totalToColumn b'
          (fun _ _ ↦ isZero_stupidTrunc_embeddingUpIntGE_X K (-b + 1) (by lia)) ≫
          ((K.upperColumnsι b).f (-b'))⟦b'⟧')⟦(1 : ℤ)⟧' =
      (K.d (-b) (-b'))⟦b⟧' ≫
        (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b' 1 b hb).hom.app _ := by
  ext n
  have h₁ : (ComplexShape.up ℤ).Rel (-b) (-b') := by simp only [ComplexShape.up_Rel]; lia
  have h₂ : (ComplexShape.up ℤ).Rel (n + b) (n + b + 1) := by
    simp only [ComplexShape.up_Rel]
  have hι : (K.upperColumnsRetraction b (-b')).f (n + b) ≫
      (((K.upperColumns b).X (-b')).XIsoOfEq (by lia : n + b = n + 1 + b')).hom ≫
        ((K.upperColumnsι b).f (-b')).f (n + 1 + b') =
      ((K.X (-b')).XIsoOfEq (by lia)).hom := by
    rw [← HomologicalComplex.XIsoOfEq_hom_naturality, ← HomologicalComplex.comp_f_assoc,
      K.upperColumnsRetraction_upperColumnsι b (by lia), HomologicalComplex.id_f, Category.id_comp]
  -- Reduce the short complex projections and evaluate the shifted composites
  -- using the definitional equations comp_f and shiftFunctor_map_f'.
  dsimp
  simp only [homOfDegreewiseSplit_f, cocycleOfDegreewiseSplit, HomComplex.Cocycle.mk_coe,
    HomComplex.Cochain.mk_v, lowestColumnSplitting_s, lowestColumnSplitting_r]
  have h₁' : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (-b', n + b) = n + 1 := by
    simp only [ComplexShape.π_def]
    lia
  rw [shiftFunctorAdd'_hom_app_f']
  simp [K.ιTotal_total_d_of_rel_assoc _ h₁ h₂ _ h₁',
    upperColumnsRetraction_lowest_eq_zero, hι]

end Total

end HomologicalComplex₂
