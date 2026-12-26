/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.OfInternal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.ToInternal

/-!
# Round-trip category isomorphism between internal and pseudo double categories

Given `I : InternalPseudoDoubleCategory D₀ D₁`, applying the loose-arrow category construction
to `TauCeti.PseudoDoubleCategory.ofInternal I` returns `D₁` up to a strict isomorphism of
categories `TauCeti.InternalPseudoDoubleCategory.looseArrowIsoCat I` over `D₀ × D₀` that preserves
`unit` and `comp`, with componentwise compatibility for the coherence isomorphisms. Conversely,
for any
`PseudoDoubleCategory D`, `TauCeti.InternalPseudoDoubleCategory.ofInternalToInternalLooseEquiv`
and `TauCeti.InternalPseudoDoubleCategory.ofInternalToInternalCellEquiv` compare
`ofInternal (toInternal D)` with `D`.

## Main declarations

* `TauCeti.InternalPseudoDoubleCategory.looseArrowIsoCat` and
  `TauCeti.InternalPseudoDoubleCategory.composablePairIsoCat`: strict category isomorphisms over
  `D₀ × D₀` showing that `LooseArrow` of `ofInternal I` recovers `D₁` together with its unit,
  composition, and componentwise coherence compatibility.
* `TauCeti.InternalPseudoDoubleCategory.ofInternalToInternalLooseEquiv` and
  `TauCeti.InternalPseudoDoubleCategory.ofInternalToInternalCellEquiv`: equivalences comparing the
  loose arrows and cells of `ofInternal (toInternal D)` with those of `D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

namespace InternalPseudoDoubleCategory

section RoundTrip

variable {D₀ : Type u} [Category.{v} D₀] {D₁ : Type w} [Category.{x} D₁]
variable (I : _root_.TauCeti.InternalPseudoDoubleCategory.{u, v, w, x} D₀ D₁)

private theorem looseArrow_eqToHom_cell_val
    {X Y : @LooseArrow D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct}
    (h : X = Y) :
    let inst := PseudoDoubleCategory.ofInternal I
    I.cellVal (eqToHom h).cell = eqToHom (congrArg (fun Z => I.looseVal Z.loose) h) := by
  subst h; rfl

/-- Strict isomorphism between the loose-arrow category of `PseudoDoubleCategory.ofInternal I`
and `D₁`. The theorems `looseArrowIsoCat_functor_comp_srcTgt`,
`unit_comp_looseArrowIsoCat_functor`, and `composablePairIsoCat_functor_comp` express its
compatibility with boundaries, units, and composition. The theorems
`looseArrowIsoCat_functor_map_leftUnitor`, `looseArrowIsoCat_functor_map_rightUnitor`, and
`looseArrowIsoCat_functor_map_associator` express componentwise coherence compatibility.
The body is exposed so the object projections in the dependent morphism formulas compute. -/
@[expose]
def looseArrowIsoCat :
    @IsoCat
      (@LooseArrow D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct)
      D₁
      (@LooseArrow.category D₀ _ (PseudoDoubleCategory.ofInternal I))
      _ where
  functor :=
    letI := PseudoDoubleCategory.ofInternal I
    { obj X := I.looseVal X.loose
      map φ := I.cellVal φ.cell }
  inverse :=
    letI := PseudoDoubleCategory.ofInternal I
    { obj m := ⟨I.src.obj m, I.tgt.obj m, I.looseMk m rfl rfl⟩
      map α := ⟨I.src.map α, I.tgt.map α, I.cellMk α (by simp) (by simp)⟩
      map_id _ := LooseArrow.Hom.ext (by simp) (by simp)
        (I.cell_ext (by
          simp only [LooseArrow.id_cell]
          rw [PseudoDoubleCategory.ofInternal_cell_cast_val]
          simp))
      map_comp _ _ := LooseArrow.Hom.ext (by simp) (by simp)
        (I.cell_ext (by
          simp only [LooseArrow.comp_cell]
          rw [PseudoDoubleCategory.ofInternal_cell_cast_val, ofInternal_vcomp_val]
          simp)) }
  unit_eq := by
    let _inst := PseudoDoubleCategory.ofInternal I
    refine Functor.ext (fun X => ?_) fun {X Y} φ => ?_
    · exact LooseArrow.ext (I.looseVal_prop X.loose).1.symm
        (I.looseVal_prop X.loose).2.symm
        (I.loose_ext (PseudoDoubleCategory.ofInternal_loose_cast_val I X.loose
          (I.looseVal_prop X.loose).1.symm (I.looseVal_prop X.loose).2.symm))
    · refine LooseArrow.Hom.ext ?_ ?_ ?_
      · simp only [Functor.id_map, Functor.comp_map, LooseArrow.comp_left,
          LooseArrow.eqToHom_left, (I.cellVal_prop φ.cell).1]
        simp
      · simp only [Functor.id_map, Functor.comp_map, LooseArrow.comp_right,
          LooseArrow.eqToHom_right, (I.cellVal_prop φ.cell).2]
        simp
      · apply I.cell_ext
        simp only [Functor.id_map, Functor.comp_map, LooseArrow.comp_cell]
        rw [PseudoDoubleCategory.ofInternal_cell_cast_val, ofInternal_vcomp_val,
          ofInternal_vcomp_val, looseArrow_eqToHom_cell_val, looseArrow_eqToHom_cell_val]
        simp
  counit_eq := Functor.hext (fun _ => rfl) fun _ _ _ => by
    dsimp only [Functor.comp_map, Functor.id_map]
    simp only [cellVal_cellMk]
    rfl

@[simp]
theorem looseArrowIsoCat_functor_obj
    (X : @LooseArrow D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct) :
    (looseArrowIsoCat I).functor.obj X =
      I.looseVal (@LooseArrow.loose D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X) := by
  rfl

@[simp]
theorem looseArrowIsoCat_functor_map
    {X Y : @LooseArrow D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct}
    (φ : @LooseArrow.Hom D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y) :
    (looseArrowIsoCat I).functor.map φ =
      I.cellVal (@LooseArrow.Hom.cell D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y φ) := by
  rfl

@[simp]
theorem looseArrowIsoCat_inverse_obj (m : D₁) :
    (looseArrowIsoCat I).inverse.obj m =
      @LooseArrow.mk D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
        (I.src.obj m) (I.tgt.obj m) (I.looseMk m rfl rfl) := by
  rfl

@[simp]
theorem looseArrowIsoCat_inverse_map_left {m n : D₁} (α : m ⟶ n) :
    @LooseArrow.Hom.left D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((looseArrowIsoCat I).inverse.obj m) ((looseArrowIsoCat I).inverse.obj n)
      ((looseArrowIsoCat I).inverse.map α) = I.src.map α :=
  rfl

@[simp]
theorem looseArrowIsoCat_inverse_map_right {m n : D₁} (α : m ⟶ n) :
    @LooseArrow.Hom.right D₀ _ (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((looseArrowIsoCat I).inverse.obj m) ((looseArrowIsoCat I).inverse.obj n)
      ((looseArrowIsoCat I).inverse.map α) = I.tgt.map α :=
  rfl

@[simp]
theorem looseArrowIsoCat_inverse_map_cell_val {m n : D₁} (α : m ⟶ n) :
    I.cellVal (@LooseArrow.Hom.cell D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((looseArrowIsoCat I).inverse.obj m) ((looseArrowIsoCat I).inverse.obj n)
      ((looseArrowIsoCat I).inverse.map α)) = α := by
  dsimp only [looseArrowIsoCat]
  rw [cellVal_cellMk]

/-- The inverse of `looseArrowIsoCat I` commutes strictly with `src`. -/
theorem looseArrowIsoCat_inverse_comp_src :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).inverse
      (@PseudoDoubleCategory.src D₀ _ (PseudoDoubleCategory.ofInternal I)) = I.src :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The inverse of `looseArrowIsoCat I` commutes strictly with `tgt`. -/
theorem looseArrowIsoCat_inverse_comp_tgt :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).inverse
      (@PseudoDoubleCategory.tgt D₀ _ (PseudoDoubleCategory.ofInternal I)) = I.tgt :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The inverse of `looseArrowIsoCat I` commutes strictly with `srcTgt`. -/
theorem looseArrowIsoCat_inverse_comp_srcTgt :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).inverse
      (@PseudoDoubleCategory.srcTgt D₀ _ (PseudoDoubleCategory.ofInternal I)) = I.srcTgt :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The functor of `looseArrowIsoCat I` commutes strictly with `src`. -/
theorem looseArrowIsoCat_functor_comp_src :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).functor I.src =
      @PseudoDoubleCategory.src D₀ _ (PseudoDoubleCategory.ofInternal I) := by
  apply (looseArrowIsoCat I).symm.functor_comp_injective
  rw [IsoCat.symm_functor, ← Functor.assoc, (looseArrowIsoCat I).counit_eq,
    Functor.id_comp, looseArrowIsoCat_inverse_comp_src]

/-- The functor of `looseArrowIsoCat I` commutes strictly with `tgt`. -/
theorem looseArrowIsoCat_functor_comp_tgt :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).functor I.tgt =
      @PseudoDoubleCategory.tgt D₀ _ (PseudoDoubleCategory.ofInternal I) := by
  apply (looseArrowIsoCat I).symm.functor_comp_injective
  rw [IsoCat.symm_functor, ← Functor.assoc, (looseArrowIsoCat I).counit_eq,
    Functor.id_comp, looseArrowIsoCat_inverse_comp_tgt]

/-- The functor of `looseArrowIsoCat I` commutes strictly with `srcTgt`. -/
theorem looseArrowIsoCat_functor_comp_srcTgt :
    @Functor.comp _ _ _ _ _ _ (looseArrowIsoCat I).functor I.srcTgt =
      @PseudoDoubleCategory.srcTgt D₀ _ (PseudoDoubleCategory.ofInternal I) := by
  apply (looseArrowIsoCat I).symm.functor_comp_injective
  rw [IsoCat.symm_functor, ← Functor.assoc, (looseArrowIsoCat I).counit_eq,
    Functor.id_comp, looseArrowIsoCat_inverse_comp_srcTgt]

/-- The functor of `looseArrowIsoCat I` preserves the loose unit functor. -/
theorem unit_comp_looseArrowIsoCat_functor :
    @Functor.comp _ _ _ _ _ _
      (@PseudoDoubleCategory.unit D₀ _ (PseudoDoubleCategory.ofInternal I))
      (looseArrowIsoCat I).functor = I.unit :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The inverse of `looseArrowIsoCat I` preserves the loose unit functor. -/
theorem unit_comp_looseArrowIsoCat_inverse :
    @Functor.comp _ _ _ _ _ _ I.unit (looseArrowIsoCat I).inverse =
      @PseudoDoubleCategory.unit D₀ _ (PseudoDoubleCategory.ofInternal I) := by
  apply (looseArrowIsoCat I).comp_functor_injective
  rw [Functor.assoc, (looseArrowIsoCat I).counit_eq, Functor.comp_id,
    unit_comp_looseArrowIsoCat_functor]

/-- Strict isomorphism of categories between `LooseArrow.ComposablePair D₀` (for `ofInternal I`)
and the strict pullback `StrictCategoricalPullback I.tgt I.src` of composable pairs in `D₁`.
The body is exposed so the object projections in the dependent morphism formulas compute. -/
@[expose]
def composablePairIsoCat :
    @IsoCat
      (@LooseArrow.ComposablePair D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct)
      (StrictCategoricalPullback I.tgt I.src)
      (@LooseArrow.ComposablePair.category D₀ _ (PseudoDoubleCategory.ofInternal I))
      _ where
  functor :=
    letI := PseudoDoubleCategory.ofInternal I
    StrictCategoricalPullback.lift
      (LooseArrow.ComposablePair.fst D₀ ⋙ (looseArrowIsoCat I).functor)
      (LooseArrow.ComposablePair.snd D₀ ⋙ (looseArrowIsoCat I).functor)
      (by rw [Functor.assoc, looseArrowIsoCat_functor_comp_tgt,
        LooseArrow.ComposablePair.fst_comp_tgt_eq_snd_comp_src,
        ← looseArrowIsoCat_functor_comp_src, Functor.assoc])
  inverse :=
    letI := PseudoDoubleCategory.ofInternal I
    { obj X := ⟨I.src.obj X.fst, I.tgt.obj X.fst, I.tgt.obj X.snd,
        I.looseMk X.fst rfl rfl, I.looseMk X.snd X.eq.symm rfl⟩
      map φ := ⟨I.src.map φ.fst, I.tgt.map φ.fst, I.tgt.map φ.snd,
        I.cellMk φ.fst (by simp) (by simp),
        I.cellMk φ.snd (by rw [φ.eq]; simp) (by simp)⟩
      map_id _ := LooseArrow.ComposablePair.Hom.ext' (by simp) (by simp) (by simp)
        (cell_heq_of_val_eq I (by simp) (by simp) (by simp))
        (cell_heq_of_val_eq I (by simp) (by simp) (by simp))
      map_comp _ _ := LooseArrow.ComposablePair.Hom.ext' (by simp) (by simp) (by simp)
        (cell_heq_of_val_eq I (by simp) (by simp) (by simp))
        (cell_heq_of_val_eq I (by simp) (by simp) (by simp)) }
  unit_eq := by
    let _inst := PseudoDoubleCategory.ofInternal I
    refine Functor.hext (fun X => ?_) fun {X Y} φ => ?_
    · rcases X with ⟨l, m, r, ⟨fm, hm1, hm2⟩, ⟨sn, hn1, hn2⟩⟩
      subst hm1 hm2 hn2
      rfl
    · rcases X with ⟨l, m, r, ⟨fm, hm1, hm2⟩, ⟨sn, hn1, hn2⟩⟩
      rcases Y with ⟨l', m', r', ⟨fm', hm1', hm2'⟩, ⟨sn', hn1', hn2'⟩⟩
      rcases φ with ⟨fl, fm'', fr, ⟨cf, hf1, hf2⟩, ⟨cs, hs1, hs2⟩⟩
      subst hm1 hm2 hn2 hm1' hm2' hn2'
      have hfl : I.src.map cf = fl := by simpa using hf1
      have hfm : I.tgt.map cf = fm'' := by simpa using hf2
      have hfr : I.tgt.map cs = fr := by simpa using hs2
      subst hfl hfm hfr
      -- `simp` cannot apply `cellVal_cellMk`: the endpoint types agree only after unfolding.
      exact heq_of_eq (LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl
        (heq_of_eq (I.cell_ext (cellVal_cellMk ..).symm))
        (heq_of_eq (I.cell_ext (cellVal_cellMk ..).symm)))
  counit_eq := by
    refine Functor.hext (fun _ => rfl) fun X Y φ => ?_
    apply heq_of_eq
    -- As in `unit_eq`, the endpoint types agree only after unfolding, so `simp` cannot close this.
    exact StrictCategoricalPullback.hom_ext (cellVal_cellMk ..) (cellVal_cellMk ..)

@[simp]
theorem composablePairIsoCat_functor_obj
    (X : @LooseArrow.ComposablePair D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct) :
    (composablePairIsoCat I).functor.obj X =
      ⟨I.looseVal (@LooseArrow.ComposablePair.fstLoose D₀ _
          (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X),
        I.looseVal (@LooseArrow.ComposablePair.sndLoose D₀ _
          (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X),
        (I.looseVal_prop _).2.trans (I.looseVal_prop _).1.symm⟩ := by
  rfl

@[simp]
theorem composablePairIsoCat_functor_map_fst
    {X Y : @LooseArrow.ComposablePair D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct}
    (φ : @LooseArrow.ComposablePair.Hom D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y) :
    ((composablePairIsoCat I).functor.map φ).fst =
      I.cellVal (@LooseArrow.ComposablePair.Hom.fstCell D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y φ) :=
  rfl

@[simp]
theorem composablePairIsoCat_functor_map_snd
    {X Y : @LooseArrow.ComposablePair D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct}
    (φ : @LooseArrow.ComposablePair.Hom D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y) :
    ((composablePairIsoCat I).functor.map φ).snd =
      I.cellVal (@LooseArrow.ComposablePair.Hom.sndCell D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct X Y φ) :=
  rfl

@[simp]
theorem composablePairIsoCat_inverse_obj (X : StrictCategoricalPullback I.tgt I.src) :
    (composablePairIsoCat I).inverse.obj X =
      @LooseArrow.ComposablePair.mk D₀ _
        (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
        (I.src.obj X.fst) (I.tgt.obj X.fst) (I.tgt.obj X.snd)
        (I.looseMk X.fst rfl rfl) (I.looseMk X.snd X.eq.symm rfl) := by
  rfl

@[simp]
theorem composablePairIsoCat_inverse_map_left {X Y : StrictCategoricalPullback I.tgt I.src}
    (φ : X ⟶ Y) :
    @LooseArrow.ComposablePair.Hom.left D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((composablePairIsoCat I).inverse.obj X) ((composablePairIsoCat I).inverse.obj Y)
      ((composablePairIsoCat I).inverse.map φ) = I.src.map φ.fst :=
  rfl

@[simp]
theorem composablePairIsoCat_inverse_map_mid {X Y : StrictCategoricalPullback I.tgt I.src}
    (φ : X ⟶ Y) :
    @LooseArrow.ComposablePair.Hom.mid D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((composablePairIsoCat I).inverse.obj X) ((composablePairIsoCat I).inverse.obj Y)
      ((composablePairIsoCat I).inverse.map φ) = I.tgt.map φ.fst :=
  rfl

@[simp]
theorem composablePairIsoCat_inverse_map_right {X Y : StrictCategoricalPullback I.tgt I.src}
    (φ : X ⟶ Y) :
    @LooseArrow.ComposablePair.Hom.right D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((composablePairIsoCat I).inverse.obj X) ((composablePairIsoCat I).inverse.obj Y)
      ((composablePairIsoCat I).inverse.map φ) = I.tgt.map φ.snd :=
  rfl

@[simp]
theorem composablePairIsoCat_inverse_map_fstCell_val {X Y : StrictCategoricalPullback I.tgt I.src}
    (φ : X ⟶ Y) :
    I.cellVal (@LooseArrow.ComposablePair.Hom.fstCell D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((composablePairIsoCat I).inverse.obj X) ((composablePairIsoCat I).inverse.obj Y)
      ((composablePairIsoCat I).inverse.map φ)) = φ.fst := by
  dsimp only [composablePairIsoCat]
  rw [cellVal_cellMk]

@[simp]
theorem composablePairIsoCat_inverse_map_sndCell_val {X Y : StrictCategoricalPullback I.tgt I.src}
    (φ : X ⟶ Y) :
    I.cellVal (@LooseArrow.ComposablePair.Hom.sndCell D₀ _
      (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
      ((composablePairIsoCat I).inverse.obj X) ((composablePairIsoCat I).inverse.obj Y)
      ((composablePairIsoCat I).inverse.map φ)) = φ.snd := by
  dsimp only [composablePairIsoCat]
  rw [cellVal_cellMk]

/-- The forward category isomorphisms preserve loose composition. -/
theorem composablePairIsoCat_functor_comp :
    @Functor.comp _ _ _ _ _ _ (composablePairIsoCat I).functor I.comp =
      @Functor.comp _ _ _ _ _ _
        (@PseudoDoubleCategory.hcompFunctor D₀ _ (PseudoDoubleCategory.ofInternal I))
        (looseArrowIsoCat I).functor :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The inverse category isomorphisms preserve loose composition. -/
theorem comp_comp_looseArrowIsoCat_inverse :
    @Functor.comp _ _ _ _ _ _ I.comp (looseArrowIsoCat I).inverse =
      @Functor.comp _ _ _ _ _ _ (composablePairIsoCat I).inverse
        (@PseudoDoubleCategory.hcompFunctor D₀ _ (PseudoDoubleCategory.ofInternal I)) := by
  apply (looseArrowIsoCat I).comp_functor_injective
  rw [Functor.assoc, (looseArrowIsoCat I).counit_eq, Functor.comp_id,
    Functor.assoc, ← composablePairIsoCat_functor_comp, ← Functor.assoc,
    (composablePairIsoCat I).counit_eq, Functor.id_comp]

/-- The forward isomorphism preserves the leftUnitor coherence component. -/
theorem looseArrowIsoCat_functor_map_leftUnitor (m : D₁) :
    (looseArrowIsoCat I).functor.map
      ((@PseudoDoubleCategory.leftUnitorNatIso D₀ _ (PseudoDoubleCategory.ofInternal I)).hom.app
        ((looseArrowIsoCat I).inverse.obj m)) = I.leftUnitor.hom.app m := by
  rw [looseArrowIsoCat_functor_map, PseudoDoubleCategory.leftUnitorNatIso_hom_app,
    ofInternal_leftUnitor_val]
  exact Category.id_comp (I.leftUnitor.hom.app m)

/-- The forward isomorphism preserves the rightUnitor coherence component. -/
theorem looseArrowIsoCat_functor_map_rightUnitor (m : D₁) :
    (looseArrowIsoCat I).functor.map
      ((@PseudoDoubleCategory.rightUnitorNatIso D₀ _ (PseudoDoubleCategory.ofInternal I)).hom.app
        ((looseArrowIsoCat I).inverse.obj m)) = I.rightUnitor.hom.app m := by
  rw [looseArrowIsoCat_functor_map, PseudoDoubleCategory.rightUnitorNatIso_hom_app,
    ofInternal_rightUnitor_val]
  exact Category.id_comp (I.rightUnitor.hom.app m)

/-- The forward isomorphism preserves the associator coherence component. -/
theorem looseArrowIsoCat_functor_map_associator (X : ComposableTriple I.src I.tgt) :
    (looseArrowIsoCat I).functor.map
      ((@PseudoDoubleCategory.associatorNatIso D₀ _ (PseudoDoubleCategory.ofInternal I)).hom.app
        (@LooseArrow.ComposableTriple.mk D₀ _
          (PseudoDoubleCategory.ofInternal I).toPseudoDoubleCategoryStruct
          (I.src.obj X.fst) (I.tgt.obj X.fst) (I.tgt.obj X.snd) (I.tgt.obj X.thd)
          (I.looseMk X.fst rfl rfl) (I.looseMk X.snd X.eq₁₂.symm rfl)
          (I.looseMk X.thd X.eq₂₃.symm rfl))) =
      I.associator.hom.app X := by
  rw [looseArrowIsoCat_functor_map, PseudoDoubleCategory.associatorNatIso_hom_app,
    ofInternal_associator_val]

end RoundTrip


section ToInternalComparison

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Loose arrows of `ofInternal (toInternal D)` between `a` and `b` are equivalent to loose arrows
of `D` between `a` and `b`. -/
def ofInternalToInternalLooseEquiv (a b : D) :
    (PseudoDoubleCategory.ofInternal (PseudoDoubleCategory.toInternal D)).Loose a b ≃
      Loose a b where
  toFun m := ((PseudoDoubleCategory.toInternal D).looseVal m).loose.cast
    ((PseudoDoubleCategory.toInternal D).looseVal_prop m).1
    ((PseudoDoubleCategory.toInternal D).looseVal_prop m).2
  invFun m := (PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl
  left_inv m := by
    rcases m with ⟨⟨sa, sb, sm⟩, ha, hb⟩
    dsimp at ha hb
    subst ha hb
    rfl
  right_inv _ := rfl

@[simp]
theorem ofInternalToInternalLooseEquiv_apply {a b : D}
    (m : (PseudoDoubleCategory.ofInternal (PseudoDoubleCategory.toInternal D)).Loose a b) :
    ofInternalToInternalLooseEquiv D a b m =
      ((PseudoDoubleCategory.toInternal D).looseVal m).loose.cast
        ((PseudoDoubleCategory.toInternal D).looseVal_prop m).1
        ((PseudoDoubleCategory.toInternal D).looseVal_prop m).2 := by
  unfold ofInternalToInternalLooseEquiv
  rfl

@[simp]
theorem ofInternalToInternalLooseEquiv_symm_apply {a b : D} (m : Loose a b) :
    (ofInternalToInternalLooseEquiv D a b).symm m =
      (PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl := by
  unfold ofInternalToInternalLooseEquiv
  rfl

/-- Package an original cell as a cell between its canonical internal representatives. -/
def toInternalCellMk {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (PseudoDoubleCategoryStruct.ofInternal (PseudoDoubleCategory.toInternal D)).Cell
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g :=
  (PseudoDoubleCategory.toInternal D).cellMk ⟨f, g, α⟩
    ((conj_eqToHom_iff_heq' _ _ _ _).2 HEq.rfl)
    ((conj_eqToHom_iff_heq' _ _ _ _).2 HEq.rfl)

@[simp]
theorem cellVal_toInternalCellMk {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (PseudoDoubleCategory.toInternal D).cellVal (toInternalCellMk D α) = ⟨f, g, α⟩ := by
  unfold toInternalCellMk
  exact (PseudoDoubleCategory.toInternal D).cellVal_cellMk _ _ _

/-- A cell between canonical internal representatives has its specified left frame. -/
@[simp]
theorem toInternal_cellVal_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal (PseudoDoubleCategory.toInternal D)).Cell
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g) :
    ((PseudoDoubleCategory.toInternal D).cellVal α).left = f :=
  eq_of_heq ((conj_eqToHom_iff_heq' _ _ _ _).1
    ((PseudoDoubleCategory.toInternal D).cellVal_prop α).1)

/-- A cell between canonical internal representatives has its specified right frame. -/
@[simp]
theorem toInternal_cellVal_right {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal (PseudoDoubleCategory.toInternal D)).Cell
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g) :
    ((PseudoDoubleCategory.toInternal D).cellVal α).right = g :=
  eq_of_heq ((conj_eqToHom_iff_heq' _ _ _ _).1
    ((PseudoDoubleCategory.toInternal D).cellVal_prop α).2)

/-- Cells of `ofInternal (toInternal D)` between the canonical representatives of `m` and `n`
are equivalent to cells of `D` between `m` and `n`. -/
def ofInternalToInternalCellEquiv {a b c d : D} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    (PseudoDoubleCategory.ofInternal (PseudoDoubleCategory.toInternal D)).Cell
        ((PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
        ((PseudoDoubleCategory.toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g ≃
      Cell m n f g where
  toFun α := ((PseudoDoubleCategory.toInternal D).cellVal α).cell.cast
    (toInternal_cellVal_left D α)
    (toInternal_cellVal_right D α)
  invFun α := toInternalCellMk D α
  left_inv α := by
    have hf := toInternal_cellVal_left D α
    have hg := toInternal_cellVal_right D α
    rcases α with ⟨⟨fl, fr, fc⟩, _, _⟩
    dsimp only at hf hg
    subst hf hg
    apply (PseudoDoubleCategory.toInternal D).cell_ext
    dsimp only
    refine (cellVal_toInternalCellMk D _).trans ?_
    exact LooseArrow.Hom.ext rfl rfl (by simp)
  right_inv α := LooseArrow.cell_cast_eq_of_eq
    (cellVal_toInternalCellMk D α)

@[simp]
theorem ofInternalToInternalCellEquiv_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategory.ofInternal (PseudoDoubleCategory.toInternal D)).Cell
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((PseudoDoubleCategory.toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g) :
    ofInternalToInternalCellEquiv D m n f g α =
      ((PseudoDoubleCategory.toInternal D).cellVal α).cell.cast
        (toInternal_cellVal_left D α)
        (toInternal_cellVal_right D α) := by
  unfold ofInternalToInternalCellEquiv
  rfl

@[simp]
theorem ofInternalToInternalCellEquiv_symm_apply {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (ofInternalToInternalCellEquiv D m n f g).symm α =
      toInternalCellMk D α := by
  unfold ofInternalToInternalCellEquiv
  rfl

end ToInternalComparison

end InternalPseudoDoubleCategory

end TauCeti
