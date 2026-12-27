/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.SharplyLT.FilteredSubset

/-!
# Filtered-subset presentations with two cardinals

A colimit presentation indexed by a partial order can be refined to the presentation indexed by
its `κ₁`-filtered subsets of cardinality `< κ₂`. Unlike the corresponding Mathlib construction,
neither stage presentability nor accessibility of the ambient category is required to form these
colimits: the ambient category need only have `κ₁`-filtered colimits.

The construction is adapted from Joël Riou's
`Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean`, specifically
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.{functor, cocone, isColimit}`, with the
stage-presentability and ambient accessibility hypotheses removed. That the `κ₁`-filtered subsets of
cardinality `< κ₂` are `κ₂`-filtered when `κ₁` is sharply smaller than `κ₂` is Mathlib's
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.isCardinalFiltered_subtype`.
-/

public section

open CategoryTheory Cardinal.SharplyLT

universe w v u

namespace CategoryTheory.Limits.ColimitPresentation

variable {C : Type u} [Category.{v} C] {X : C}
variable {J : Type w} [PartialOrder J] {κ₁ κ₂ : Cardinal.{w}}
variable [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]

variable [HasCardinalFilteredColimits C κ₁] (p : ColimitPresentation J X)

instance (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    HasColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag) := by
  let _ : IsCardinalFiltered A.val κ₁ := A.prop.1
  let _ := HasCardinalFilteredColimits.hasColimitsOfShape C κ₁ A.val
  infer_instance

/-- The colimit of a presentation restricted to a `κ₁`-filtered subset of cardinality `< κ₂`. -/
noncomputable abbrev filteredSubsetColimit
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) : C :=
  Limits.colimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)

/-- The map from a stage of the presentation to the colimit over a subset containing its index. -/
noncomputable abbrev filteredSubsetι (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    (a : J) (ha : a ∈ A.val) : p.diag.obj a ⟶ p.filteredSubsetColimit A :=
  Limits.colimit.ι (A.val.subtypeVal_monotone.functor ⋙ p.diag) ⟨a, ha⟩

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma filteredSubset_w {A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {a b : J} (hab : a ≤ b) (ha : a ∈ A.val) (hb : b ∈ A.val) :
    p.diag.map (homOfLE hab) ≫ p.filteredSubsetι A b hb = p.filteredSubsetι A a ha :=
  let φ : (⟨a, ha⟩ : A.val) ⟶ ⟨b, hb⟩ := homOfLE hab
  Limits.colimit.w (A.val.subtypeVal_monotone.functor ⋙ p.diag) φ

/-- The map between the colimits over two subsets, one contained in the other. -/
noncomputable def filteredSubsetMap
    {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)} (hA : A₁ ≤ A₂) :
    p.filteredSubsetColimit A₁ ⟶ p.filteredSubsetColimit A₂ :=
  -- The inclusion of `A₁` in `A₂`, followed by the restriction of `p.diag` to `A₂`, is the
  -- restriction of `p.diag` to `A₁` by definition.
  let E : A₁.val ⥤ A₂.val := (Subtype.orderEmbedding hA).monotone.functor
  haveI : HasColimit (E ⋙ A₂.val.subtypeVal_monotone.functor ⋙ p.diag) :=
    inferInstanceAs (HasColimit (A₁.val.subtypeVal_monotone.functor ⋙ p.diag))
  Limits.colimit.pre (A₂.val.subtypeVal_monotone.functor ⋙ p.diag) E

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma filteredSubsetι_map {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) (j : J) (hj : j ∈ A₁.val) :
    p.filteredSubsetι A₁ j hj ≫ p.filteredSubsetMap hA = p.filteredSubsetι A₂ j (hA hj) :=
  let E : A₁.val ⥤ A₂.val := (Subtype.orderEmbedding hA).monotone.functor
  haveI : HasColimit (E ⋙ A₂.val.subtypeVal_monotone.functor ⋙ p.diag) :=
    inferInstanceAs (HasColimit (A₁.val.subtypeVal_monotone.functor ⋙ p.diag))
  Limits.colimit.ι_pre (A₂.val.subtypeVal_monotone.functor ⋙ p.diag) E ⟨j, hj⟩

variable {p} in
omit [Fact κ₂.IsRegular] in
@[ext]
lemma filteredSubset_hom_ext {T : C} {A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {φ₁ φ₂ : p.filteredSubsetColimit A ⟶ T}
    (hφ : ∀ (j : J) (hj : j ∈ A.val),
      p.filteredSubsetι A j hj ≫ φ₁ = p.filteredSubsetι A j hj ≫ φ₂) : φ₁ = φ₂ :=
  Limits.colimit.hom_ext fun ⟨j, hj⟩ ↦ hφ j hj

/-- The map from the colimit over a subset to the original colimit. -/
noncomputable def filteredSubsetπ (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    p.filteredSubsetColimit A ⟶ X :=
  Limits.colimit.desc _ (p.cocone.whisker A.val.subtypeVal_monotone.functor)

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma filteredSubsetι_π (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    (a : J) (ha : a ∈ A.val) : p.filteredSubsetι A a ha ≫ p.filteredSubsetπ A = p.ι.app a :=
  Limits.colimit.ι_desc ..

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma filteredSubsetMap_π {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) :
    p.filteredSubsetMap hA ≫ p.filteredSubsetπ A₂ = p.filteredSubsetπ A₁ := by
  ext
  simp

/-- The colimits over the `κ₁`-filtered subsets of cardinality `< κ₂` form a diagram indexed by
these subsets. -/
@[simps]
noncomputable abbrev filteredSubsetFunctor :
    Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) ⥤ C where
  obj A := p.filteredSubsetColimit A
  map f := p.filteredSubsetMap f.le
  map_id _ := by ext; simp
  map_comp f g := by ext; simp

/-- The original colimit is the point of a cocone over the colimits over subsets. -/
@[simps]
noncomputable abbrev filteredSubsetCocone :
    Cocone (p.filteredSubsetFunctor (κ₁ := κ₁) (κ₂ := κ₂)) where
  pt := X
  ι.app A := p.filteredSubsetπ A
  ι.naturality A₁ A₂ f := by simp

namespace isColimitFilteredSubsetCocone

open IsCardinalFilteredAndHasCardinalLT

variable {p} (s : Cocone (p.filteredSubsetFunctor (κ₁ := κ₁) (κ₂ := κ₂)))

/-- The induced map out of the original colimit. -/
private noncomputable abbrev desc : X ⟶ s.pt := p.isColimit.desc
  { pt := s.pt
    ι :=
      { app j := p.filteredSubsetι (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
          s.ι.app (singleton j)
        naturality j j' f := by
          simp only [Functor.const_obj_map]
          rw [← s.w (homOfLE (le_pair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f))),
            ← s.w (homOfLE (le_pair' (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)))]
          simp only [filteredSubsetι_map_assoc]
          rw [← homOfLE_leOfHom f]
          simp } }

@[reassoc]
private lemma fac (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    p.filteredSubsetπ A ≫ desc s = s.ι.app A := by
  apply filteredSubset_hom_ext
  intro j hj
  let φ : singleton (κ₁ := κ₁) (κ₂ := κ₂) j ⟶ A := homOfLE (by
    rw [Subtype.mk_le_mk]
    simpa)
  rw [filteredSubsetι_π_assoc, p.isColimit.fac]
  simp only [← s.w φ, filteredSubsetι_map_assoc]

end isColimitFilteredSubsetCocone

open isColimitFilteredSubsetCocone IsCardinalFilteredAndHasCardinalLT in
/-- The original object is the colimit of the colimits over the `κ₁`-filtered subsets of
cardinality `< κ₂`. -/
noncomputable def isColimitFilteredSubsetCocone :
    IsColimit (p.filteredSubsetCocone (κ₁ := κ₁) (κ₂ := κ₂)) where
  desc s := desc s
  fac s A := fac s A
  uniq s m hm := p.isColimit.hom_ext (fun j ↦ by
    rw [p.isColimit.fac]
    simpa only [filteredSubsetCocone_ι_app, filteredSubsetι_π_assoc] using congrArg
      (fun q ↦ p.filteredSubsetι (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫ q)
      (hm (singleton j)))

/-- In a locally small category, the colimit over a `κ₁`-filtered subset `A` of cardinality `< κ₂`
is `κ₂`-presentable when the stages of the presentation with index in `A` are. -/
lemma isCardinalPresentable_filteredSubsetColimit [LocallySmall.{w} C]
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    [∀ a : A.val, IsCardinalPresentable (p.diag.obj a.val) κ₂] :
    IsCardinalPresentable (p.filteredSubsetColimit A) κ₂ := by
  let _ (a : A.val) : IsCardinalPresentable
      ((A.val.subtypeVal_monotone.functor ⋙ p.diag).obj a) κ₂ :=
    inferInstanceAs (IsCardinalPresentable (p.diag.obj a.val) κ₂)
  exact isCardinalPresentable_of_isColimit _ (Limits.colimit.isColimit _) κ₂
    ((hasCardinalLT_arrow_iff_of_isThin A.val κ₂ (Fact.out : κ₂.IsRegular).aleph0_le).2
      A.prop.2)

end CategoryTheory.Limits.ColimitPresentation
