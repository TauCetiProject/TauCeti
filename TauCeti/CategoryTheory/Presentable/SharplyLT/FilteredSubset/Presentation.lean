/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.SharplyLT.FilteredSubset.Basic

/-!
# Filtered-subset presentations with two cardinals

A colimit presentation indexed by a partial order can be refined to the presentation indexed by
its `κ₁`-filtered subsets of cardinality `< κ₂`. Unlike the corresponding Mathlib construction,
neither stage presentability nor accessibility of the ambient category is required to form these
colimits: the ambient category need only have `κ₁`-filtered colimits.

The construction is adapted from Joël Riou's
`Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean`, specifically
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.{functor, cocone, isColimit}`, with the
stage-presentability and ambient accessibility hypotheses removed. If the partial order is itself
`κ₁`-filtered and `κ₁` is sharply smaller than `κ₂`, then its `κ₁`-filtered subsets of cardinality
`< κ₂`, ordered by inclusion, form a `κ₂`-filtered partial order: this is Mathlib's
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

omit [Fact κ₂.IsRegular] in
/-- The map induced by the inclusion of a subset in itself is the identity. -/
@[simp]
lemma filteredSubsetMap_id (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    p.filteredSubsetMap (le_refl A) = 𝟙 _ := by
  ext
  simp

omit [Fact κ₂.IsRegular] in
/-- The maps induced by two successive inclusions compose to the map induced by the composite
inclusion. -/
@[reassoc (attr := simp)]
lemma filteredSubsetMap_comp
    {A₁ A₂ A₃ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (h₁₂ : A₁ ≤ A₂) (h₂₃ : A₂ ≤ A₃) :
    p.filteredSubsetMap h₁₂ ≫ p.filteredSubsetMap h₂₃ =
      p.filteredSubsetMap (h₁₂.trans h₂₃) := by
  ext
  simp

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

-- The next two definitions are exposed: the types of the lemmas on maps and on components need the
-- values on objects and the cocone point.
/-- The colimits over the `κ₁`-filtered subsets of cardinality `< κ₂` form a diagram indexed by
these subsets. -/
@[expose, simps]
noncomputable def filteredSubsetFunctor :
    Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) ⥤ C where
  obj A := p.filteredSubsetColimit A
  map f := p.filteredSubsetMap f.le
  map_id A := p.filteredSubsetMap_id A
  map_comp f g := (p.filteredSubsetMap_comp f.le g.le).symm

/-- The original colimit is the point of a cocone over the colimits over subsets. -/
@[expose, simps]
noncomputable def filteredSubsetCocone :
    Cocone (p.filteredSubsetFunctor (κ₁ := κ₁) (κ₂ := κ₂)) where
  pt := X
  ι.app A := p.filteredSubsetπ A
  ι.naturality _ _ f := (p.filteredSubsetMap_π f.le).trans (Category.comp_id _).symm

namespace isColimitFilteredSubsetCocone

open IsCardinalFilteredAndHasCardinalLT

variable {p} (s : Cocone (p.filteredSubsetFunctor (κ₁ := κ₁) (κ₂ := κ₂)))

/-- The component of a cocone, as a map out of the colimit over a subset. -/
private def leg (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    p.filteredSubsetColimit A ⟶ s.pt :=
  s.ι.app A

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
private lemma map_leg {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) : p.filteredSubsetMap hA ≫ leg s A₂ = leg s A₁ :=
  s.w (homOfLE hA)

/-- The induced map out of the original colimit. -/
private noncomputable abbrev desc : X ⟶ s.pt := p.isColimit.desc
  { pt := s.pt
    ι :=
      { app j := p.filteredSubsetι (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
          leg s (singleton j)
        naturality j j' f := by
          rw [← map_leg s (le_pair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)),
            ← map_leg s (le_pair' (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)),
            filteredSubsetι_map_assoc, filteredSubsetι_map_assoc, ← homOfLE_leOfHom f,
            p.filteredSubset_w_assoc (leOfHom f) (by simp)]
          simp } }

@[reassoc (attr := simp)]
private lemma ι_desc (j : J) :
    p.ι.app j ≫ desc s = p.filteredSubsetι (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
      leg s (singleton j) :=
  p.isColimit.fac _ j

private lemma fac (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    p.filteredSubsetπ A ≫ desc s = leg s A := by
  ext j hj
  have h : singleton (κ₁ := κ₁) (κ₂ := κ₂) j ≤ A := by
    rw [Subtype.mk_le_mk]
    simpa
  rw [filteredSubsetι_π_assoc, ι_desc, ← map_leg s h, filteredSubsetι_map_assoc]

private lemma uniq (m : X ⟶ s.pt) (hm : ∀ A, p.filteredSubsetπ A ≫ m = leg s A) :
    m = desc s :=
  p.isColimit.hom_ext fun j ↦ by
    have h : p.ι.app j ≫ m = p.ι.app j ≫ desc s := by
      rw [ι_desc, ← hm, filteredSubsetι_π_assoc]
    exact h

end isColimitFilteredSubsetCocone

open isColimitFilteredSubsetCocone in
/-- The original object is the colimit of the colimits over the `κ₁`-filtered subsets of
cardinality `< κ₂`. -/
noncomputable def isColimitFilteredSubsetCocone :
    IsColimit (p.filteredSubsetCocone (κ₁ := κ₁) (κ₂ := κ₂)) where
  desc s := desc s
  fac s A := fac s A
  uniq s m hm := uniq s m hm

/-- The presentation of the original object as the colimit of the colimits over the `κ₁`-filtered
subsets of cardinality `< κ₂`. -/
@[expose, simps]
noncomputable def filteredSubsetPresentation :
    ColimitPresentation (Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) X where
  diag := p.filteredSubsetFunctor
  ι := p.filteredSubsetCocone.ι
  isColimit := p.isColimitFilteredSubsetCocone

/-- The colimit over a `κ₁`-filtered subset `A` of cardinality `< κ₂` is `κ₂`-presentable when the
stages of the presentation with index in `A` are. -/
lemma isCardinalPresentable_filteredSubsetColimit
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    [∀ a : A.val, IsCardinalPresentable (p.diag.obj a.val) κ₂] :
    IsCardinalPresentable (p.filteredSubsetColimit A) κ₂ := by
  -- `Hom(colimit, -)`, lifted to a universe containing `w`, is a limit of accessible functors.
  let F := A.val.subtypeVal_monotone.functor ⋙ p.diag
  have (a : A.valᵒᵖ) : ((F.op ⋙ uliftCoyoneda.{w}).obj a).IsCardinalAccessible κ₂ :=
    inferInstanceAs ((uliftCoyoneda.{w}.obj (.op (p.diag.obj a.unop.val))).IsCardinalAccessible κ₂)
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{w}]
  exact Functor.isCardinalAccessible_of_isLimit
    (uliftCoyoneda.{w}.mapCone (Limits.colimit.cocone F).op)
    (isLimitOfPreserves _ (Limits.colimit.isColimit F).op) κ₂
    (by simpa using (hasCardinalLT_arrow_iff_of_isThin A.val κ₂
      (Fact.out : κ₂.IsRegular).aleph0_le).2 A.prop.2)

end CategoryTheory.Limits.ColimitPresentation
