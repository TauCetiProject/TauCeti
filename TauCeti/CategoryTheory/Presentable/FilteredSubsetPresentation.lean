/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Basic

/-!
# Filtered-subset presentations with two cardinals

A colimit presentation indexed by a partial order can be refined to the presentation indexed by
its `κ₁`-filtered subsets of cardinality `< κ₂`. Unlike the corresponding Mathlib construction,
neither stage presentability nor accessibility of the ambient category is required to form these
colimits: the ambient category need only have `κ₁`-filtered colimits.

The construction is adapted from Joël Riou's
`Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean`, specifically
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.{functor, cocone, isColimit,
isCardinalFiltered_subtype}`, with the stage-presentability and ambient accessibility
hypotheses removed.
-/

public section

open CategoryTheory Cardinal

universe w v u

namespace CategoryTheory.Limits.FilteredSubsetPresentation

variable {C : Type u} [Category.{v} C] {X : C}
variable {J : Type w} [PartialOrder J] {κ₁ κ₂ : Cardinal.{w}}
variable [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]

variable [HasCardinalFilteredColimits C κ₁] (p : ColimitPresentation J X)

public instance (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    HasColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag) := by
  let _ : IsCardinalFiltered A.val κ₁ := A.prop.1
  let _ := HasCardinalFilteredColimits.hasColimitsOfShape C κ₁ A.val
  infer_instance

/-- The colimit of a presentation restricted to a bounded filtered subset. -/
noncomputable abbrev colimit (p : ColimitPresentation J X)
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) : C :=
  _root_.CategoryTheory.Limits.colimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)

/-- The inclusion of a point in a restricted presentation. -/
noncomputable abbrev ι (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    (a : J) (ha : a ∈ A.val) : p.diag.obj a ⟶ colimit p A :=
  _root_.CategoryTheory.Limits.colimit.ι (A.val.subtypeVal_monotone.functor ⋙ p.diag) ⟨a, ha⟩

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma w {A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {a b : J} (hab : a ≤ b) (ha : a ∈ A.val) (hb : b ∈ A.val) :
    p.diag.map (homOfLE hab) ≫ ι p A b hb = ι p A a ha := by
  let φ : (⟨a, ha⟩ : A.val) ⟶ ⟨b, hb⟩ := homOfLE hab
  exact _root_.CategoryTheory.Limits.colimit.w
    (A.val.subtypeVal_monotone.functor ⋙ p.diag) φ

/-- Functoriality of restricted colimits under inclusion of subsets. -/
noncomputable def map
    {A₁ A₂ : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) : colimit p A₁ ⟶ colimit p A₂ :=
  _root_.CategoryTheory.Limits.colimit.desc (A₁.val.subtypeVal_monotone.functor ⋙ p.diag)
    (Cocone.mk _
    { app j := ι p A₂ j.val (hA j.prop)
      naturality j₁ j₂ f := by simpa using! w p (leOfHom f) (hA j₁.prop) (hA j₂.prop) })

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma ι_map {A₁ A₂ : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) (j : J) (hj : j ∈ A₁.val) :
    ι p A₁ j hj ≫ map p hA = ι p A₂ j (hA hj) :=
  _root_.CategoryTheory.Limits.colimit.ι_desc ..

omit [Fact κ₂.IsRegular] in
@[ext]
lemma hom_ext {T : C} {A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {φ₁ φ₂ : colimit p A ⟶ T}
    (hφ : ∀ (j : J) (hj : j ∈ A.val), ι p A j hj ≫ φ₁ = ι p A j hj ≫ φ₂) : φ₁ = φ₂ := by
  apply _root_.CategoryTheory.Limits.colimit.hom_ext
  rintro ⟨j, hj⟩
  exact hφ j hj

/-- The map from a restricted colimit to the original colimit. -/
noncomputable def π (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    colimit p A ⟶ X :=
  _root_.CategoryTheory.Limits.colimit.desc (A.val.subtypeVal_monotone.functor ⋙ p.diag)
    (Cocone.mk _ { app a := p.ι.app a })

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma ι_π (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    (a : J) (ha : a ∈ A.val) : ι p A a ha ≫ π p A = p.ι.app a :=
  _root_.CategoryTheory.Limits.colimit.ι_desc ..

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma map_π {A₁ A₂ : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) :
    map p hA ≫ π p A₂ = π p A₁ := by
  ext
  simp

/-- The restricted colimits form a diagram over bounded filtered subsets. -/
@[simps]
noncomputable abbrev functor :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) ⥤ C where
  obj A := colimit p A
  map f := map p f.le
  map_id _ := by ext; simp
  map_comp f g := by ext; simp

/-- The original colimit is a cocone over restricted colimits. -/
noncomputable abbrev cocone : Cocone (functor (κ₁ := κ₁) (κ₂ := κ₂) p) where
  pt := X
  ι.app j := π p j
  ι.naturality A₁ A₂ f := by
    simp

/-- The singleton bounded filtered subset. -/
private abbrev singleton (j : J) :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j}, by
    let : OrderTop ({j} : Set J) := { top := ⟨j, by simp⟩, le_top := by simp }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

/-- A bounded filtered pair indexed by an inequality. -/
private abbrev pair {j j' : J} (h : j ≤ j') :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j, j'}, by
    let : OrderTop ({j, j'} : Set J) := { top := ⟨j', by simp⟩, le_top := by aesop }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

private lemma le_pair {j j' : J} (h : j ≤ j') :
    singleton (κ₁ := κ₁) (κ₂ := κ₂) j ≤ pair (κ₁ := κ₁) (κ₂ := κ₂) h := by
  simp

private lemma le_pair' {j j' : J} (h : j ≤ j') :
    singleton (κ₁ := κ₁) (κ₂ := κ₂) j' ≤ pair (κ₁ := κ₁) (κ₂ := κ₂) h := by
  simp

namespace isColimit

variable {p} (s : Cocone (functor (κ₁ := κ₁) (κ₂ := κ₂) p))

/-- The induced map out of the original colimit. -/
private noncomputable abbrev desc : X ⟶ s.pt := p.isColimit.desc
  { pt := s.pt
    ι :=
      { app j := ι p (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
          s.ι.app (singleton (κ₁ := κ₁) (κ₂ := κ₂) j)
        naturality j j' f := by
          simp only [Functor.const_obj_map]
          rw [← s.w (homOfLE (le_pair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f))),
            ← s.w (homOfLE (le_pair' (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)))]
          simp only [← Category.assoc, ι_map]
          rw [← homOfLE_leOfHom f]
          simp } }

@[reassoc (attr := simp)]
private lemma fac (j : J) : p.ι.app j ≫ desc s =
    ι p (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
      s.ι.app (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) :=
  p.isColimit.fac _ j

@[reassoc]
private lemma fac' (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    π p A ≫ desc s = s.ι.app A := by
  apply hom_ext
  intro j hj
  let φ : singleton (κ₁ := κ₁) (κ₂ := κ₂) j ⟶ A := homOfLE (by
    rw [Subtype.mk_le_mk]
    simpa)
  rw [ι_π_assoc, p.isColimit.fac]
  simp only [← s.w φ, ι_map_assoc]

end isColimit

open isColimit in
/-- The original object is the colimit of all restricted colimits. -/
noncomputable def isColimit : IsColimit (cocone (κ₁ := κ₁) (κ₂ := κ₂) p) where
  desc s := desc s
  fac s A := fac' s A
  uniq s m hm := p.isColimit.hom_ext (fun j ↦ by
    rw [p.isColimit.fac]
    simpa only [ι_π_assoc] using congrArg
      (fun q ↦ ι p (singleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫ q)
      (hm (singleton (κ₁ := κ₁) (κ₂ := κ₂) j)))

/-- In a locally small category, the colimit over a `κ₁`-filtered subset of cardinality `< κ₂` is
`κ₂`-presentable when all stages of the presentation are. -/
lemma isCardinalPresentable_colimit [LocallySmall.{w} C]
    [∀ j, IsCardinalPresentable (p.diag.obj j) κ₂]
    (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    IsCardinalPresentable (colimit p A) κ₂ := by
  let _ (a : A.val) : IsCardinalPresentable
      ((A.val.subtypeVal_monotone.functor ⋙ p.diag).obj a) κ₂ :=
    inferInstanceAs (IsCardinalPresentable (p.diag.obj a.val) κ₂)
  exact isCardinalPresentable_of_isColimit _
    (_root_.CategoryTheory.Limits.colimit.isColimit _) κ₂
    ((hasCardinalLT_arrow_iff_of_isThin A.val κ₂ (Fact.out : κ₂.IsRegular).aleph0_le).2
      A.prop.2)

end CategoryTheory.Limits.FilteredSubsetPresentation
