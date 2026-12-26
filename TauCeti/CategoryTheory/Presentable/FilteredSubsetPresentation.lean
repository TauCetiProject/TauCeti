/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.FilteredClosure

/-!
# Filtered-subset presentations with two cardinals

A colimit presentation indexed by a `κ₂`-filtered poset can be refined to the presentation
indexed by its `κ₁`-filtered subsets of cardinality `< κ₂`. Unlike the corresponding Mathlib
construction, stage presentability is not required to form these colimits: local `κ₂`-accessibility
is enough. A further cofinal refinement consists of subsets closed under a chosen endomap.
This separates the two cardinals in Simpson's Lemma 9.9.1.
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
lemma w {A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {a b : J} (hab : a ≤ b) (ha : a ∈ A.val) (hb : b ∈ A.val) :
    p.diag.map (homOfLE hab) ≫ ι p A b hb = ι p A a ha := by
  let φ : (⟨a, ha⟩ : A.val) ⟶ ⟨b, hb⟩ := homOfLE hab
  exact _root_.CategoryTheory.Limits.colimit.w
    (A.val.subtypeVal_monotone.functor ⋙ p.diag) φ

/-- Functoriality of restricted colimits under inclusion of subsets. -/
@[expose]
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
lemma hom_ext {T : C} {A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    {φ₁ φ₂ : colimit p A ⟶ T}
    (hφ : ∀ (j : J) (hj : j ∈ A.val), ι p A j hj ≫ φ₁ = ι p A j hj ≫ φ₂) : φ₁ = φ₂ := by
  apply _root_.CategoryTheory.Limits.colimit.hom_ext
  rintro ⟨j, hj⟩
  exact hφ j hj

/-- The map from a restricted colimit to the original colimit. -/
@[expose]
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
  apply hom_ext
  intro j hj
  rw [← Category.assoc, ι_map, ι_π, ι_π]

/-- The restricted colimits form a diagram over bounded filtered subsets. -/
@[simps]
noncomputable abbrev functor :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) ⥤ C where
  obj A := colimit p A
  map f := map p f.le
  map_id _ := by apply hom_ext; intro j hj; simp
  map_comp f g := by apply hom_ext; intro j hj; simp

/-- The original colimit is a cocone over restricted colimits. -/
noncomputable abbrev cocone : Cocone (functor (κ₁ := κ₁) (κ₂ := κ₂) p) where
  pt := X
  ι.app j := π p j
  ι.naturality A₁ A₂ f := by
    change map p f.le ≫ π p A₂ = π p A₁ ≫ 𝟙 X
    rw [Category.comp_id]
    exact map_π p f.le

/-- The singleton bounded filtered subset. -/
abbrev boundedSingleton (j : J) :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j}, by
    let : OrderTop ({j} : Set J) := { top := ⟨j, by simp⟩, le_top := by simp }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

/-- A bounded filtered pair indexed by an inequality. -/
abbrev boundedPair {j j' : J} (h : j ≤ j') :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j, j'}, by
    let : OrderTop ({j, j'} : Set J) := { top := ⟨j', by simp⟩, le_top := by aesop }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (Fact.out : κ₂.IsRegular).aleph0_le⟩

lemma le_boundedPair {j j' : J} (h : j ≤ j') :
    boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j ≤ boundedPair (κ₁ := κ₁) (κ₂ := κ₂) h := by
  simp

lemma le_boundedPair' {j j' : J} (h : j ≤ j') :
    boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j' ≤ boundedPair (κ₁ := κ₁) (κ₂ := κ₂) h := by
  simp

namespace isColimit

variable {p} (s : Cocone (functor (κ₁ := κ₁) (κ₂ := κ₂) p))

/-- The induced map out of the original colimit. -/
noncomputable abbrev desc : X ⟶ s.pt := p.isColimit.desc
  { pt := s.pt
    ι :=
      { app j := ι p (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
          s.ι.app (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j)
        naturality j j' f := by
          simp only [Functor.const_obj_map]
          rw [← s.w (homOfLE (le_boundedPair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f))),
            ← s.w (homOfLE (le_boundedPair' (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)))]
          simp only [← Category.assoc, ι_map]
          rw [show f = homOfLE (leOfHom f) from rfl]
          simpa using congrArg (fun q ↦ q ≫ s.ι.app
            (boundedPair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f)))
            (w p (A := boundedPair (κ₁ := κ₁) (κ₂ := κ₂) (leOfHom f))
              (leOfHom f) (by simp) (by simp)) } }

@[reassoc (attr := simp)]
lemma fac (j : J) : p.ι.app j ≫ desc s =
    ι p (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫
      s.ι.app (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j) :=
  p.isColimit.fac _ j

@[reassoc]
lemma fac' (A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    π p A ≫ desc s = s.ι.app A := by
  apply hom_ext
  intro j hj
  let φ : boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j ⟶ A := homOfLE (by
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
      (fun q ↦ ι p (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j) j (by simp) ≫ q)
      (hm (boundedSingleton (κ₁ := κ₁) (κ₂ := κ₂) j)))

/-- A bounded filtered subset of `J` closed under a chosen map `t`. -/
structure ClosedSubset (t : J → J) (A : Set J) : Prop where
  /-- The subset is `κ₁`-filtered. -/
  filtered : IsCardinalFiltered A κ₁
  /-- The subset has cardinality less than `κ₂`. -/
  small : HasCardinalLT A κ₂
  /-- The subset is closed under `t`. -/
  closed : ∀ x ∈ A, t x ∈ A

/-- Forget closure of a bounded filtered subset. -/
abbrev toBounded (t : J → J) (A : Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) :
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨A.val, A.prop.filtered, A.prop.small⟩

/-- The inclusion of closed subsets into all bounded filtered subsets. -/
abbrev inclusion (t : J → J) : Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t) ⥤
    Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) where
  obj := toBounded (κ₁ := κ₁) (κ₂ := κ₂) t
  map f := f

/-- Closed bounded filtered subsets form a `κ₂`-filtered poset. -/
lemma isCardinalFiltered_closedSubset (h : SharplyLT κ₁ κ₂)
    [IsCardinalFiltered J κ₂] (t : J → J) :
    IsCardinalFiltered (Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) κ₂ := by
  refine isCardinalFiltered_preorder _ _ (fun K f hK ↦ ?_)
  rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
  obtain ⟨B, hB, hB₁, hB₂, hB₃⟩ := h.exists_closed_filtered_subset t (⋃ k : K, (f k).val)
    (hasCardinalLT_iUnion _ hK (fun k ↦ (f k).prop.small))
  exact ⟨⟨B, hB₁, hB₂, hB₃⟩, fun k ↦ (Set.subset_iUnion _ k).trans hB⟩

/-- The inclusion of closed bounded filtered subsets is final. -/
lemma inclusion_final (h : SharplyLT κ₁ κ₂)
    [IsCardinalFiltered J κ₂] (t : J → J) : (inclusion (κ₁ := κ₁) (κ₂ := κ₂) t).Final := by
  let _ : IsCardinalFiltered (Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) κ₂ :=
    isCardinalFiltered_closedSubset h t
  let _ : IsFiltered (Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) :=
    isFiltered_of_isCardinalFiltered _ κ₂
  rw [Functor.final_iff_of_isFiltered]
  constructor
  · intro A
    obtain ⟨B, hB, hB₁, hB₂, hB₃⟩ := h.exists_closed_filtered_subset t A.val A.prop.2
    exact ⟨⟨B, hB₁, hB₂, hB₃⟩, ⟨homOfLE hB⟩⟩
  · intro A B f g
    exact ⟨B, 𝟙 B, Subsingleton.elim _ _⟩

/-- The colimit presentation indexed by closed bounded filtered subsets. -/
noncomputable abbrev closedPresentation (h : SharplyLT κ₁ κ₂)
    [IsCardinalFiltered J κ₂] (t : J → J) :
    ColimitPresentation (Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) X where
  diag := inclusion (κ₁ := κ₁) (κ₂ := κ₂) t ⋙ functor p
  ι := Functor.whiskerLeft (inclusion (κ₁ := κ₁) (κ₂ := κ₂) t) (cocone p).ι
  isColimit := by
    let _ : (inclusion (κ₁ := κ₁) (κ₂ := κ₂) t).Final := inclusion_final h t
    exact (Functor.Final.isColimitWhiskerEquiv
      (inclusion (κ₁ := κ₁) (κ₂ := κ₂) t) _).symm (isColimit p)

/-- Stages of the closed-subset presentation are `κ₂`-presentable when the original stages are. -/
lemma isCardinalPresentable_closedPresentation (h : SharplyLT κ₁ κ₂) [LocallySmall.{w} C]
    [IsCardinalFiltered J κ₂] (t : J → J) [∀ j, IsCardinalPresentable (p.diag.obj j) κ₂]
    (A : Subtype (ClosedSubset (κ₁ := κ₁) (κ₂ := κ₂) t)) :
    IsCardinalPresentable ((closedPresentation (κ₁ := κ₁) (κ₂ := κ₂) p h t).diag.obj A) κ₂ := by
  let _ (a : ((inclusion (κ₁ := κ₁) (κ₂ := κ₂) t).obj A).val) :
    IsCardinalPresentable
      ((((inclusion (κ₁ := κ₁) (κ₂ := κ₂) t).obj A).val.subtypeVal_monotone.functor ⋙
        p.diag).obj a) κ₂ :=
    inferInstanceAs (IsCardinalPresentable (p.diag.obj a.val) κ₂)
  exact isCardinalPresentable_of_isColimit _
    (_root_.CategoryTheory.Limits.colimit.isColimit _) κ₂
    ((hasCardinalLT_arrow_iff_of_isThin A.val κ₂ (Fact.out : κ₂.IsRegular).aleph0_le).2
      A.prop.small)

end CategoryTheory.Limits.FilteredSubsetPresentation
