/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.Presentable.Type
public import TauCeti.CategoryTheory.Limits.Pi

/-!
# Accessible products of categories

Universe-polymorphic componentwise colimits and presentability in products of categories.
The indexed results are also specialized to binary products, using `ULiftHom` to avoid imposing
common object or morphism universes on the two factors.
-/

public section

namespace CategoryTheory

open Limits Opposite

universe w v u t j j'

namespace Pi

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type j} [Category.{j'} J] {F : J ⥤ ∀ i, C i}

/-- Assemble componentwise cocones into a cocone in a product category, with the family index and
diagram shape in independent universes. -/
@[expose] def coconeOfComponents (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).ι.naturality f }

@[simp] lemma coconeOfComponents_pt (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (i : I) :
    (coconeOfComponents c).pt i = (c i).pt := rfl

@[simp] lemma coconeOfComponents_ι_app (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coconeOfComponents c).ι.app j i = (c i).ι.app j := rfl

/-- Colimits in product categories may be computed componentwise, generalized to independent
family-index and diagram-shape universes. -/
theorem hasColimitOfHasColimitCompEval [∀ i, HasColimit (F ⋙ Pi.eval C i)] : HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfComponents fun _ => colimit.cocone _
      -- The component at `i` of the assembled cocone is by definition the chosen cocone at `i`.
      isColimit := (coconeOfComponents _).isColimitOfPiEval fun _ => colimit.isColimit _ }

/-- The product of componentwise object properties, represented by their product of
representatives. -/
@[expose] def generator {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (Q : ∀ i, ObjectProperty (C i)) : ObjectProperty (∀ i, C i) :=
  ObjectProperty.ofObj (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val)

/-- Elimination and introduction for membership in a product generator. -/
lemma mem_generator_iff {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {Q : ∀ i, ObjectProperty (C i)} (X : ∀ i, C i) : generator Q X ↔
      ∃ (x : ∀ i, Subtype (Q i)), (fun i => (x i).val) = X :=
  ObjectProperty.ofObj_iff (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val) X

instance smallGenerator {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (Q : ∀ i, ObjectProperty (C i)) [Small.{w} I]
    [∀ i, ObjectProperty.Small.{w} (Q i)] : ObjectProperty.Small.{w} (generator Q) := by
  dsimp [generator]
  infer_instance

/-- A product of categories indexed by `Bool` identifies with the binary product of its two
factors. The forward and inverse functors evaluate and assemble the two components. -/
@[expose] def boolEquivalence (C : Bool → Type u) [∀ b, Category.{v} (C b)] :
    (∀ b, C b) ≌ C false × C true where
  functor := Functor.prod' (Pi.eval C false) (Pi.eval C true)
  inverse := Functor.pi' (fun b => Bool.rec (Prod.fst _ _) (Prod.snd _ _) b)
  unitIso := NatIso.pi' (fun b => Bool.rec (Iso.refl _) (Iso.refl _) b)
  counitIso := Iso.refl _

@[simp] lemma boolEquivalence_functor_obj (C : Bool → Type u) [∀ b, Category.{v} (C b)]
    (X : ∀ b, C b) : (boolEquivalence C).functor.obj X = (X false, X true) := rfl

@[simp] lemma boolEquivalence_inverse_obj (C : Bool → Type u) [∀ b, Category.{v} (C b)]
    (X : C false × C true) (b : Bool) :
    (boolEquivalence C).inverse.obj X b = Bool.rec X.1 X.2 b := by
  cases b <;> rfl

end Pi

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- A family in a product of fewer than `κ` categories is `κ`-presentable if all of its components
are `κ`-presentable. -/
theorem isCardinalPresentable_pi_of_forall {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    (X : ∀ i, C i)
    (hX : ∀ i, IsCardinalPresentable (X i) κ) : IsCardinalPresentable X κ := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  have hci (i) := isColimitOfPreserves (Pi.eval C i) hc
  constructor
  · intro g
    have hfactor (i : I) : ∃ (j : J) (f : X i ⟶ (F ⋙ Pi.eval C i).obj j),
        f ≫ ((Pi.eval C i).mapCocone c).ι.app j = g i := by
      have := hX i
      exact IsCardinalPresentable.exists_hom_of_isColimit κ (hci i) (g i)
    choose j f hf using hfactor
    let k := IsCardinalFiltered.max j hI
    refine ⟨k, fun i => f i ≫ F.map (IsCardinalFiltered.toMax j hI i) i, ?_⟩
    ext i
    simp only [Pi.comp_apply]
    dsimp only [k]
    rw [Category.assoc]
    have hc' : F.map (IsCardinalFiltered.toMax j hI i) i ≫
        c.ι.app (IsCardinalFiltered.max j hI) i = c.ι.app (j i) i := by
      simpa only [Pi.comp_apply] using congr($(c.w (IsCardinalFiltered.toMax j hI i)) i)
    rw [hc']
    exact hf i
  · intro j f₁ f₂ h
    have heq (i : I) : ∃ (k : J) (a : j ⟶ k),
        f₁ i ≫ (F ⋙ Pi.eval C i).map a = f₂ i ≫ (F ⋙ Pi.eval C i).map a := by
      have := hX i
      exact IsCardinalPresentable.exists_eq_of_isColimit' κ (hci i) (f₁ i) (f₂ i)
        congr($(h) i)
    choose k a hk using heq
    obtain ⟨l, b, d, hb⟩ := IsCardinalFiltered.wideSpan a hI
    refine ⟨l, d, ?_⟩
    ext i
    have hk' := congrArg (fun q => q ≫ F.map (b i) i) (hk i)
    simpa only [← hb i, Functor.map_comp, Functor.comp_map, Pi.eval_map,
      Category.assoc, Pi.comp_apply] using hk'

/-- Products of componentwise filtered generators are filtered generators on a product of fewer
than `κ` categories. Smallness of the resulting generator additionally
requires a small index and small component generators. -/
theorem isCardinalFilteredGenerator_piGenerator {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    {Q : ∀ i, ObjectProperty (C i)}
    (hQ : ∀ i, (Q i).IsCardinalFilteredGenerator κ) :
    (Pi.generator Q).IsCardinalFilteredGenerator κ := by
  refine .mk' (fun X hX => ?_) (fun X => ?_)
  · obtain ⟨x, rfl⟩ := (Pi.mem_generator_iff X).mp hX
    exact isCardinalPresentable_pi_of_forall hI _ (fun i =>
      (hQ i).le_isCardinalPresentable _ (x i).property)
  · have h (i) := (hQ i).exists_colimitsOfShape (X i)
    choose J _ hJ ps using h
    let p (i) := (ps i).some
    have : ∀ i, IsFiltered (J i) := fun i => isFiltered_of_isCardinalFiltered (J i) κ
    let q (i) := (p i).reindex (Pi.eval J i)
    have : Small.{w} I := hI.small
    have : Small.{w} (∀ i, J i) := inferInstance
    have : LocallySmall.{w} (∀ i, J i) :=
      ⟨fun A B => small_Pi (fun i => A i ⟶ B i)⟩
    refine ⟨∀ i, J i, inferInstance, essentiallySmall_of_small_of_locallySmall _,
      inferInstance, ⟨{
        diag := Functor.pi (fun i => (p i).diag)
        ι := (Pi.coconeOfComponents (F := Functor.pi (fun i => (p i).diag))
          (fun i => (q i).cocone)).ι
        isColimit := (Pi.coconeOfComponents (F := Functor.pi (fun i => (p i).diag))
          (fun i => (q i).cocone)).isColimitOfPiEval (fun i => (q i).isColimit)
        prop_diag_obj := fun j => (Pi.mem_generator_iff _).mpr
          ⟨fun i => ⟨(p i).diag.obj (j i), (p i).prop_diag_obj (j i)⟩, rfl⟩ }⟩⟩

/-- Componentwise presentable objects form a filtered generator in a small product of
accessible categories. -/
theorem isCardinalFilteredGenerator_isCardinalPresentable_pi {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] :
    (show ObjectProperty (∀ i, C i) from
      fun X => ∀ i, IsCardinalPresentable (X i) κ).IsCardinalFilteredGenerator κ := by
  choose Q _ hQ using fun i => HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  refine (isCardinalFilteredGenerator_piGenerator hI hQ).of_le_isoClosure
    (fun X hX => ?_) (fun X hX => ?_)
  · apply ObjectProperty.le_isoClosure
    obtain ⟨x, rfl⟩ := (Pi.mem_generator_iff X).mp hX
    exact fun i => (hQ i).le_isCardinalPresentable _ (x i).property
  · exact isCardinalPresentable_pi_of_forall hI X hX

/-- A family in a small product of accessible categories is presentable exactly when every
component is presentable. -/
theorem isCardinalPresentable_pi_iff {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] (X : ∀ i, C i) :
    IsCardinalPresentable X κ ↔ ∀ i, IsCardinalPresentable (X i) κ := by
  let P : ObjectProperty (∀ i, C i) := fun X => ∀ i, IsCardinalPresentable (X i) κ
  have hP : P.IsCardinalFilteredGenerator κ :=
    isCardinalFilteredGenerator_isCardinalPresentable_pi hI
  constructor
  · intro hX
    have hX' : isCardinalPresentable (∀ i, C i) κ X := hX
    rw [hP.isPresentable_eq_retractClosure] at hX'
    obtain ⟨Y, hY, ⟨r⟩⟩ := hX'
    exact fun i => (isCardinalPresentable (C i) κ).prop_of_retract
      (r.map (Pi.eval C i)) (hY i)
  · exact isCardinalPresentable_pi_of_forall hI X

/-- A fewer-than-`κ` product of `κ`-accessible categories is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_pi {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] :
    IsCardinalAccessibleCategory (∀ i, C i) κ := by
  choose Q _ hQ using fun i => HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  have : Small.{w} I := hI.small
  have : LocallySmall.{w} (∀ i, C i) := ⟨fun X Y => small_Pi (fun i => X i ⟶ Y i)⟩
  have : HasCardinalFilteredColimits (∀ i, C i) κ := {
    hasColimitsOfShape' := by
      intro J _ _
      have : ∀ i, HasColimitsOfShape J (C i) := fun i =>
        HasCardinalFilteredColimits.hasColimitsOfShape (C i) κ J
      exact ⟨fun F => Pi.hasColimitOfHasColimitCompEval⟩ }
  exact { exists_generator :=
    ⟨Pi.generator Q, inferInstance, isCardinalFilteredGenerator_piGenerator hI hQ⟩ }

namespace Pi

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Evaluation on a small product preserves presentable objects. -/
lemma eval_preservesCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hI : HasCardinalLT I κ) [∀ i, IsCardinalAccessibleCategory (C i) κ] (i : I) :
    (Pi.eval C i).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := (isCardinalPresentable_pi_iff hI X).1 hX i

end Pi

universe v₁ v₂ v₃ u₁ u₂ u₃

section BinaryProducts

attribute [local instance] uliftCategory

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- The categories `C` and `D`, lifted to common universes, as a family indexed by `Bool`. -/
private abbrev LiftedPair (b : Bool) : Type (max u₁ u₂) :=
  Bool.rec (ULiftHom.{v₂} (ULift.{u₂} C)) (ULiftHom.{v₁} (ULift.{u₁} D)) b

private instance categoryLiftedPair (b : Bool) : Category.{max v₁ v₂} (LiftedPair C D b) :=
  Bool.rec inferInstance inferInstance b

/-- The product of two categories is the product of the family `LiftedPair C D`. -/
private def prodEquivalenceLiftedPair : C × D ≌ ∀ b, LiftedPair C D b :=
  ((ULiftHomULiftCategory.equiv C).prod (ULiftHomULiftCategory.equiv D)).trans
    (Pi.boolEquivalence (LiftedPair C D)).symm

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory D κ]

private instance isCardinalAccessibleCategory_liftedPair (b : Bool) :
    IsCardinalAccessibleCategory (LiftedPair C D b) κ :=
  Bool.rec ((ULiftHomULiftCategory.equiv C).isCardinalAccessibleCategory κ)
    ((ULiftHomULiftCategory.equiv D).isCardinalAccessibleCategory κ) b

omit [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory D κ] in
private lemma hasCardinalLT_bool : HasCardinalLT Bool κ :=
  hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)

/-- A binary product of `κ`-accessible categories is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_prod : IsCardinalAccessibleCategory (C × D) κ :=
  have := isCardinalAccessibleCategory_pi (C := LiftedPair C D) (hasCardinalLT_bool κ)
  (prodEquivalenceLiftedPair C D).symm.isCardinalAccessibleCategory κ

variable {C D} in
/-- An object of a product of two `κ`-accessible categories is `κ`-presentable exactly when both of
its components are. -/
theorem isCardinalPresentable_prod_iff (X : C × D) :
    IsCardinalPresentable X κ ↔
      IsCardinalPresentable X.1 κ ∧ IsCardinalPresentable X.2 κ := by
  rw [← isCardinalPresentable_iff_of_isEquivalence X κ (prodEquivalenceLiftedPair C D).functor,
    isCardinalPresentable_pi_iff (hasCardinalLT_bool κ), Bool.forall_bool,
    ← isCardinalPresentable_iff_of_isEquivalence X.1 κ (ULiftHomULiftCategory.equiv C).functor,
    ← isCardinalPresentable_iff_of_isEquivalence X.2 κ (ULiftHomULiftCategory.equiv D).functor]
  -- The components of the lifted object are by definition the lifts of `X.1` and `X.2`.
  exact Iff.rfl

end BinaryProducts

/-- Colimits in a binary product of categories may be computed componentwise. -/
theorem hasColimit_prod {A : Type u₂} {C : Type u₃}
    [Category.{v₂} A] [Category.{v₃} C]
    {J : Type j} [Category.{j'} J] (D : J ⥤ A × C)
    [HasColimit (D ⋙ Prod.fst A C)] [HasColimit (D ⋙ Prod.snd A C)] : HasColimit D := by
  let c : Cocone D :=
    { pt := (colimit (D ⋙ Prod.fst A C), colimit (D ⋙ Prod.snd A C))
      ι :=
        { app := fun j => Prod.mkHom (colimit.ι (D ⋙ Prod.fst A C) j)
            (colimit.ι (D ⋙ Prod.snd A C) j)
          naturality := fun _ _ f => Prod.hom_ext
            ((colimit.cocone (D ⋙ Prod.fst A C)).ι.naturality f)
            ((colimit.cocone (D ⋙ Prod.snd A C)).ι.naturality f) } }
  -- Both projections of `c` are by definition the chosen colimit cocones.
  exact HasColimit.mk ⟨c, c.isColimitOfProd (colimit.isColimit (D ⋙ Prod.fst A C))
    (colimit.isColimit (D ⋙ Prod.snd A C))⟩

/-- A binary product of categories with colimits of shape `J` has such colimits. -/
instance hasColimitsOfShape_prod {A : Type u₂} {C : Type u₃}
    [Category.{v₂} A] [Category.{v₃} C]
    (J : Type j) [Category.{j'} J] [HasColimitsOfShape J A] [HasColimitsOfShape J C] :
    HasColimitsOfShape J (A × C) := ⟨fun D => hasColimit_prod D⟩

namespace Functor

/-- A functor into a binary product preserves colimits of a given shape when both components
do. -/
lemma preservesColimitsOfShape_prod'
    {K : Type u₁} {A : Type u₂} {C : Type u₃}
    [Category.{v₁} K] [Category.{v₂} A] [Category.{v₃} C]
    (F : K ⥤ A) (G : K ⥤ C) (J : Type j) [Category.{j'} J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod' G) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  exact ⟨((F.prod' G).mapCocone c).isColimitOfProd (isColimitOfPreserves F hc)
    (isColimitOfPreserves G hc)⟩

/-- A functor into a binary product is `κ`-accessible when both components are. -/
lemma isCardinalAccessible_prod'
    {K : Type u₁} {A : Type u₂} {C : Type u₃}
    [Category.{v₁} K] [Category.{v₂} A] [Category.{v₃} C]
    (F : K ⥤ A) (G : K ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (F.prod' G).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact preservesColimitsOfShape_prod' F G J

/-- A product of `κ`-accessible functors is `κ`-accessible. -/
lemma isCardinalAccessible_pi {I : Type t} {C : I → Type u₁} {D : I → Type u₂}
    [∀ i, Category.{v₁} (C i)] [∀ i, Category.{v₂} (D i)]
    (F : ∀ i, C i ⥤ D i) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (F i).IsCardinalAccessible κ] :
    (Functor.pi F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ⟨fun {G} => ⟨fun {c} hc => ?_⟩⟩⟩
  have (i : I) := Functor.preservesColimitsOfShape_of_isCardinalAccessible (F i) κ J
  exact ⟨((Functor.pi F).mapCocone c).isColimitOfPiEval fun i =>
    isColimitOfPreserves (F i) (isColimitOfPreserves (Pi.eval C i) hc)⟩

/-- A functor into a product category preserves colimits of a given shape when every component
does. -/
lemma preservesColimitsOfShape_pi' {I : Type t} {C : I → Type u₂}
    [∀ i, Category.{v₂} (C i)] {A : Type u₁} [Category.{v₁} A] (F : ∀ i, A ⥤ C i)
    (J : Type j) [Category.{j'} J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi' F) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  exact ⟨((Functor.pi' F).mapCocone c).isColimitOfPiEval fun i => isColimitOfPreserves (F i) hc⟩

/-- A functor into a product category is `κ`-accessible when all its components are. -/
lemma isCardinalAccessible_pi' {I : Type t} {C : I → Type u₂}
    [∀ i, Category.{v₂} (C i)] {A : Type u₁} [Category.{v₁} A]
    (F : ∀ i, A ⥤ C i) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (F i).IsCardinalAccessible κ] :
    (Functor.pi' F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  have (i : I) := (F i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact preservesColimitsOfShape_pi' F J

/-- A functor from a category to a `κ`-small product of `κ`-accessible categories preserves
`κ`-presentable objects when all its components do. -/
lemma preservesCardinalPresentable_pi' {I : Type t} {C : I → Type u₂}
    [∀ i, Category.{v₂} (C i)] {A : Type u₁} [Category.{v₁} A]
    (F : ∀ i, A ⥤ C i) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ]
    [∀ i, (F i).PreservesCardinalPresentable κ] :
    (Functor.pi' F).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply (isCardinalPresentable_pi_iff hI _).2
    intro i
    exact Functor.le_inverseImage_isCardinalPresentable (F i) κ X hX

end Functor

namespace AlephZeroCounterexample

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The filtered diagram of finite-support subfamilies of the constant singleton family. -/
@[expose, implicit_reducible] def finiteSupportDiagram :
    HasCardinalLT.Set ℕ Cardinal.aleph0.{0} ⥤ (ℕ → Type) where
  obj A n := { _x : PUnit.{1} // n ∈ A.val }
  map {A B} f := by
    -- A product morphism is the dependent family of its component morphisms.
    change ∀ n, { _x : PUnit.{1} // n ∈ A.val } ⟶ { _x : PUnit.{1} // n ∈ B.val }
    exact fun n => TypeCat.ofHom (fun x => ⟨x.val, f.le x.property⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma finiteSupportDiagram_obj (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}) (n : ℕ) :
    finiteSupportDiagram.obj A n = { _x : PUnit.{1} // n ∈ A.val } := rfl

lemma finiteSupportDiagram_map {A B : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}}
    (f : A ⟶ B) (n : ℕ) (x : { _x : PUnit.{1} // n ∈ A.val }) :
    finiteSupportDiagram.map f n x = ⟨x.val, f.le x.property⟩ := rfl

/-- The cocone on finite-support subfamilies with point the constant singleton family. -/
@[expose, implicit_reducible] def finiteSupportCocone : Cocone finiteSupportDiagram where
  pt _ := PUnit.{1}
  ι :=
    { app := by
        intro A
        -- Each leg is the family of the unique maps to the singleton type.
        change ∀ n, { _x : PUnit.{1} // n ∈ A.val } ⟶ PUnit.{1}
        exact fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
      naturality := by
        intro A B f
        ext n x
        rfl }

@[simp] lemma finiteSupportCocone_pt (n : ℕ) : finiteSupportCocone.pt n = PUnit := rfl

lemma finiteSupportCocone_ι_app (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0})
    (n : ℕ) (x : { _x : PUnit.{1} // n ∈ A.val }) :
    finiteSupportCocone.ι.app A n x = PUnit.unit := rfl

/-- The finite-support subfamilies have the constant singleton family as their filtered colimit. -/
noncomputable def isColimitFiniteSupportCocone : IsColimit finiteSupportCocone := by
  refine finiteSupportCocone.isColimitOfPiEval fun n => ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun A x y _ => ?_)
  · let A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0} := ⟨{n}, by
      rw [hasCardinalLT_aleph0_iff]
      exact Set.finite_coe_iff.mpr (Set.finite_singleton n)⟩
    exact ⟨A, ⟨PUnit.unit, by simp [A]⟩, by cases x; rfl⟩
  · exact ⟨A, 𝟙 _, by cases x; cases y; rfl⟩

/-- At every finite stage there is a coordinate outside the support. -/
lemma exists_not_mem (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}) :
    ∃ n : ℕ, n ∉ A.val := by
  have hA : A.val.Finite := Set.finite_coe_iff.mp
    ((hasCardinalLT_aleph0_iff A.val).mp A.property)
  exact hA.exists_notMem

/-- The family of singleton types in a countably infinite product of copies of `Type` is not
finitely presentable, although every component is finitely presentable. -/
theorem components_presentable_but_product_not :
    (∀ _ : ℕ, IsCardinalPresentable (PUnit.{1}) Cardinal.aleph0.{0}) ∧
      ¬ IsCardinalPresentable (fun _ : ℕ => PUnit.{1}) Cardinal.aleph0.{0} := by
  constructor
  · intro _n
    rw [Types.isCardinalPresentable_iff]
    exact (hasCardinalLT_aleph0_iff _).mpr inferInstance
  · intro h
    have : IsCardinalPresentable finiteSupportCocone.pt Cardinal.aleph0.{0} := h
    obtain ⟨A, f, _⟩ := IsCardinalPresentable.exists_hom_of_isColimit
      Cardinal.aleph0.{0} isColimitFiniteSupportCocone (𝟙 _)
    obtain ⟨n, hn⟩ := exists_not_mem A
    exact hn (f n PUnit.unit).property

end AlephZeroCounterexample

end CategoryTheory
