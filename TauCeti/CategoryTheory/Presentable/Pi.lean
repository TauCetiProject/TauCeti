/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.Presentable.Type
public import TauCeti.CategoryTheory.Limits.Pi

/-!
# Accessible products of categories

Let `κ` be a regular cardinal and `I` a set of cardinality less than `κ`. A product `∀ i, C i` of
`κ`-accessible categories indexed by `I` is `κ`-accessible, and a family is `κ`-presentable exactly
when all its components are. The bound on `I` cannot be dropped in the second statement: the
constant family of one-point sets in `ℕ → Type` is not finitely presentable. The results are also
stated for binary products `C × D`, whose two factors may have different object and morphism
universes.

## Main results

* `isCardinalAccessibleCategory_pi`, `isCardinalAccessibleCategory_prod`: products of accessible
  categories are accessible.
* `isCardinalPresentable_pi_iff`, `isCardinalPresentable_prod_iff`: the presentable objects of a
  product. These hold for arbitrary categories.
* `Pi.preservesCardinalPresentable_eval`: evaluation functors preserve presentable objects, for an
  arbitrary index type.
* `Functor.isCardinalAccessible_pi`, `Functor.isCardinalAccessible_pi'`,
  `Functor.preservesCardinalPresentable_pi'`: functors between and into products, with binary
  versions `Functor.isCardinalAccessible_prod`, `Functor.isCardinalAccessible_prod'`,
  `Functor.preservesCardinalPresentable_prod'`.
* `AlephZeroCounterexample.not_isCardinalPresentable_pi_punit`: the bound on the index type is
  needed.

## References

* L. Positselski, *Notes on limits of accessible categories*, arXiv:2310.16773, Proposition 2.1.
-/

public section

namespace CategoryTheory

open Limits Opposite

universe w v u t

namespace ObjectProperty

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The property of families `X : ∀ i, C i` such that `X i` satisfies `Q i` for every `i`. -/
protected def pi (Q : ∀ i, ObjectProperty (C i)) : ObjectProperty (∀ i, C i) :=
  fun X => ∀ i, Q i (X i)

@[simp]
lemma pi_iff (Q : ∀ i, ObjectProperty (C i)) (X : ∀ i, C i) :
    ObjectProperty.pi Q X ↔ ∀ i, Q i (X i) :=
  Iff.rfl

/-- If the index type is small, then a product of small object properties is small. -/
instance small_pi (Q : ∀ i, ObjectProperty (C i)) [Small.{w} I]
    [∀ i, ObjectProperty.Small.{w} (Q i)] :
    ObjectProperty.Small.{w} (ObjectProperty.pi Q) := by
  -- The objects satisfying the property are the values of a family indexed by a small type.
  have h : ObjectProperty.pi Q =
      ObjectProperty.ofObj (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val) := by
    ext X
    rw [ObjectProperty.ofObj_iff, pi_iff]
    exact ⟨fun hX => ⟨fun i => ⟨X i, hX i⟩, rfl⟩, by rintro ⟨x, rfl⟩ i; exact (x i).property⟩
  rw [h]
  infer_instance

end ObjectProperty

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

section Projections

variable (κ) (C : Type*) (D : Type*) [Category* C] [Category* D]

/-- The first projection `C × D ⥤ C` preserves `κ`-presentable objects. -/
instance preservesCardinalPresentable_fst : (Prod.fst C D).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    have : IsCardinalPresentable X κ := hX
    change IsCardinalPresentable X.1 κ
    apply IsCardinalPresentable.mk
    intro J _ _ F c hc
    have := isFiltered_of_isCardinalFiltered J κ
    have := IsFiltered.isConnected J
    -- Pair `F` with the constant diagram at `X.2`, whose colimit is `X.2` as `J` is connected.
    let F' : J ⥤ C × D := F.prod' ((Functor.const J).obj X.2)
    let c' : Cocone F' :=
      { pt := (c.pt, X.2)
        ι := { app := fun j => Prod.mkHom (c.ι.app j) (𝟙 X.2)
               naturality := fun _ _ f => Prod.hom_ext (c.ι.naturality f) (by simp [F']) } }
    have hc' : IsColimit c' := c'.isColimitOfProd hc (isColimitConstCocone J X.2)
    refine ⟨fun g => ?_, fun j f₁ f₂ h => ?_⟩
    · obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc'
        (Prod.mkHom g (𝟙 X.2) : X ⟶ c'.pt)
      exact ⟨j, f.1, congrArg _root_.Prod.fst hf⟩
    · obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc'
        (Prod.mkHom f₁ (𝟙 X.2) : X ⟶ F'.obj j) (Prod.mkHom f₂ (𝟙 X.2)) (Prod.hom_ext h rfl)
      exact ⟨k, a, congrArg _root_.Prod.fst ha⟩

/-- An equivalence of categories preserves `κ`-presentable objects. -/
private lemma preservesCardinalPresentable_of_isEquivalence {C D : Type*} [Category* C]
    [Category* D] (F : C ⥤ D) [F.IsEquivalence] : F.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_iff_of_isEquivalence X κ F).2 hX

/-- The second projection `C × D ⥤ D` preserves `κ`-presentable objects. -/
instance preservesCardinalPresentable_snd : (Prod.snd C D).PreservesCardinalPresentable κ :=
  have := preservesCardinalPresentable_of_isEquivalence κ (Prod.swap C D)
  .of_iso (F := Prod.swap C D ⋙ Prod.fst D C) (NatIso.ofComponents fun _ ↦ Iso.refl _) κ

end Projections

/-- Every evaluation functor `(∀ i, C i) ⥤ C i` preserves `κ`-presentable objects, for an arbitrary
index type. -/
instance Pi.preservesCardinalPresentable_eval (κ : Cardinal.{w}) [Fact κ.IsRegular] {I : Type t}
    {C : I → Type u} [∀ i, Category.{v} (C i)] (i : I) :
    (Pi.eval C i).PreservesCardinalPresentable κ := by
  classical
  -- Splitting off the coordinate `i` reduces the claim to the first projection.
  have := preservesCardinalPresentable_of_isEquivalence κ
    (Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse
  have := preservesCardinalPresentable_of_isEquivalence κ
    (Pi.optionEquivalence fun k ↦ C (Equiv.optionSubtypeNe i k)).functor
  have := preservesCardinalPresentable_of_isEquivalence κ
    (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor
  exact .of_iso (Pi.evalIso i) κ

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

/-- In a product of fewer than `κ` categories, the families whose components belong to given
`κ`-filtered generators form a `κ`-filtered generator. It is small when the given generators are,
see `ObjectProperty.small_pi`. -/
theorem isCardinalFilteredGenerator_pi {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    {Q : ∀ i, ObjectProperty (C i)}
    (hQ : ∀ i, (Q i).IsCardinalFilteredGenerator κ) :
    (ObjectProperty.pi Q).IsCardinalFilteredGenerator κ := by
  refine .mk' (fun X hX => ?_) (fun X => ?_)
  · exact isCardinalPresentable_pi_of_forall hI _ fun i =>
      (hQ i).le_isCardinalPresentable _ (hX i)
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
        prop_diag_obj := fun j i => (p i).prop_diag_obj (j i) }⟩⟩

/-- A family in a product of fewer than `κ` categories is `κ`-presentable exactly when every
component is `κ`-presentable. -/
theorem isCardinalPresentable_pi_iff {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ) (X : ∀ i, C i) :
    IsCardinalPresentable X κ ↔ ∀ i, IsCardinalPresentable (X i) κ :=
  ⟨fun hX i => (Pi.eval C i).le_inverseImage_isCardinalPresentable κ X hX,
    isCardinalPresentable_pi_of_forall hI X⟩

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
      exact ⟨fun F => Pi.hasColimit_of_forall_hasColimit_comp_eval⟩ }
  exact { exists_generator :=
    ⟨ObjectProperty.pi Q, inferInstance, isCardinalFilteredGenerator_pi hI hQ⟩ }

universe v₁ v₂ v₃ u₁ u₂ u₃

section BinaryProducts

attribute [local instance] uliftCategory

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- The categories `C` and `D`, lifted to common universes, as a family indexed by `Bool`. -/
private abbrev LiftedPair (b : Bool) : Type (max u₁ u₂) :=
  Bool.rec (ULiftHom.{v₂} (ULift.{u₂} C)) (ULiftHom.{v₁} (ULift.{u₁} D)) b

private instance categoryLiftedPair (b : Bool) : Category.{max v₁ v₂} (LiftedPair C D b) :=
  Bool.rec inferInstance inferInstance b

/-- A product of categories indexed by `Bool` is the binary product of its two factors. -/
private def boolEquivalence (C : Bool → Type u) [∀ b, Category.{v} (C b)] :
    (∀ b, C b) ≌ C false × C true where
  functor := Functor.prod' (Pi.eval C false) (Pi.eval C true)
  inverse := Functor.pi' (fun b => Bool.rec (Prod.fst _ _) (Prod.snd _ _) b)
  unitIso := NatIso.pi' (fun b => Bool.rec (Iso.refl _) (Iso.refl _) b)
  counitIso := Iso.refl _

/-- The product of two categories is the product of the family `LiftedPair C D`. -/
private def prodEquivalenceLiftedPair : C × D ≌ ∀ b, LiftedPair C D b :=
  ((ULiftHomULiftCategory.equiv C).prod (ULiftHomULiftCategory.equiv D)).trans
    (boolEquivalence (LiftedPair C D)).symm

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

private instance isCardinalAccessibleCategory_liftedPair
    [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory D κ] (b : Bool) :
    IsCardinalAccessibleCategory (LiftedPair C D b) κ :=
  Bool.rec ((ULiftHomULiftCategory.equiv C).isCardinalAccessibleCategory κ)
    ((ULiftHomULiftCategory.equiv D).isCardinalAccessibleCategory κ) b

private lemma hasCardinalLT_bool : HasCardinalLT Bool κ :=
  hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)

/-- A binary product of `κ`-accessible categories is `κ`-accessible. -/
instance isCardinalAccessibleCategory_prod [IsCardinalAccessibleCategory C κ]
    [IsCardinalAccessibleCategory D κ] : IsCardinalAccessibleCategory (C × D) κ :=
  have := isCardinalAccessibleCategory_pi (C := LiftedPair C D) (hasCardinalLT_bool κ)
  (prodEquivalenceLiftedPair C D).symm.isCardinalAccessibleCategory κ

variable {C D} in
/-- An object of a product of two categories is `κ`-presentable exactly when both of its components
are. -/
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

namespace Functor

/-- A functor into a binary product is `κ`-accessible when both components are. -/
instance isCardinalAccessible_prod'
    {K : Type u₁} {A : Type u₂} {C : Type u₃}
    [Category.{v₁} K] [Category.{v₂} A] [Category.{v₃} C]
    (F : K ⥤ A) (G : K ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (F.prod' G).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact preservesColimitsOfShape_prod' F G J

/-- The product `C × D ⥤ C' × D'` of two `κ`-accessible functors is `κ`-accessible. -/
instance isCardinalAccessible_prod {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] (F : C ⥤ C') (G : D ⥤ D') (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (F.prod G).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ⟨fun {E} => ⟨fun {c} hc => ?_⟩⟩⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact ⟨((F.prod G).mapCocone c).isColimitOfProd
    (isColimitOfPreserves F (isColimitOfPreserves (Prod.fst C D) hc))
    (isColimitOfPreserves G (isColimitOfPreserves (Prod.snd C D) hc))⟩

/-- A functor into a binary product preserves `κ`-presentable objects when both components do. -/
instance preservesCardinalPresentable_prod' {K A C : Type*} [Category* K] [Category* A]
    [Category* C] (F : K ⥤ A) (G : K ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] :
    (F.prod' G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_prod_iff κ _).2
      ⟨F.le_inverseImage_isCardinalPresentable κ X hX,
        G.le_inverseImage_isCardinalPresentable κ X hX⟩

/-- A product of `κ`-accessible functors is `κ`-accessible. -/
instance isCardinalAccessible_pi {I : Type t} {C : I → Type u₁} {D : I → Type u₂}
    [∀ i, Category.{v₁} (C i)] [∀ i, Category.{v₂} (D i)]
    (F : ∀ i, C i ⥤ D i) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (F i).IsCardinalAccessible κ] :
    (Functor.pi F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ⟨fun {G} => ⟨fun {c} hc => ?_⟩⟩⟩
  have (i : I) := Functor.preservesColimitsOfShape_of_isCardinalAccessible (F i) κ J
  exact ⟨((Functor.pi F).mapCocone c).isColimitOfPiEval fun i =>
    isColimitOfPreserves (F i) (isColimitOfPreserves (Pi.eval C i) hc)⟩

/-- A functor into a product category is `κ`-accessible when all its components are. -/
instance isCardinalAccessible_pi' {I : Type t} {C : I → Type u₂}
    [∀ i, Category.{v₂} (C i)] {A : Type u₁} [Category.{v₁} A]
    (F : ∀ i, A ⥤ C i) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (F i).IsCardinalAccessible κ] :
    (Functor.pi' F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  have (i : I) := (F i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact preservesColimitsOfShape_pi' F J

/-- A functor into a product of fewer than `κ` categories preserves `κ`-presentable objects when all
its components do. -/
lemma preservesCardinalPresentable_pi' {I : Type t} {C : I → Type u₂}
    [∀ i, Category.{v₂} (C i)] {A : Type u₁} [Category.{v₁} A]
    (F : ∀ i, A ⥤ C i) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hI : HasCardinalLT I κ)
    [∀ i, (F i).PreservesCardinalPresentable κ] :
    (Functor.pi' F).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply isCardinalPresentable_pi_of_forall hI
    intro i
    exact Functor.le_inverseImage_isCardinalPresentable (F i) κ X hX

end Functor

namespace AlephZeroCounterexample

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The filtered diagram of finite-support subfamilies of the constant singleton family. -/
private def finiteSupportDiagram :
    HasCardinalLT.Set ℕ Cardinal.aleph0.{0} ⥤ (ℕ → Type) where
  obj A n := { _x : PUnit.{1} // n ∈ A.val }
  map {A B} f := by
    -- A product morphism is the dependent family of its component morphisms.
    change ∀ n, { _x : PUnit.{1} // n ∈ A.val } ⟶ { _x : PUnit.{1} // n ∈ B.val }
    exact fun n => TypeCat.ofHom (fun x => ⟨x.val, f.le x.property⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone on finite-support subfamilies with point the constant singleton family. -/
private noncomputable def finiteSupportCocone : Cocone finiteSupportDiagram where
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

/-- The finite-support subfamilies have the constant singleton family as their filtered colimit. -/
private noncomputable def isColimitFiniteSupportCocone : IsColimit finiteSupportCocone := by
  refine finiteSupportCocone.isColimitOfPiEval fun n => ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun A x y _ => ?_)
  · let A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0} := ⟨{n}, by
      rw [hasCardinalLT_aleph0_iff]
      exact Set.finite_coe_iff.mpr (Set.finite_singleton n)⟩
    exact ⟨A, ⟨PUnit.unit, by simp [A]⟩, by cases x; rfl⟩
  · exact ⟨A, 𝟙 _, by cases x; cases y; rfl⟩

/-- At every finite stage there is a coordinate outside the support. -/
private lemma exists_notMem (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}) :
    ∃ n : ℕ, n ∉ A.val := by
  have hA : A.val.Finite := Set.finite_coe_iff.mp
    ((hasCardinalLT_aleph0_iff A.val).mp A.property)
  exact hA.exists_notMem

/-- A one-point type is finitely presentable in `Type`. -/
theorem isCardinalPresentable_punit : IsCardinalPresentable (PUnit.{1}) Cardinal.aleph0.{0} := by
  rw [Types.isCardinalPresentable_iff]
  exact (hasCardinalLT_aleph0_iff _).mpr inferInstance

/-- The constant family of one-point types is not finitely presentable in `ℕ → Type`, although each
component is (`isCardinalPresentable_punit`). So the bound on the index type in
`isCardinalPresentable_pi_iff` cannot be dropped. -/
theorem not_isCardinalPresentable_pi_punit :
    ¬ IsCardinalPresentable (fun _ : ℕ => PUnit.{1}) Cardinal.aleph0.{0} := by
  intro h
  have : IsCardinalPresentable finiteSupportCocone.pt Cardinal.aleph0.{0} := h
  obtain ⟨A, f, _⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    Cardinal.aleph0.{0} isColimitFiniteSupportCocone (𝟙 _)
  obtain ⟨n, hn⟩ := exists_notMem A
  exact hn (f n PUnit.unit).property

end AlephZeroCounterexample

end CategoryTheory
