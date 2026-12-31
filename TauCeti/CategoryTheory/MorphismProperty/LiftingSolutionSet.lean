/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.SolutionSetCondition
public import TauCeti.CategoryTheory.MorphismProperty.Factorization.Accessible
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Limits.Over

/-!
# Solution sets for lifting tests after an accessible functor

A square from a generating map to an arrow passing the tests factors through
a presentable arrow passing the same tests. Build a chain over the given arrow,
solving all the lifting problems of each stage at the next stage.
-/

public section

universe u v w

namespace CategoryTheory

open Limits SmallObject

variable {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
  (F G : C ⥤ D) (η : F ⟶ G)
  (κ : Cardinal.{w}) [Fact κ.IsRegular]

namespace NatTrans

variable {F G} [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]

include κ in
private lemma extend_retraction {X : C} (r : G.obj X ⟶ F.obj X)
    (hr : η.app X ≫ r = 𝟙 _) (A : Over X) (hA : IsCardinalPresentable A.left κ) :
    ∃ (B : Over X) (i : A ⟶ B) (_ : IsCardinalPresentable B.left κ)
      (g : G.obj A.left ⟶ F.obj B.left), η.app A.left ≫ g = F.map i.left := by
  let P := isCardinalPresentable C κ
  let j : CostructuredArrow P.ι X :=
    CostructuredArrow.mk (S := P.ι) (Y := (⟨A.left, hA⟩ : P.FullSubcategory)) A.hom
  have := F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ
    (CostructuredArrow P.ι X)
  have hc := isColimitOfPreserves F (P.ι.denseAt X)
  have hf : IsCardinalPresentable (F.obj A.left) κ := by infer_instance
  have hg : IsCardinalPresentable (G.obj A.left) κ := by infer_instance
  obtain ⟨k, u, g, h, _⟩ := IsCardinalPresentable.exists_of_square κ hc
    (η.app A.left) (G.map A.hom ≫ r) (j₀ := j) (𝟙 (F.obj A.left)) (by
      rw [← η.naturality_assoc, hr, Category.comp_id, Category.id_comp]
      change F.map A.hom = F.map (𝟙 _ ≫ A.hom)
      rw [Category.id_comp])
  exact ⟨Over.mk k.hom, Over.homMk (P.ι.map u.left) (CostructuredArrow.w u),
    k.left.property, g, h.trans (Category.id_comp _)⟩

end NatTrans

namespace SmallObject.SuccStruct

variable [HasColimitsOfSize.{w, w} C] {X : C} (Φ : SuccStruct (Over X))
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

include κ in
private lemma presentable_stage (hJ : HasCardinalLT J κ)
    (h₀ : IsCardinalPresentable Φ.X₀.left κ)
    (hs : ∀ A, IsCardinalPresentable A.left κ → IsCardinalPresentable (Φ.succ A).left κ)
    (j : J) : IsCardinalPresentable ((Φ.iterationFunctor J).obj j).left κ := by
  induction j using SuccOrder.limitRecOn with
  | isMin i hi =>
    obtain rfl : i = ⊥ := by simpa using hi
    have : IsCardinalPresentable ((Over.forget X).obj Φ.X₀) κ := h₀
    exact isCardinalPresentable_of_iso ((Over.forget X).mapIso
      (Φ.iterationFunctorObjBotIso J).symm) κ
  | succ i hi ih =>
    have : IsCardinalPresentable ((Over.forget X).obj
        (Φ.succ ((Φ.iterationFunctor J).obj i))) κ := hs _ ih
    exact isCardinalPresentable_of_iso ((Over.forget X).mapIso
      (Φ.iterationFunctorObjSuccIso i hi).symm) κ
  | isSuccLimit i hi ih =>
    have hc := isColimitOfPreserves (Over.forget X)
      ((Φ.iterationFunctor J).isColimitOfIsWellOrderContinuous i hi)
    refine @isCardinalPresentable_of_isColimit _ _ _ _ _ _ _ _ hc κ _ ?_ (fun j ↦ ih _ j.property)
    rw [hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)]
    exact hJ.of_injective (fun a ↦ a.val) Subtype.val_injective

end SmallObject.SuccStruct

namespace NatTrans

variable {F G} [IsCardinalAccessibleCategory C κ]
  [F.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [G.PreservesCardinalPresentable κ]

include κ in
private lemma retraction_chain {X : C} (r : G.obj X ⟶ F.obj X)
    (hr : η.app X ≫ r = 𝟙 _) (A : Over X) :
    ∃ Φ : SuccStruct (Over X), Φ.X₀ = A ∧
      ∀ B, IsCardinalPresentable B.left κ →
        IsCardinalPresentable (Φ.succ B).left κ ∧
          ∃ g : G.obj B.left ⟶ F.obj (Φ.succ B).left,
            η.app B.left ≫ g = F.map (Φ.toSucc B).left := by
  classical
  have aux (B : Over X) : ∃ (E : Over X) (i : B ⟶ E), IsCardinalPresentable B.left κ →
      IsCardinalPresentable E.left κ ∧
        ∃ g : G.obj B.left ⟶ F.obj E.left, η.app B.left ≫ g = F.map i.left := by
    by_cases h : IsCardinalPresentable B.left κ
    · obtain ⟨E, i, hE, g, hg⟩ := η.extend_retraction κ r hr B h
      exact ⟨E, i, fun _ ↦ ⟨hE, g, hg⟩⟩
    · exact ⟨B, 𝟙 _, fun h' ↦ (h h').elim⟩
  choose E i hi using aux
  exact ⟨⟨A, E, i⟩, rfl, hi⟩

variable [HasColimitsOfSize.{w, w} C] {ι : Type*} {S T : ι → D} (tests : ∀ i, S i ⟶ T i)

include κ in
private lemma presentable_solution {J : Type w} [LinearOrder J] [OrderBot J]
    [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J] (hJ : HasCardinalLT J κ)
    [PreservesColimitsOfShape J F]
    [∀ i, PreservesColimitsOfShape J (coyoneda.obj (Opposite.op (S i)))]
    (ht : ∀ (X : C) (i : ι) (s : S i ⟶ G.obj X), ∃ t, tests i ≫ t = s)
    {X : C} (r : G.obj X ⟶ F.obj X) (hr : η.app X ≫ r = 𝟙 _)
    {A : C} [IsCardinalPresentable A κ] (a : A ⟶ X) :
    ∃ (B : C) (i : A ⟶ B) (b : B ⟶ X), i ≫ b = a ∧ IsCardinalPresentable B κ ∧
      ∀ (k : ι) (s : S k ⟶ F.obj B), ∃ t, tests k ≫ t = s := by
  obtain ⟨Φ, h₀, hs⟩ := η.retraction_chain κ r hr (Over.mk a)
  have h (j : J) := Φ.presentable_stage κ hJ (by rw [h₀]; exact ‹IsCardinalPresentable A κ›)
    (fun B hB ↦ (hs B hB).1) j
  let l : Over.mk a ⟶ Φ.iteration J := eqToHom h₀.symm ≫ Φ.ιIteration J
  have hc := isColimitOfPreserves (Over.forget X) (Φ.isColimitIterationCocone J)
  refine ⟨_, l.left, (Φ.iteration J).hom, Over.w l, ?_, ?_⟩
  · exact @isCardinalPresentable_of_isColimit _ _ _ _ _ _ _ _ hc κ _
      ((hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)).mpr hJ) h
  intro k s
  obtain ⟨j, s', rfl⟩ := exists_hom_of_preservesColimit_coyoneda
    (isColimitOfPreserves F hc) s
  obtain ⟨g, hg⟩ := (hs _ (h j)).2
  obtain ⟨t, ht'⟩ := ht _ k (s' ≫ η.app _)
  let e := Φ.iterationFunctorObjSuccIso j (not_isMax j)
  let u := (Φ.iterationCocone J).ι.app (Order.succ j)
  refine ⟨t ≫ g ≫ F.map (e.inv.left ≫ u.left), ?_⟩
  erw [← Category.assoc, ht', Category.assoc, ← Category.assoc (η.app _) g, hg, ← F.map_comp]
  have hw := (Φ.iterationCocone J).w (homOfLE (Order.le_succ j))
  rw [Φ.iterationFunctor_map_succ j (not_isMax j), Category.assoc] at hw
  exact congrArg (fun z ↦ s' ≫ F.map z.left) hw

end NatTrans

namespace NatTrans

variable {F G} [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
  [F.IsAccessible.{w}] [G.IsAccessible.{w}] [HasColimitsOfSize.{w, w} C]
  {ι : Type*} [Small.{w} ι] {S T : ι → D} (tests : ∀ i, S i ⟶ T i)

omit [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D] [HasColimitsOfSize.{w, w} C] in
private lemma larger_rank (F : C ⥤ D) {α β : Cardinal.{w}}
    [Fact α.IsRegular] [Fact β.IsRegular] [IsCardinalAccessibleCategory C α]
    [IsCardinalAccessibleCategory D α] [F.IsCardinalAccessible α]
    [F.PreservesCardinalPresentable α] (h : α.SharplyLT β) :
    F.PreservesCardinalPresentable β := by
  apply IsCardinalAccessibleCategory.uniformization_aux F h
  intro X hx
  have : IsCardinalPresentable X α := hx
  exact isCardinalPresentable_of_le (F.obj X) h.le

/-- A uniform presentability bound for factoring maps into objects that pass
lifting tests. It suffices that the tests hold on the larger functor and that the
comparison splits on the object in question. -/
theorem exists_presentable_solution (A : C)
    (ht : ∀ (X : C) (i : ι) (s : S i ⟶ G.obj X), ∃ t, tests i ≫ t = s) :
    ∃ (β : Cardinal.{w}) (_ : Fact β.IsRegular) (_ : IsCardinalAccessibleCategory C β),
      ∀ ⦃X : C⦄ (r : G.obj X ⟶ F.obj X), η.app X ≫ r = 𝟙 _ → ∀ a : A ⟶ X,
      ∃ (B : C) (i : A ⟶ B) (b : B ⟶ X), i ≫ b = a ∧ IsCardinalPresentable B β ∧
        ∀ (k : ι) (s : S k ⟶ F.obj B), ∃ t, tests k ≫ t = s := by
  obtain ⟨α, _, _, _, _, _, _, _, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair F G
  choose μ hμ pμ using fun k ↦ (inferInstance : IsPresentable.{w} (S k)).exists_cardinal
  obtain ⟨ν, _, hν⟩ := Cardinal.SharplyLT.exists_of_small μ
  obtain ⟨δ, _, hα, hδ⟩ := Cardinal.SharplyLT.exists_of_pair α ν
  obtain ⟨γ, _, pA⟩ := (inferInstance : IsPresentable.{w} A).exists_cardinal
  obtain ⟨β, _, hβ, hγ⟩ := Cardinal.SharplyLT.exists_of_pair δ γ
  have hab := hα.trans hβ
  have := hab.isCardinalAccessibleCategory C
  have := F.isCardinalAccessible_of_le hab.le
  have := F.isCardinalAccessible_of_le hα.le
  have := larger_rank F hab
  have := larger_rank G hab
  have := isCardinalPresentable_of_le A hγ.le
  have : Nonempty δ.ord.ToType := Cardinal.nonempty_ord_toType (Fact.out : δ.IsRegular).ne_zero
  have := WellFoundedLT.toOrderBot δ.ord.ToType
  have : NoMaxOrder δ.ord.ToType := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  have := F.preservesColimitsOfShape_of_isCardinalAccessible δ δ.ord.ToType
  have (k : ι) := isCardinalPresentable_of_le (S k) ((hν k).le.trans hδ.le)
  have (k : ι) := preservesColimitsOfShape_of_isCardinalPresentable (S k) δ δ.ord.ToType
  have h : HasCardinalLT δ.ord.ToType β := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_ord_toType]
    exact hβ.lt
  exact ⟨β, inferInstance, inferInstance, fun _ r hr a ↦
    η.presentable_solution β tests h ht r hr a⟩

end NatTrans

namespace MorphismProperty

variable {I : MorphismProperty D}

/-- The arrow-category test for extending a square to a lift. -/
def liftingTest (i : Arrow D) : i ⟶ CategoryTheory.Arrow.mk (𝟙 i.right) :=
  CategoryTheory.Arrow.homMk i.hom (𝟙 _) (by simp)

/-- Right lifting against a class is injectivity for its arrow-category tests. -/
theorem rlp_iff_liftingTest (p : Arrow D) : I.rlp p.hom ↔
    ∀ (k : I.toSet) (s : k.val ⟶ p), ∃ t, liftingTest k.val ≫ t = s := by
  constructor
  · intro hp k s
    have := hp _ k.property
    have h : CommSq s.left k.val.hom p.hom s.right := ⟨s.w⟩
    exact ⟨CategoryTheory.Arrow.homMk h.lift s.right (by simp), by ext <;> simp [liftingTest]⟩
  · intro h A B i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨t, ht⟩ := h ⟨CategoryTheory.Arrow.mk i, hi⟩ (CategoryTheory.Arrow.homMk a b sq.w)
    refine ⟨⟨{ l := t.left, fac_left := ?_, fac_right := ?_ }⟩⟩
    · exact congrArg CategoryTheory.Arrow.Hom.left ht
    simpa [liftingTest, t.w] using congrArg CategoryTheory.Arrow.Hom.right ht

open FunctorialFactorizationData

private lemma retract_point (R : FunctorialFactorizationData I.rlp.llp I.rlp)
    {p : Arrow D} (hp : I.rlp p.hom) :
    ∃ r, (point R).app p ≫ r = 𝟙 p := by
  have := R.hi p _ hp
  have sq : CommSq (𝟙 _) (R.i.app p) p.hom (R.p.app p) := ⟨by simp⟩
  refine ⟨CategoryTheory.Arrow.homMk sq.lift (𝟙 _) (by simp), ?_⟩
  ext
  · rw [CategoryTheory.Arrow.comp_left, point_app_left]
    exact sq.fac_left
  · rw [CategoryTheory.Arrow.comp_right, point_app_right]
    exact Category.id_comp _

/-- If a class of arrows is detected by a small family of right lifting tests
after applying an accessible functor, it satisfies the solution-set condition.
The factorization of the test maps must have accessible middle-object functor. -/
theorem solutionSetConditionAt_of_liftingTests
    [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [HasColimitsOfSize.{w, w} C] [IsSmall.{w} I]
    (R : FunctorialFactorizationData I.rlp.llp I.rlp) [R.Z.IsAccessible.{w}]
    (H : Arrow C ⥤ Arrow D) [H.IsAccessible.{w}] (W K : MorphismProperty C)
    (hw : ∀ p : Arrow C, W p.hom ↔ I.rlp (H.obj p).hom) :
    SolutionSetConditionAt.{w} W K := by
  rw [solutionSetConditionAt_iff]
  intro A B i _
  have := FunctorialFactorizationData.isAccessible_rFun.{w} R
  let η : H ⟶ H ⋙ R.rFun := Functor.whiskerLeft H R.point
  obtain ⟨β, _, _, h⟩ := η.exists_presentable_solution
    (fun k : I.toSet ↦ liftingTest k.val) (CategoryTheory.Arrow.mk i)
    (fun X ↦ (rlp_iff_liftingTest _).mp (R.hp (H.obj X)))
  let P := W.objectPropertyArrow ⊓ isCardinalPresentable (Arrow C) β
  have : ObjectProperty.EssentiallySmall.{w} P :=
    ObjectProperty.EssentiallySmall.of_le (Q := isCardinalPresentable (Arrow C) β) inf_le_right
  obtain ⟨Q, _, hQ, hP⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  obtain ⟨ι, X, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{w} Q
  refine ⟨ofHoms (fun j ↦ (X j).hom), inferInstance, (ofHoms_le_iff _ _).mpr ?_, ?_⟩
  · intro j
    have hh : P (X j) := hQ _ ⟨j⟩
    exact (W.objectPropertyArrow_iff _).mp hh.1
  intro A' B' f hf sq
  obtain ⟨r, hr⟩ := retract_point R ((hw (CategoryTheory.Arrow.mk f)).mp hf)
  obtain ⟨p, a, b, hab, hp, hl⟩ := h r hr sq
  have hp' : P p := ⟨(W.objectPropertyArrow_iff _).mpr
    ((hw p).mpr ((rlp_iff_liftingTest _).mpr hl)), hp⟩
  obtain ⟨_, ⟨j⟩, ⟨e⟩⟩ := hP _ hp'
  have he := CategoryTheory.Arrow.mk_eq (X j)
  refine ⟨_, _, _, .mk j, a ≫ e.hom ≫ eqToHom he.symm, eqToHom he ≫ e.inv ≫ b, ?_⟩
  simp [hab]

end MorphismProperty

end CategoryTheory
