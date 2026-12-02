/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra

/-!
# Descent data are equivalent to coalgebras when base change holds

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` be a pseudofunctor to adjunctions satisfying
`Pseudofunctor.HasPullbackBaseChange`, and let `f i : X i ⟶ S` be a family of morphisms in a
category `C` with pullbacks. This file defines the comparison functor
`Pseudofunctor.descentToCoalgebra F hBC f : (F.comp Adj.forget₁).DescentData f ⥤
F.DescentDataAsCoalgebra f`, which keeps the local objects and the components of morphisms and
replaces gluing morphisms by the coactions `descentCoalgebraHom`, and proves that it is an
equivalence (`descentToCoalgebra_isEquivalence`). The inverse `Pseudofunctor.coalgebraToDescent`
is the reverse adjoint transposition `baseChangeTranspose`; it needs neither pullbacks nor base
change. The unit and counit of `Pseudofunctor.descentToCoalgebraEquivalence` have identity
components.

On the descent datum of an object `M` over `S` the coaction is the unit of the adjunction
(`descentCoalgebraHom_ofObj`), so the descent functor followed by `descentToCoalgebra` is
isomorphic to Mathlib's `toDescentDataAsCoalgebra` by a natural transformation with identity
components (`descentComparison`, `descentComparison_isIso`). For a single morphism `g`, Mathlib's
`DescentDataAsCoalgebra.coalgebraEquivalence` then identifies the composite with Beck's comonad
comparison functor (`toDescentDataCompDescentToCoalgebraIso`), so the descent functor along `g` is
an equivalence if and only if Beck's comparison functor is
(`isEquivalence_toDescentData_iff_isEquivalence_comonadComparison`).
-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Bicategory Opposite Limits LocallyDiscreteOpToCat Quiver.Hom

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}

/-- `baseChangeTranspose` of a morphism satisfying the counit law, along a square with equal legs,
is the identity. -/
lemma baseChangeTranspose_self {Y Z S : C} {r : Z ⟶ S} {g : Y ⟶ Z} {q : Y ⟶ S} (hg : g ≫ r = q)
    {M : (F.comp Adj.forget₁).obj (.mk (op Z))}
    (c : M ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward r).obj M))
    (hc : c ≫ (F.descentAdjunction r).counit.app M = 𝟙 _) :
    baseChangeTranspose hg hg c = 𝟙 _ := by
  rw [← pullHom_baseChangeTranspose (a := 𝟙 _) (b := 𝟙 _) (Category.id_comp _)
    (Category.id_comp _) _ g g g q (Category.comp_id _) (Category.comp_id _) hg,
    baseChangeTranspose_id, hc, Functor.map_id]
  simp [pullHom]

/-- `baseChangeTranspose` turns a morphism of coactions into a commutative square. -/
lemma baseChangeTranspose_naturality {Y Z W S : C} {a : Y ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ S}
    {g : W ⟶ S} {s : Y ⟶ S} (ha : a ≫ r = s) (hb : b ≫ g = s)
    {B B' : (F.comp Adj.forget₁).obj (.mk (op Z))} {M M' : (F.comp Adj.forget₁).obj (.mk (op W))}
    (k : B ⟶ B') (k' : M ⟶ M')
    (c : B ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M))
    (c' : B' ⟶ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.obj
      ((F.descentPushforward g).obj M'))
    (h : c ≫ ((F.comp Adj.forget₁).map r.op.toLoc).toFunctor.map
        ((F.descentPushforward g).map k') = k ≫ c') :
    ((F.comp Adj.forget₁).map a.op.toLoc).toFunctor.map k ≫ baseChangeTranspose ha hb c' =
      baseChangeTranspose ha hb c ≫ ((F.comp Adj.forget₁).map b.op.toLoc).toFunctor.map k' := by
  rw [← baseChangeTranspose_precomp, ← h, baseChangeTranspose_comp_map]

section

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The coaction of `K : F.DescentDataAsCoalgebra f`, written with the fibres and left adjoints of
`F.comp Adj.forget₁`. -/
noncomputable def DescentDataAsCoalgebra.coaction (K : F.DescentDataAsCoalgebra f) (i j : ι) :
    (K.obj i : (F.comp Adj.forget₁).obj (.mk (op (X i)))) ⟶
      ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.obj
        ((F.descentPushforward (f j)).obj (K.obj j)) :=
  K.hom i j

/-- The counit law of `DescentDataAsCoalgebra.coaction`. -/
lemma DescentDataAsCoalgebra.coaction_counit (K : F.DescentDataAsCoalgebra f) (i : ι) :
    K.coaction i i ≫ (F.descentAdjunction (f i)).counit.app (K.obj i) = 𝟙 _ :=
  K.counit i

/-- The coassociativity of `DescentDataAsCoalgebra.coaction`. -/
lemma DescentDataAsCoalgebra.coaction_coassoc (K : F.DescentDataAsCoalgebra f) (i j k : ι) :
    K.coaction i j ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentPushforward (f j)).map (K.coaction j k)) =
      K.coaction i k ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentAdjunction (f j)).unit.app ((F.descentPushforward (f k)).obj (K.obj k))) :=
  K.coassoc i j k

/-- Morphisms of coalgebras commute with `DescentDataAsCoalgebra.coaction`. -/
lemma DescentDataAsCoalgebra.coaction_comm {K K' : F.DescentDataAsCoalgebra f} (φ : K ⟶ K')
    (i j : ι) :
    K.coaction i j ≫ ((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.map
        ((F.descentPushforward (f j)).map (φ.hom j)) =
      φ.hom i ≫ K'.coaction i j :=
  φ.comm i j

variable (F f) in
/-- The descent datum attached to a coalgebra: its gluing morphism along `a : Y ⟶ X i` and
`b : Y ⟶ X j` is the `baseChangeTranspose` of the coaction `K_i ⟶ f_i^* (f_j)_* K_j`. -/
noncomputable def coalgebraToDescentObj (K : F.DescentDataAsCoalgebra f) :
    (F.comp Adj.forget₁).DescentData f where
  obj := K.obj
  hom _ _ i₁ i₂ _ _ hf₁ hf₂ := baseChangeTranspose hf₁ hf₂ (K.coaction i₁ i₂)
  pullHom_hom _ _ g _ q' hq _ _ _ _ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    pullHom_baseChangeTranspose hf₁ hf₂ _ g gf₁ gf₂ q' hgf₁ hgf₂ hq
  hom_self _ _ i _ hg := baseChangeTranspose_self hg _ (K.coaction_counit i)
  hom_comp _ _ i₁ i₂ i₃ _ _ _ hf₁ hf₂ hf₃ :=
    baseChangeTranspose_comp_baseChangeTranspose hf₁ hf₂ hf₃ _ _ _ (K.coaction_coassoc i₁ i₂ i₃)

variable (F f) in
/-- The functor from coalgebras to descent data, by the reverse adjoint transposition
`baseChangeTranspose`. It needs neither pullbacks nor base change. -/
noncomputable def coalgebraToDescent :
    F.DescentDataAsCoalgebra f ⥤ (F.comp Adj.forget₁).DescentData f where
  obj := coalgebraToDescentObj F f
  map {K K'} φ :=
    { hom := φ.hom
      comm _ _ i₁ i₂ _ _ hf₁ hf₂ :=
        baseChangeTranspose_naturality hf₁ hf₂ _ _ _ _ (K.coaction_comm φ i₁ i₂) }

end

variable (F) [HasPullbacks C] (hBC : F.HasPullbackBaseChange) {ι : Type t} {S : C} {X : ι → C}
  (f : ∀ i, X i ⟶ S)

/-- The comparison functor from descent data to coalgebras: it keeps the local objects and the
components of morphisms, and replaces the gluing morphisms by the coactions
`descentCoalgebraHom`. -/
noncomputable def descentToCoalgebra :
    (F.comp Adj.forget₁).DescentData f ⥤ F.DescentDataAsCoalgebra f where
  obj D :=
    { obj := D.obj
      hom := descentCoalgebraHom F hBC f D
      counit := descentCoalgebraHom_counit F hBC f D
      coassoc := descentCoalgebraHom_coassoc F hBC f D }
  map φ :=
    { hom := φ.hom
      comm := descentCoalgebraHom_naturality F hBC f φ }

/-- `descentToCoalgebra` keeps the local objects. -/
@[simp]
theorem descentToCoalgebra_obj_obj (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    ((descentToCoalgebra F hBC f).obj D).obj i = D.obj i := rfl

/-- The coactions of `descentToCoalgebra` are `descentCoalgebraHom`. -/
@[simp]
theorem descentToCoalgebra_obj_hom (D : (F.comp Adj.forget₁).DescentData f) (i j : ι) :
    ((descentToCoalgebra F hBC f).obj D).hom i j = descentCoalgebraHom F hBC f D i j := rfl

/-- `descentToCoalgebra` keeps the components of morphisms. -/
@[simp]
theorem descentToCoalgebra_map_hom {D E : (F.comp Adj.forget₁).DescentData f} (φ : D ⟶ E)
    (i : ι) : ((descentToCoalgebra F hBC f).map φ).hom i = φ.hom i := rfl

/-- The coaction of the descent datum attached to a coalgebra is the coaction of the coalgebra. -/
lemma descentCoalgebraHom_coalgebraToDescentObj (K : F.DescentDataAsCoalgebra f) (i j : ι) :
    descentCoalgebraHom F hBC f (coalgebraToDescentObj F f K) i j = K.hom i j :=
  baseChangeTranspose_injective hBC (IsPullback.of_hasPullback (f i) (f j))
    (baseChangeTranspose_descentCoalgebraHom F hBC f _ _ _ _ rfl pullback.condition.symm)

/-- `descentToCoalgebra` is an equivalence, with inverse `coalgebraToDescent`: the unit and
counit have identity components. -/
noncomputable def descentToCoalgebraEquivalence :
    (F.comp Adj.forget₁).DescentData f ≌ F.DescentDataAsCoalgebra f where
  functor := descentToCoalgebra F hBC f
  inverse := coalgebraToDescent F f
  unitIso := NatIso.ofComponents
    (fun D ↦ DescentData.isoMk (fun _ ↦ Iso.refl _) (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ by
      erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact baseChangeTranspose_descentCoalgebraHom F hBC f D f₁ f₂ q hf₁ hf₂))
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun K ↦ DescentDataAsCoalgebra.isoMk (fun _ ↦ Iso.refl _) (fun i j ↦ by
      erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact descentCoalgebraHom_coalgebraToDescentObj F hBC f K i j))
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp D := by ext i; exact Category.comp_id (𝟙 (D.obj i))

/-- The comparison functor `descentToCoalgebra` is an equivalence. -/
theorem descentToCoalgebra_isEquivalence : (descentToCoalgebra F hBC f).IsEquivalence :=
  (descentToCoalgebraEquivalence F hBC f).isEquivalence_functor

/-- The coaction of the descent datum of an object `M` over `S` is the unit of the adjunction;
this is the component identity relating `descentToCoalgebra` to Beck's comparison. -/
theorem descentCoalgebraHom_ofObj (M : (F.obj (.mk (op S))).obj) (i j : ι) :
    descentCoalgebraHom F hBC f ((F.comp Adj.forget₁).toDescentData f |>.obj M) i j =
      (F.map (f i).op.toLoc).l.toFunctor.map
        ((F.map (f j).op.toLoc).adj.unit.toNatTrans.app M) := by
  apply baseChangeTranspose_injective hBC (IsPullback.of_hasPullback (f i) (f j))
  have := baseChangeTranspose_comp_map_unit rfl pullback.condition.symm
    (𝟙 (((F.comp Adj.forget₁).map (f i).op.toLoc).toFunctor.obj M)) (g := f j)
  rw [Category.id_comp] at this
  rw [baseChangeTranspose_descentCoalgebraHom F hBC f _ _ _ _ rfl pullback.condition.symm]
  refine Eq.trans ?_ this.symm
  rw [Functor.map_id, Category.id_comp]
  rfl

/-- The comparison isomorphism between the coalgebra attached to the descent datum of `M` and the
canonical coalgebra of `M`; its components are identities. -/
noncomputable def descentComparisonAppIso (M : (F.obj (.mk (op S))).obj) :
    ((F.comp Adj.forget₁).toDescentData f ⋙ descentToCoalgebra F hBC f).obj M ≅
      (F.toDescentDataAsCoalgebra f).obj M :=
  DescentDataAsCoalgebra.isoMk (fun _ ↦ Iso.refl _) (fun i j ↦ by
    erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
    exact descentCoalgebraHom_ofObj F hBC f M i j)

/-- The natural transformation from the descent functor followed by `descentToCoalgebra` to
Mathlib's `toDescentDataAsCoalgebra`, with identity components. -/
noncomputable def descentComparison :
    (F.comp Adj.forget₁).toDescentData f ⋙ descentToCoalgebra F hBC f ⟶
      F.toDescentDataAsCoalgebra f where
  app M := (descentComparisonAppIso F hBC f M).hom
  naturality _ _ φ := by
    ext i
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `descentComparison` is an isomorphism. -/
instance descentComparison_isIso : IsIso (descentComparison F hBC f) := by
  have (M : (F.comp Adj.forget₁).obj (.mk (op S))) : IsIso ((descentComparison F hBC f).app M) :=
    (descentComparisonAppIso F hBC f M).isIso_hom
  exact NatIso.isIso_of_isIso_app _

section Singleton

variable (J : Type*) [Unique J] {Y : C} (g : Y ⟶ S)

/-- For a single morphism `g`, the descent functor followed by `descentToCoalgebra` and Mathlib's
`DescentDataAsCoalgebra.coalgebraEquivalence` is Beck's comparison functor for the comonad of
`g^* ⊣ g_*`. -/
noncomputable def toDescentDataCompDescentToCoalgebraIso :
    (F.comp Adj.forget₁).toDescentData (fun _ : J ↦ g) ⋙ descentToCoalgebra F hBC (fun _ ↦ g) ⋙
      (DescentDataAsCoalgebra.coalgebraEquivalence F J g).functor ≅
    Comonad.comparison (Adjunction.ofCat (F.map g.op.toLoc).adj) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (descentComparison F hBC (fun _ : J ↦ g))) _ ≪≫
    F.toDescentDataAsCoalgebraCompCoalgebraEquivalenceFunctorIso J g

include hBC in
/-- For a single morphism `g`, the descent functor is an equivalence if and only if Beck's
comparison functor for the comonad of `g^* ⊣ g_*` is an equivalence. -/
theorem isEquivalence_toDescentData_iff_isEquivalence_comonadComparison :
    ((F.comp Adj.forget₁).toDescentData (fun _ : J ↦ g)).IsEquivalence ↔
      (Comonad.comparison (Adjunction.ofCat (F.map g.op.toLoc).adj)).IsEquivalence := by
  have := descentToCoalgebra_isEquivalence F hBC (fun _ : J ↦ g)
  refine Iff.trans ?_
    (Functor.isEquivalence_iff_of_iso (toDescentDataCompDescentToCoalgebraIso F hBC J g))
  let E := descentToCoalgebra F hBC (fun _ : J ↦ g) ⋙
    (DescentDataAsCoalgebra.coalgebraEquivalence F J g).functor
  have : E.IsEquivalence := Functor.isEquivalence_trans _ _
  constructor <;> intro h
  · exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ E h this
  · exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ E this h

end Singleton

end CategoryTheory.Pseudofunctor
