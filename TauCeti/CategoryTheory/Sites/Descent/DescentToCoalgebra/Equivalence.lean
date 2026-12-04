/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Basic

/-!
# Descent data are equivalent to coalgebras when base change holds

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` be a pseudofunctor to adjunctions satisfying
`Pseudofunctor.HasPullbackBaseChange`, and let `f i : X i ⟶ S` be a family of morphisms in a
category `C` with pullbacks. This file defines the comparison functor
`Pseudofunctor.descentToCoalgebra F hBC f : (F.comp Adj.forget₁).DescentData f ⥤
F.DescentDataAsCoalgebra f`, which keeps the local objects and the components of morphisms and
replaces gluing morphisms by the coactions `descentCoalgebraHom`, and proves that it is an
equivalence (`descentToCoalgebra_isEquivalence`). This is the Bénabou–Roubaud theorem. The
inverse `Pseudofunctor.coalgebraToDescent` is the reverse adjoint transposition
`baseChangeTranspose`; it needs neither pullbacks nor base change. The unit and counit of
`Pseudofunctor.descentToCoalgebraEquivalence` have identity components.

On the descent datum of an object `M` over `S`, the coaction `i → j` is `f_i^*` applied to the
unit of `f_j^* ⊣ (f_j)_*` at `M` (`descentCoalgebraHom_ofObj`), which is the coaction of Mathlib's
`toDescentDataAsCoalgebra`. So the descent functor followed by `descentToCoalgebra` is isomorphic
to `toDescentDataAsCoalgebra` by a natural transformation with identity components
(`descentComparison`, `descentComparison_isIso`), and the descent functor is an equivalence if and
only if `toDescentDataAsCoalgebra` is
(`isEquivalence_toDescentData_iff_isEquivalence_toDescentDataAsCoalgebra`). For a single morphism
`g`, Mathlib's `DescentDataAsCoalgebra.coalgebraEquivalence` identifies the composite with Beck's
comonad comparison functor
(`toDescentDataCompDescentToCoalgebraCompCoalgebraEquivalenceFunctorIso`), so the descent functor
along `g` is an equivalence if and only if Beck's comparison functor is
(`isEquivalence_toDescentData_iff_isEquivalence_comonadComparison`).

## References

* J. Bénabou, J. Roubaud, *Monades et descente*, C. R. Acad. Sci. Paris Sér. A-B 270 (1970),
  A96–A98.
* G. Janelidze, W. Tholen, *Facets of descent, I*, Appl. Categ. Structures 2 (1994), 245–281.
-/

public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Bicategory Opposite Limits LocallyDiscreteOpToCat Quiver.Hom

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}

section

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable (F f) in
/-- The descent datum attached to a coalgebra: its gluing morphism along `a : Y ⟶ X i` and
`b : Y ⟶ X j` is the `baseChangeTranspose` of the coaction `K.hom i j : K_i ⟶ f_i^* (f_j)_* K_j`. -/
@[expose] noncomputable def coalgebraToDescentObj (K : F.DescentDataAsCoalgebra f) :
    (F.comp Adj.forget₁).DescentData f where
  obj := K.obj
  hom _ _ i₁ i₂ _ _ hf₁ hf₂ := baseChangeTranspose hf₁ hf₂ (K.hom i₁ i₂)
  pullHom_hom _ _ g _ q' hq _ _ _ _ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    pullHom_baseChangeTranspose hf₁ hf₂ _ g gf₁ gf₂ q' hgf₁ hgf₂ hq
  hom_self _ _ i _ hg := baseChangeTranspose_self hg _ (K.counit i)
  hom_comp _ _ i₁ i₂ i₃ _ _ _ hf₁ hf₂ hf₃ :=
    baseChangeTranspose_comp_baseChangeTranspose hf₁ hf₂ hf₃ _ _ _ (K.coassoc i₁ i₂ i₃)

variable (F f) in
/-- The functor from coalgebras to descent data, by the reverse adjoint transposition
`baseChangeTranspose`. It needs neither pullbacks nor base change. -/
@[expose] noncomputable def coalgebraToDescent :
    F.DescentDataAsCoalgebra f ⥤ (F.comp Adj.forget₁).DescentData f where
  obj := coalgebraToDescentObj F f
  map {K K'} φ :=
    { hom := φ.hom
      comm _ _ i₁ i₂ _ _ hf₁ hf₂ :=
        baseChangeTranspose_naturality hf₁ hf₂ _ _ _ _ (φ.comm i₁ i₂) }

/-- `coalgebraToDescent` keeps the local objects. -/
@[simp]
lemma coalgebraToDescent_obj_obj (K : F.DescentDataAsCoalgebra f) (i : ι) :
    ((coalgebraToDescent F f).obj K).obj i = K.obj i := (rfl)

/-- The gluing morphisms of `coalgebraToDescent` are the transposes of the coactions. -/
@[simp]
lemma coalgebraToDescent_obj_hom (K : F.DescentDataAsCoalgebra f) {Y : C} (q : Y ⟶ S)
    {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((coalgebraToDescent F f).obj K).hom q f₁ f₂ hf₁ hf₂ =
      baseChangeTranspose hf₁ hf₂ (K.hom i₁ i₂) := (rfl)

/-- `coalgebraToDescent` keeps the components of morphisms. -/
@[simp]
lemma coalgebraToDescent_map_hom {K K' : F.DescentDataAsCoalgebra f} (φ : K ⟶ K') (i : ι) :
    ((coalgebraToDescent F f).map φ).hom i = φ.hom i := (rfl)

end

variable (F) [HasPullbacks C] (hBC : F.HasPullbackBaseChange) {ι : Type t} {S : C} {X : ι → C}
  (f : ∀ i, X i ⟶ S)

/-- The comparison functor from descent data to coalgebras: it keeps the local objects and the
components of morphisms, and replaces the gluing morphisms by the coactions
`descentCoalgebraHom`. -/
@[expose] noncomputable def descentToCoalgebra :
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
    ((descentToCoalgebra F hBC f).obj D).obj i = D.obj i := (rfl)

/-- The coactions of `descentToCoalgebra` are `descentCoalgebraHom`. -/
@[simp]
theorem descentToCoalgebra_obj_hom (D : (F.comp Adj.forget₁).DescentData f) (i j : ι) :
    ((descentToCoalgebra F hBC f).obj D).hom i j = descentCoalgebraHom F hBC f D i j := (rfl)

/-- `descentToCoalgebra` keeps the components of morphisms. -/
@[simp]
theorem descentToCoalgebra_map_hom {D E : (F.comp Adj.forget₁).DescentData f} (φ : D ⟶ E)
    (i : ι) : ((descentToCoalgebra F hBC f).map φ).hom i = φ.hom i := (rfl)

/-- The coaction of the descent datum attached to a coalgebra is the coaction of the coalgebra. -/
@[simp]
lemma descentCoalgebraHom_coalgebraToDescent_obj (K : F.DescentDataAsCoalgebra f) (i j : ι) :
    descentCoalgebraHom F hBC f ((coalgebraToDescent F f).obj K) i j = K.hom i j :=
  baseChangeTranspose_injective hBC (IsPullback.of_hasPullback (f i) (f j))
    (baseChangeTranspose_descentCoalgebraHom F hBC f _ _ _ _ rfl pullback.condition.symm)

/-- `descentToCoalgebra` is an equivalence, with inverse `coalgebraToDescent`: the unit and
counit have identity components. -/
@[expose] noncomputable def descentToCoalgebraEquivalence :
    (F.comp Adj.forget₁).DescentData f ≌ F.DescentDataAsCoalgebra f where
  functor := descentToCoalgebra F hBC f
  inverse := coalgebraToDescent F f
  unitIso := NatIso.ofComponents
    (fun D ↦ DescentData.isoMk (fun _ ↦ Iso.refl _) (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ by
      -- `erw`: `(Iso.refl _).hom` is `𝟙` only after unfolding the fibres of `F.comp Adj.forget₁`
      -- to those of `F`, which `simp` does not do.
      erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact baseChangeTranspose_descentCoalgebraHom F hBC f D f₁ f₂ q hf₁ hf₂))
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun K ↦ DescentDataAsCoalgebra.isoMk (fun _ ↦ Iso.refl _) (fun i j ↦ by
      -- `erw`: `(Iso.refl _).hom` is `𝟙` only after unfolding the fibres of `F.comp Adj.forget₁`
      -- to those of `F`, which `simp` does not do.
      erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact descentCoalgebraHom_coalgebraToDescent_obj F hBC f K i j))
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  -- The components of the unit and counit are identities, by `Iso.refl`.
  functor_unitIso_comp D := by ext i; exact Category.comp_id (𝟙 (D.obj i))

/-- The functor of `descentToCoalgebraEquivalence` is `descentToCoalgebra`. -/
@[simp]
lemma descentToCoalgebraEquivalence_functor :
    (descentToCoalgebraEquivalence F hBC f).functor = descentToCoalgebra F hBC f := (rfl)

/-- The inverse of `descentToCoalgebraEquivalence` is `coalgebraToDescent`. -/
@[simp]
lemma descentToCoalgebraEquivalence_inverse :
    (descentToCoalgebraEquivalence F hBC f).inverse = coalgebraToDescent F f := (rfl)

/-- The unit of `descentToCoalgebraEquivalence` has identity components. -/
@[simp]
lemma descentToCoalgebraEquivalence_unitIso_hom_app_hom
    (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    ((descentToCoalgebraEquivalence F hBC f).unitIso.hom.app D).hom i = 𝟙 _ := (rfl)

/-- The inverse of the unit of `descentToCoalgebraEquivalence` has identity components. -/
@[simp]
lemma descentToCoalgebraEquivalence_unitIso_inv_app_hom
    (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    ((descentToCoalgebraEquivalence F hBC f).unitIso.inv.app D).hom i = 𝟙 _ := (rfl)

/-- The counit of `descentToCoalgebraEquivalence` has identity components. -/
@[simp]
lemma descentToCoalgebraEquivalence_counitIso_hom_app_hom (K : F.DescentDataAsCoalgebra f)
    (i : ι) : ((descentToCoalgebraEquivalence F hBC f).counitIso.hom.app K).hom i = 𝟙 _ := (rfl)

/-- The comparison functor `descentToCoalgebra` is an equivalence. -/
theorem descentToCoalgebra_isEquivalence : (descentToCoalgebra F hBC f).IsEquivalence :=
  (descentToCoalgebraEquivalence F hBC f).isEquivalence_functor

/-- `coalgebraToDescent` is left inverse to `descentToCoalgebra`: the inverse of the unit of
`descentToCoalgebraEquivalence`, whose components are identities. -/
@[expose] noncomputable def descentToCoalgebraCompCoalgebraToDescentIso :
    descentToCoalgebra F hBC f ⋙ coalgebraToDescent F f ≅ 𝟭 _ :=
  (descentToCoalgebraEquivalence F hBC f).unitIso.symm

/-- The components of `descentToCoalgebraCompCoalgebraToDescentIso` are identities. -/
@[simp]
lemma descentToCoalgebraCompCoalgebraToDescentIso_hom_app_hom
    (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    ((descentToCoalgebraCompCoalgebraToDescentIso F hBC f).hom.app D).hom i = 𝟙 _ := (rfl)

/-- The components of the inverse of `descentToCoalgebraCompCoalgebraToDescentIso` are
identities. -/
@[simp]
lemma descentToCoalgebraCompCoalgebraToDescentIso_inv_app_hom
    (D : (F.comp Adj.forget₁).DescentData f) (i : ι) :
    ((descentToCoalgebraCompCoalgebraToDescentIso F hBC f).inv.app D).hom i = 𝟙 _ := (rfl)

/-- An isomorphism `e` from a descent datum `D` to the descent datum of a coalgebra `K` gives an
isomorphism from the coalgebra of `D` to `K` with the same components. -/
@[expose] noncomputable def descentToCoalgebraObjIsoOfIso {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) :
    (descentToCoalgebra F hBC f₀).obj D ≅ K :=
  DescentDataAsCoalgebra.isoMk (fun i ↦
    { hom := e.hom.hom i
      inv := e.inv.hom i
      hom_inv_id := by
        have h := congrArg (fun φ ↦ DescentData.Hom.hom φ i) e.hom_inv_id
        simp only [DescentData.comp_hom, DescentData.id_hom] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun φ ↦ DescentData.Hom.hom φ i) e.inv_hom_id
        simp only [DescentData.comp_hom, DescentData.id_hom] at h
        exact h }) fun i j ↦ by
    have h := descentCoalgebraHom_naturality F hBC f₀ e.hom i j
    rw [descentCoalgebraHom_coalgebraToDescent_obj] at h
    exact h

@[simp]
lemma descentToCoalgebraObjIsoOfIso_hom_hom {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) (i : ι₀) :
    (descentToCoalgebraObjIsoOfIso F hBC e).hom.hom i = e.hom.hom i := (rfl)

@[simp]
lemma descentToCoalgebraObjIsoOfIso_inv_hom {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) (i : ι₀) :
    (descentToCoalgebraObjIsoOfIso F hBC e).inv.hom i = e.inv.hom i := (rfl)

/-- The coaction `i → j` of the descent datum of `M` is `f_i^*` applied to the unit of
`f_j^* ⊣ (f_j)_*` at `M`, i.e. the coaction of `toDescentDataAsCoalgebra`. -/
@[simp]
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
  -- The two sides differ only in writing the left adjoints and the unit with `F.comp Adj.forget₁`
  -- and `descentAdjunction`, which agree definitionally with `(F.map _).l` and `(F.map _).adj`.
  rfl

/-- The comparison isomorphism between the coalgebra attached to the descent datum of `M` and the
canonical coalgebra of `M`; its components are identities. -/
noncomputable def descentComparisonAppIso (M : (F.obj (.mk (op S))).obj) :
    ((F.comp Adj.forget₁).toDescentData f ⋙ descentToCoalgebra F hBC f).obj M ≅
      (F.toDescentDataAsCoalgebra f).obj M :=
  DescentDataAsCoalgebra.isoMk (fun _ ↦ Iso.refl _) (fun i j ↦ by
    -- `erw`: `(Iso.refl _).hom` is `𝟙` only after unfolding the fibres of `F.comp Adj.forget₁`
    -- to those of `F`, which `simp` does not do.
    erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
    exact descentCoalgebraHom_ofObj F hBC f M i j)

/-- The components of `descentComparisonAppIso` are identities. -/
@[simp]
lemma descentComparisonAppIso_hom_hom (M : (F.obj (.mk (op S))).obj) (i : ι) :
    (descentComparisonAppIso F hBC f M).hom.hom i = 𝟙 _ := (rfl)

/-- The natural transformation from the descent functor followed by `descentToCoalgebra` to
Mathlib's `toDescentDataAsCoalgebra`, with identity components. -/
noncomputable def descentComparison :
    (F.comp Adj.forget₁).toDescentData f ⋙ descentToCoalgebra F hBC f ⟶
      F.toDescentDataAsCoalgebra f where
  app M := (descentComparisonAppIso F hBC f M).hom
  naturality _ _ φ := by
    ext i
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `descentComparison` are identities. -/
@[simp]
lemma descentComparison_app_hom (M : (F.obj (.mk (op S))).obj) (i : ι) :
    ((descentComparison F hBC f).app M).hom i = 𝟙 _ := (rfl)

/-- `descentComparison` is an isomorphism. -/
instance descentComparison_isIso : IsIso (descentComparison F hBC f) := by
  have (M : (F.comp Adj.forget₁).obj (.mk (op S))) : IsIso ((descentComparison F hBC f).app M) :=
    (descentComparisonAppIso F hBC f M).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- `descentComparison` as a natural isomorphism. -/
noncomputable def descentComparisonIso :
    (F.comp Adj.forget₁).toDescentData f ⋙ descentToCoalgebra F hBC f ≅
      F.toDescentDataAsCoalgebra f :=
  @asIso _ _ _ _ (descentComparison F hBC f) (descentComparison_isIso F hBC f)

@[simp]
lemma descentComparisonIso_hom : (descentComparisonIso F hBC f).hom = descentComparison F hBC f :=
  (rfl)

/-- The components of the inverse of `descentComparisonIso` are identities. -/
@[simp]
lemma descentComparisonIso_inv_app_hom (M : (F.obj (.mk (op S))).obj) (i : ι) :
    ((descentComparisonIso F hBC f).inv.app M).hom i = 𝟙 _ := by
  have h := congrArg (fun φ ↦ φ.hom i) ((descentComparisonIso F hBC f).hom_inv_id_app M)
  simp only [DescentDataAsCoalgebra.comp_hom, DescentDataAsCoalgebra.id_hom,
    descentComparisonIso_hom, descentComparison_app_hom] at h
  exact (Category.id_comp _).symm.trans h

include hBC in
/-- The descent functor along `f` is an equivalence if and only if Mathlib's
`toDescentDataAsCoalgebra f` is. -/
theorem isEquivalence_toDescentData_iff_isEquivalence_toDescentDataAsCoalgebra :
    ((F.comp Adj.forget₁).toDescentData f).IsEquivalence ↔
      (F.toDescentDataAsCoalgebra f).IsEquivalence := by
  -- The instances are passed explicitly: the local hypotheses below are not found by instance
  -- synthesis here.
  have hD := descentToCoalgebra_isEquivalence F hBC f
  refine Iff.trans ?_ (Functor.isEquivalence_iff_of_iso (descentComparisonIso F hBC f))
  constructor <;> intro h
  · exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ (descentToCoalgebra F hBC f) h hD
  · exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ (descentToCoalgebra F hBC f) hD h

section Singleton

variable (J : Type*) [Unique J] {Y : C} (g : Y ⟶ S)

/-- For a single morphism `g`, the descent functor followed by `descentToCoalgebra` and Mathlib's
`DescentDataAsCoalgebra.coalgebraEquivalence` is Beck's comparison functor for the comonad of
`g^* ⊣ g_*`. -/
noncomputable def toDescentDataCompDescentToCoalgebraCompCoalgebraEquivalenceFunctorIso :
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
      (Comonad.comparison (Adjunction.ofCat (F.map g.op.toLoc).adj)).IsEquivalence :=
  (isEquivalence_toDescentData_iff_isEquivalence_toDescentDataAsCoalgebra F hBC _).trans
    (isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison J g)

end Singleton

end CategoryTheory.Pseudofunctor
