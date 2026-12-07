/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.PUnit
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

/-!
# Models of linearized Frobenius modules along scalar extension

A model over the source ring of a finite projective linearized module consists of a finite
projective linearized module over the source and an identification of its scalar extension
with the target. For a varying target, morphisms are compatible pairs of horizontal maps.
For a fixed target, only isomorphisms of the source modules preserving the chosen
identifications are allowed.

Both categories use `CategoryTheory.Limits.CategoricalPullback`. Taking the pullback on
cores over a point gives the fixed-target groupoid, which retains automorphisms of the
model that become identities after scalar extension. The comparison laws use
`TauCeti.FrobeniusModuleCat.extendScalarsComp` and its coherence isomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoricalPullback

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]
  {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (hf : f.comp σ = τ.comp f)

/-- A finite projective source and target module with an isomorphism from the scalar
extension of the source to the target. Maps are compatible pairs of horizontal maps. -/
noncomputable abbrev ScalarExtensionModel :=
  (extendScalarsFiniteProjective f hf) ⊡ (𝟭 (isFiniteProjective τ).FullSubcategory)

/-- Models of a fixed finite projective target module, with source isomorphisms commuting
with the specified comparison to the target. -/
noncomputable abbrev ScalarExtensionModelOf (M : (isFiniteProjective τ).FullSubcategory) :=
  (extendScalarsFiniteProjective f hf).core ⊡
    (Functor.fromPUnit (Core.mk M) : Discrete PUnit.{1} ⥤ _)

namespace ScalarExtensionModelOf

variable {f hf} {M : (isFiniteProjective τ).FullSubcategory}

/-- A model of `M` with source `N` and the specified scalar-extension isomorphism. -/
-- The source projection must compute to N to use this constructor with comparison.
@[expose]
noncomputable def mk (N : (isFiniteProjective σ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    ScalarExtensionModelOf f hf M :=
  ⟨⟨N⟩, ⟨PUnit.unit⟩, Core.isoMk e⟩

/-- The comparison from the scalar extension of the model's source to its fixed target. -/
def comparison (x : ScalarExtensionModelOf f hf M) :
    (extendScalarsFiniteProjective f hf).obj x.fst.of ≅ M :=
  x.iso.hom.iso

/-- Constructing a model keeps the chosen comparison. -/
@[simp]
theorem comparison_mk (N : (isFiniteProjective σ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    (mk N e : ScalarExtensionModelOf f hf M).comparison = e :=
  (rfl)

/-- A morphism of models lies over the identity of the target. -/
@[reassoc (attr := simp)]
theorem map_hom_comp_comparison {x y : ScalarExtensionModelOf f hf M} (a : x ⟶ y) :
    (extendScalarsFiniteProjective f hf).map a.fst.iso.hom ≫ y.comparison.hom =
      x.comparison.hom := by
  have hw : (extendScalarsFiniteProjective f hf).core.map a.fst ≫ y.iso.hom =
      x.iso.hom :=
    a.w.trans (Category.comp_id _)
  exact ((Core.inclusion _).map_comp _ _).symm.trans (congrArg ((Core.inclusion _).map) hw)

/-- A morphism of fixed-target models is precisely a source isomorphism whose extension
intertwines their comparisons. -/
def homEquiv (x y : ScalarExtensionModelOf f hf M) :
    (x ⟶ y) ≃
      {e : x.fst.of ≅ y.fst.of //
        (extendScalarsFiniteProjective f hf).map e.hom ≫ y.comparison.hom =
          x.comparison.hom} where
  toFun a := ⟨a.fst.iso, map_hom_comp_comparison a⟩
  invFun e :=
    { fst := ⟨e.val⟩
      snd := Discrete.eqToHom (Subsingleton.elim _ _)
      w := Core.hom_ext (by simpa [comparison, Functor.fromPUnit] using e.property) }
  left_inv a := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The morphism equivalence reads off the source isomorphism. -/
@[simp]
theorem homEquiv_apply_coe {x y : ScalarExtensionModelOf f hf M} (a : x ⟶ y) :
    (x.homEquiv y a).val = a.fst.iso :=
  (rfl)

/-- The map defined by a compatible source isomorphism has that source component. -/
@[simp]
theorem homEquiv_symm_apply_fst {x y : ScalarExtensionModelOf f hf M}
    (a : {e : x.fst.of ≅ y.fst.of //
      (extendScalarsFiniteProjective f hf).map e.hom ≫ y.comparison.hom = x.comparison.hom}) :
    ((x.homEquiv y).symm a).fst = ⟨a.val⟩ :=
  (rfl)

/-- A module is a model of itself along the identity ring map. -/
-- The source computes to N so this model can serve as the right operand of trans.
@[expose]
noncomputable def self (N : (isFiniteProjective σ).FullSubcategory) :
    ScalarExtensionModelOf (σ := σ) (τ := σ) (RingHom.id R) rfl N :=
  mk N ((isFiniteProjective σ).isoMk ((extendScalarsId (σ := σ) rfl).app N.obj))

/-- The comparison of the identity model is the identity scalar-extension isomorphism. -/
@[simp]
theorem comparison_self_hom (N : (isFiniteProjective σ).FullSubcategory) :
    (self N).comparison.hom.hom = (extendScalarsId (σ := σ) rfl).hom.app N.obj := by
  simp only [self, comparison_mk]
  rfl

section Trans

variable {T : Type u} [CommRing T] {υ : T →+* T}
  {g : S →+* T} {hg : g.comp τ = υ.comp g}
  {P : (isFiniteProjective υ).FullSubcategory}

/-- Compose successive models by extending the first comparison and then applying the second.
The intermediate module is the source of the second model. -/
-- Expose the source of this model so that it can be used as the target of an earlier model.
@[expose]
noncomputable def trans (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    ScalarExtensionModelOf (g.comp f) (RingHom.comp_intertwines hf hg) P :=
  let e : (extendScalarsFiniteProjective (g.comp f) (RingHom.comp_intertwines hf hg)).obj
      x.fst.of ≅ (extendScalarsFiniteProjective g hg).obj
        ((extendScalarsFiniteProjective f hf).obj x.fst.of) :=
    (isFiniteProjective υ).isoMk
      ((extendScalarsComp f hf g hg (RingHom.comp_intertwines hf hg)).app x.fst.of.obj)
  mk x.fst.of (e ≪≫ (extendScalarsFiniteProjective g hg).mapIso x.comparison ≪≫ y.comparison)

/-- The composite comparison first uses the scalar-extension composition isomorphism. -/
theorem comparison_trans_hom (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (y.trans x).comparison.hom.hom =
      (extendScalarsComp f hf g hg (RingHom.comp_intertwines hf hg)).hom.app x.fst.of.obj ≫
        (extendScalars g hg).map x.comparison.hom.hom ≫ y.comparison.hom.hom := by
  simp only [trans, comparison_mk, Iso.trans_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  rfl

/-- Composition with a fixed model transports maps by their source isomorphisms. -/
-- Expose the object map so the source projection of a mapped arrow has the original endpoints.
@[expose]
noncomputable def transFunctor (y : ScalarExtensionModelOf g hg P) :
    ScalarExtensionModelOf f hf y.fst.of ⥤
      ScalarExtensionModelOf (g.comp f) (RingHom.comp_intertwines hf hg) P where
  obj := y.trans
  map {x x'} a := (homEquiv (y.trans x) (y.trans x')).symm ⟨a.fst.iso, by
    apply ObjectProperty.hom_ext
    have h : (extendScalars f hf).map a.fst.iso.hom.hom ≫ x'.comparison.hom.hom =
        x.comparison.hom.hom :=
      ObjectProperty.hom_ext_iff.mp (map_hom_comp_comparison a)
    have hn := (extendScalarsComp f hf g hg
      (RingHom.comp_intertwines hf hg)).hom.naturality a.fst.iso.hom.hom
    simp only [Functor.comp_map] at hn
    simp only [ObjectProperty.FullSubcategory.comp_hom, comparison_trans_hom]
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
    rw [Category.assoc, ← Functor.map_comp_assoc, h]⟩
  map_id _ := CategoricalPullback.hom_ext
    (homEquiv_symm_apply_fst _) (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext
    (by simp only [homEquiv_symm_apply_fst, comp_fst]; rfl) (Subsingleton.elim _ _)

/-- The object part of composition is the composite of the model comparisons. -/
@[simp]
theorem transFunctor_obj (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (transFunctor y).obj x = y.trans x :=
  (rfl)

/-- Composition with a fixed model keeps the source isomorphism of each map. -/
@[simp]
theorem transFunctor_map_fst (y : ScalarExtensionModelOf g hg P)
    {x x' : ScalarExtensionModelOf f hf y.fst.of} (a : x ⟶ x') :
    ((transFunctor y).map a).fst = a.fst := by
  simp only [transFunctor, homEquiv_symm_apply_fst]
  rfl

/-- The left unit law for composing model comparisons. -/
theorem comparison_trans_self_hom (y : ScalarExtensionModelOf f hf M) :
    (y.trans (self y.fst.of)).comparison.hom.hom = y.comparison.hom.hom := by
  have hc := congrArg (fun t ↦ t.app y.fst.of.obj) (extendScalars_id_comp f hf)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    NatTrans.id_app] at hc
  have hunit := (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans hc)
  rw [comparison_trans_hom, comparison_self_hom]
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hunit).trans (Category.id_comp _))

/-- The right unit law for composing model comparisons. -/
theorem comparison_self_trans_hom (x : ScalarExtensionModelOf f hf M) :
    ((self M).trans x).comparison.hom.hom = x.comparison.hom.hom := by
  have hc := congrArg (fun t ↦ t.app x.fst.of.obj) (extendScalars_comp_id f hf)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    NatTrans.id_app] at hc
  have hunit := (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans hc)
  have hn := (extendScalarsId (σ := τ) rfl).hom.naturality x.comparison.hom.hom
  refine (comparison_trans_hom (self M) x).trans ?_
  rw [comparison_self_hom]
  exact (congrArg (_ ≫ ·) hn).trans ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) hunit).trans (Category.id_comp _)))

/-- Three successive model comparisons compose associatively. -/
theorem comparison_trans_assoc_hom {U : Type u} [CommRing U] {ω : U →+* U}
    {k : T →+* U} {hk : k.comp υ = ω.comp k} {Q : (isFiniteProjective ω).FullSubcategory}
    (z : ScalarExtensionModelOf k hk Q) (y : ScalarExtensionModelOf g hg z.fst.of)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (z.trans (y.trans x)).comparison.hom.hom =
      ((z.trans y).trans x).comparison.hom.hom := by
  have hc := congrArg (fun t ↦ t.app x.fst.of.obj) (extendScalars_assoc f g k hf hg hk)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id] at hc
  have hn := (extendScalarsComp g hg k hk (RingHom.comp_intertwines hg hk)).hom.naturality
    x.comparison.hom.hom
  simp only [Functor.comp_map] at hn
  -- Apply the composition formulas explicitly since their sources involve iterated models.
  refine (comparison_trans_hom z (y.trans x)).trans
    ((Eq.trans ?_ (comparison_trans_hom (z.trans y) x).symm))
  rw [comparison_trans_hom y x, comparison_trans_hom z y]
  -- Reduce the source projections of the intermediate composite models before rewriting.
  dsimp only [trans, mk]
  simp only [Functor.map_comp, Category.assoc]
  exact ((Category.assoc ..).symm.trans (congrArg (· ≫ _) hc)).trans (by
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc ..).symm.trans
      ((congrArg (· ≫ _) hn.symm).trans (Category.assoc ..))))

end Trans

end ScalarExtensionModelOf

section BaseChange

variable {R' S' : Type u} [CommRing R'] [CommRing S']
  {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f hf} {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {j : S →+* S'}
  {hi : i.comp σ = σ'.comp i} {hj : j.comp τ = τ'.comp j}

private theorem extendScalars_eq {k l : R →+* S'}
    (hk : k.comp σ = τ'.comp k) (hl : l.comp σ = τ'.comp l) (h : k = l) :
    extendScalars k hk = extendScalars l hl := by
  subst l
  rfl

/-- The two iterated scalar extensions of a finite projective module along a commuting square
are canonically isomorphic. -/
noncomputable def extendScalarsFiniteProjectiveSquareIso (hsq : f'.comp i = j.comp f) :
    extendScalarsFiniteProjective i hi ⋙ extendScalarsFiniteProjective f' hf' ≅
      extendScalarsFiniteProjective f hf ⋙ extendScalarsFiniteProjective j hj := by
  let c : extendScalars i hi ⋙ extendScalars f' hf' ≅
      extendScalars f hf ⋙ extendScalars j hj :=
    (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).symm ≪≫
      eqToIso (extendScalars_eq (RingHom.comp_intertwines hi hf')
        (RingHom.comp_intertwines hf hj) hsq) ≪≫
      extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)
  refine NatIso.ofComponents (fun N ↦ (isFiniteProjective τ').isoMk (c.app N.obj)) ?_
  intro N N' a
  exact ObjectProperty.hom_ext _ (c.hom.naturality a.hom)

namespace ScalarExtensionModel

/-- Base change of models along a commuting square of equivariant ring maps. The source,
target, and both components of every horizontal map are extended along the vertical maps. -/
-- Expose the source and target projections to type their comparison over the extended objects.
@[expose, simps! obj_fst obj_snd obj_iso map_fst map_snd]
noncomputable def baseChange (hsq : f'.comp i = j.comp f) :
    ScalarExtensionModel f hf ⥤ ScalarExtensionModel f' hf' := by
  let I := extendScalarsFiniteProjective i hi
  let J := extendScalarsFiniteProjective j hj
  let F' := extendScalarsFiniteProjective f' hf'
  let e := extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  refine (CatCommSqOver.toFunctorToCategoricalPullback F' (𝟭 _) _).obj
    ⟨π₁ _ _ ⋙ I, π₂ _ _ ⋙ J, NatIso.ofComponents (fun x ↦ e.app x.fst ≪≫ J.mapIso x.iso) ?_⟩
  intro x y a
  have hn := e.hom.naturality a.fst
  have hw : (extendScalarsFiniteProjective f hf).map a.fst ≫ y.iso.hom =
      x.iso.hom ≫ a.snd := a.w
  simp only [Functor.comp_map] at hn
  simp only [Functor.comp_map, π₁_map, π₂_map, Functor.id_map]
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
  have hm := (J.map_comp _ _).symm.trans ((congrArg J.map hw).trans (J.map_comp _ _))
  exact (congrArg (_ ≫ ·) hm).trans (Category.assoc ..).symm

end ScalarExtensionModel

end BaseChange

end TauCeti.FrobeniusModuleCat
