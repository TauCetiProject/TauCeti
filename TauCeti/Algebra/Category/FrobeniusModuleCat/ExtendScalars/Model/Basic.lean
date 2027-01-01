/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.PUnit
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

namespace ScalarExtensionModel

variable {f hf}

/-- A model with the given source, target, and scalar-extension comparison. -/
-- The source and target must compute to N and M to type the comparison of this model.
@[expose]
noncomputable def mk (N : (isFiniteProjective σ).FullSubcategory)
    (M : (isFiniteProjective τ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) : ScalarExtensionModel f hf :=
  ⟨N, M, e⟩

/-- The isomorphism identifying the scalar extension of the source with the target. -/
def comparison (x : ScalarExtensionModel f hf) :
    (extendScalarsFiniteProjective f hf).obj x.fst ≅ x.snd :=
  x.iso

/-- The comparison isomorphism is the underlying categorical pullback isomorphism. -/
theorem comparison_eq_iso (x : ScalarExtensionModel f hf) : x.comparison = x.iso :=
  (rfl)

/-- The source of a constructed model is the given source module. -/
@[simp]
theorem mk_fst (N : (isFiniteProjective σ).FullSubcategory)
    (M : (isFiniteProjective τ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    (mk N M e).fst = N :=
  (rfl)

/-- The target of a constructed model is the given target module. -/
@[simp]
theorem mk_snd (N : (isFiniteProjective σ).FullSubcategory)
    (M : (isFiniteProjective τ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    (mk N M e).snd = M :=
  (rfl)

/-- Constructing a model keeps the chosen comparison. -/
@[simp]
theorem comparison_mk (N : (isFiniteProjective σ).FullSubcategory)
    (M : (isFiniteProjective τ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    (mk N M e).comparison = e :=
  (rfl)

/-- The source and target components of a model morphism commute with the comparisons. -/
@[reassoc (attr := simp)]
theorem map_fst_comp_comparison {x y : ScalarExtensionModel f hf} (a : x ⟶ y) :
    (extendScalarsFiniteProjective f hf).map a.fst ≫ y.comparison.hom =
      x.comparison.hom ≫ a.snd :=
  a.w

/-- Construct a model morphism from a pair of maps commuting with the comparisons.
Use `CategoricalPullback.hom_ext` to compare morphisms by these components. -/
def homMk {x y : ScalarExtensionModel f hf} (a : x.fst ⟶ y.fst) (b : x.snd ⟶ y.snd)
    (w : (extendScalarsFiniteProjective f hf).map a ≫ y.comparison.hom =
      x.comparison.hom ≫ b) : x ⟶ y :=
  ⟨a, b, w⟩

/-- The source component of a model morphism constructed from a pair of maps. -/
@[simp]
theorem homMk_fst {x y : ScalarExtensionModel f hf} (a : x.fst ⟶ y.fst) (b : x.snd ⟶ y.snd)
    (w : (extendScalarsFiniteProjective f hf).map a ≫ y.comparison.hom =
      x.comparison.hom ≫ b) : (homMk a b w).fst = a :=
  (rfl)

/-- The target component of a model morphism constructed from a pair of maps. -/
@[simp]
theorem homMk_snd {x y : ScalarExtensionModel f hf} (a : x.fst ⟶ y.fst) (b : x.snd ⟶ y.snd)
    (w : (extendScalarsFiniteProjective f hf).map a ≫ y.comparison.hom =
      x.comparison.hom ≫ b) : (homMk a b w).snd = b :=
  (rfl)

end ScalarExtensionModel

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

/-- The source of a constructed model is the given module, viewed in the core. -/
@[simp]
theorem mk_fst (N : (isFiniteProjective σ).FullSubcategory)
    (e : (extendScalarsFiniteProjective f hf).obj N ≅ M) :
    (mk N e : ScalarExtensionModelOf f hf M).fst = Core.mk N :=
  (rfl)

/-- A finite projective module has a model if and only if it is in the essential image of scalar
extension. -/
theorem nonempty_iff :
    Nonempty (ScalarExtensionModelOf f hf M) ↔ (extendScalarsFiniteProjective f hf).essImage M :=
  ⟨fun ⟨x⟩ ↦ ⟨x.fst.of, ⟨x.comparison⟩⟩, fun ⟨N, ⟨e⟩⟩ ↦ ⟨mk N e⟩⟩

/-- Fixed-target models are determined by their source and comparison. -/
@[ext]
theorem ext {x y : ScalarExtensionModelOf f hf M}
    (hfst : x.fst = y.fst) (hcomparison : HEq x.comparison y.comparison) : x = y := by
  obtain ⟨N, ⟨⟨⟩⟩, e⟩ := x
  obtain ⟨N', ⟨⟨⟩⟩, e'⟩ := y
  dsimp only at hfst
  subst N'
  exact congrArg (fun e ↦ (⟨N, ⟨PUnit.unit⟩, e⟩ : ScalarExtensionModelOf f hf M))
    (Iso.ext (CoreHom.ext (eq_of_heq hcomparison)))

private theorem w_iff {x y : ScalarExtensionModelOf f hf M} (a : x.fst ⟶ y.fst)
    (b : x.snd ⟶ y.snd) :
    ((extendScalarsFiniteProjective f hf).core.map a ≫ y.iso.hom =
      x.iso.hom ≫ (Functor.fromPUnit (Core.mk M)).map b) ↔
      (extendScalarsFiniteProjective f hf).map a.iso.hom ≫ y.comparison.hom =
        x.comparison.hom := by
  rw [← (Core.inclusion _).map_injective.eq_iff]
  simp only [Core.inclusion_map, coreCategory_comp_iso, Iso.trans_hom, Functor.core_map_iso_hom,
    Functor.const_obj_map, coreCategory_id_iso, Iso.refl_hom, comparison]
  -- The terminal functor's target object is definitionally M, independently of x.snd.
  change (_ = x.comparison.hom ≫ 𝟙 M) ↔ (_ = x.comparison.hom)
  rw [Category.comp_id]

/-- A morphism of models lies over the identity of the target. -/
@[reassoc (attr := simp)]
theorem map_hom_comp_comparison {x y : ScalarExtensionModelOf f hf M} (a : x ⟶ y) :
    (extendScalarsFiniteProjective f hf).map a.fst.iso.hom ≫ y.comparison.hom =
      x.comparison.hom :=
  (w_iff a.fst a.snd).mp a.w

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
      w := (w_iff _ _).mpr e.property }
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The morphism equivalence reads off the source isomorphism. -/
@[simp]
theorem homEquiv_apply_coe {x y : ScalarExtensionModelOf f hf M} (a : x ⟶ y) :
    (x.homEquiv y a).val = a.fst.iso :=
  (rfl)

/-- The identity model morphism corresponds to the identity source isomorphism. -/
theorem homEquiv_id (x : ScalarExtensionModelOf f hf M) :
    (x.homEquiv x (𝟙 x)).val = Iso.refl x.fst.of := by
  simp only [homEquiv_apply_coe, CategoricalPullback.id_fst, coreCategory_id_iso]

/-- A composite model morphism corresponds to the composite of the source isomorphisms. -/
theorem homEquiv_comp {x y z : ScalarExtensionModelOf f hf M} (a : x ⟶ y) (b : y ⟶ z) :
    (x.homEquiv z (a ≫ b)).val = (x.homEquiv y a).val ≪≫ (y.homEquiv z b).val := by
  simp only [homEquiv_apply_coe, CategoricalPullback.comp_fst, coreCategory_comp_iso]

/-- The map defined by a compatible source isomorphism has that source component. -/
@[simp]
theorem homEquiv_symm_apply_fst {x y : ScalarExtensionModelOf f hf M}
    (a : {e : x.fst.of ≅ y.fst.of //
      (extendScalarsFiniteProjective f hf).map e.hom ≫ y.comparison.hom = x.comparison.hom}) :
    ((x.homEquiv y).symm a).fst = ⟨a.val⟩ :=
  (rfl)

/-- A module is a model of itself along the identity ring map. -/
-- The source computes to N so this model can serve as the right operand of comp.
@[expose]
noncomputable def id (N : (isFiniteProjective σ).FullSubcategory) :
    ScalarExtensionModelOf (σ := σ) (τ := σ) (RingHom.id R) rfl N :=
  mk N ((isFiniteProjective σ).isoMk ((extendScalarsId (σ := σ) rfl).app N.obj))

/-- The source of an identity model is the given module, viewed in the core. -/
@[simp]
theorem id_fst (N : (isFiniteProjective σ).FullSubcategory) : (id N).fst = Core.mk N := rfl

/-- The comparison of the identity model is the identity scalar-extension isomorphism. -/
@[simp]
theorem comparison_id_hom (N : (isFiniteProjective σ).FullSubcategory) :
    (id N).comparison.hom.hom = (extendScalarsId (σ := σ) rfl).hom.app N.obj := by
  simp only [id, comparison_mk, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  exact Iso.app_hom (extendScalarsId (σ := σ) rfl) N.obj

section Comp

variable {T : Type u} [CommRing T] {υ : T →+* T}
  {g : S →+* T} {hg : g.comp τ = υ.comp g}
  {P : (isFiniteProjective υ).FullSubcategory}

/-- Compose successive models by extending the first comparison and then applying the second.
The intermediate module is the source of the second model. -/
-- Expose the source of this model so that it can be used as the target of an earlier model.
@[expose]
noncomputable def comp (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    ScalarExtensionModelOf (g.comp f) (RingHom.comp_intertwines hf hg) P :=
  let e : (extendScalarsFiniteProjective (g.comp f) (RingHom.comp_intertwines hf hg)).obj
      x.fst.of ≅ (extendScalarsFiniteProjective g hg).obj
        ((extendScalarsFiniteProjective f hf).obj x.fst.of) :=
    (isFiniteProjective υ).isoMk
      ((extendScalarsComp f hf g hg (RingHom.comp_intertwines hf hg)).app x.fst.of.obj)
  mk x.fst.of (e ≪≫ (extendScalarsFiniteProjective g hg).mapIso x.comparison ≪≫ y.comparison)

/-- The source of a composite model is the source of the first comparison. -/
@[simp]
theorem comp_fst (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (y.comp x).fst = x.fst := rfl

/-- The composite comparison first uses the scalar-extension composition isomorphism. -/
@[simp]
theorem comparison_comp_hom (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (y.comp x).comparison.hom.hom =
      (extendScalarsComp f hf g hg (RingHom.comp_intertwines hf hg)).hom.app x.fst.of.obj ≫
        (extendScalars g hg).map x.comparison.hom.hom ≫ y.comparison.hom.hom := by
  simp only [comp, comparison_mk, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, extendScalarsFiniteProjective_map_hom]
  dsimp only [mk_fst]

/-- Composition with a fixed model transports maps by their source isomorphisms. -/
-- Expose the object map so the source projection of a mapped arrow has the original endpoints.
@[expose]
noncomputable def compFunctor (y : ScalarExtensionModelOf g hg P) :
    ScalarExtensionModelOf f hf y.fst.of ⥤
      ScalarExtensionModelOf (g.comp f) (RingHom.comp_intertwines hf hg) P where
  obj := y.comp
  map {x x'} a := (homEquiv (y.comp x) (y.comp x')).symm ⟨a.fst.iso, by
    apply ObjectProperty.hom_ext
    have h := ObjectProperty.hom_ext_iff.mp (map_hom_comp_comparison a)
    simp only [ObjectProperty.FullSubcategory.comp_hom, extendScalarsFiniteProjective_map_hom] at h
    have hn := (extendScalarsComp f hf g hg
      (RingHom.comp_intertwines hf hg)).hom.naturality a.fst.iso.hom.hom
    simp only [Functor.comp_map] at hn
    simp only [ObjectProperty.FullSubcategory.comp_hom, comparison_comp_hom,
      extendScalarsFiniteProjective_map_hom]
    dsimp only [comp_fst]
    rw [reassoc_of% hn, ← Functor.map_comp_assoc, h]⟩
  map_id _ := CategoricalPullback.hom_ext
    (homEquiv_symm_apply_fst _) (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext
    (by
      apply CoreHom.ext
      simp only [homEquiv_symm_apply_fst, CategoricalPullback.comp_fst, coreCategory_comp_iso]
      -- The composite models have the original sources, so these isomorphisms have the
      -- same endpoints by the definitional equality in comp_fst.
      rfl)
    (Subsingleton.elim _ _)

/-- The object part of composition is the composite of the model comparisons. -/
@[simp]
theorem compFunctor_obj (y : ScalarExtensionModelOf g hg P)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (compFunctor y).obj x = y.comp x :=
  (rfl)

/-- Composition with a fixed model keeps the source isomorphism of each map. -/
@[simp]
theorem compFunctor_map_fst (y : ScalarExtensionModelOf g hg P)
    {x x' : ScalarExtensionModelOf f hf y.fst.of} (a : x ⟶ x') :
    ((compFunctor y).map a).fst = a.fst := by
  -- The CoreHom constructor rebuilds a.fst from its only field, the source isomorphism.
  exact homEquiv_symm_apply_fst _

/-- Composing a model with the identity model of its source preserves the comparison. -/
theorem comparison_comp_id_hom (y : ScalarExtensionModelOf f hf M) :
    (y.comp (id y.fst.of)).comparison.hom.hom = y.comparison.hom.hom := by
  refine (comparison_comp_hom y (id y.fst.of)).trans ?_
  simp only [comparison_id_hom]
  exact extendScalars_id_comp_app_assoc f hf y.fst.of.obj y.comparison.hom.hom

/-- Composing the identity model of the target with a model preserves the comparison. -/
theorem comparison_id_comp_hom (x : ScalarExtensionModelOf f hf M) :
    ((id M).comp x).comparison.hom.hom = x.comparison.hom.hom := by
  have hn := (extendScalarsId (σ := τ) rfl).hom.naturality x.comparison.hom.hom
  simp only [Functor.id_map] at hn
  refine (comparison_comp_hom (id M) x).trans ?_
  simp only [comparison_id_hom]
  dsimp only [id_fst, Functor.comp_obj, Functor.id_obj]
  rw [hn]
  exact extendScalars_comp_id_app_assoc f hf x.fst.of.obj x.comparison.hom.hom

/-- Three successive model comparisons compose associatively. -/
theorem comparison_comp_assoc_hom {U : Type u} [CommRing U] {ω : U →+* U}
    {k : T →+* U} {hk : k.comp υ = ω.comp k} {Q : (isFiniteProjective ω).FullSubcategory}
    (z : ScalarExtensionModelOf k hk Q) (y : ScalarExtensionModelOf g hg z.fst.of)
    (x : ScalarExtensionModelOf f hf y.fst.of) :
    (z.comp (y.comp x)).comparison.hom.hom =
      ((z.comp y).comp x).comparison.hom.hom := by
  have hn := (extendScalarsComp g hg k hk (RingHom.comp_intertwines hg hk)).hom.naturality
    (X := (extendScalars f hf).obj x.fst.of.obj) x.comparison.hom.hom
  simp only [Functor.comp_map] at hn
  refine (comparison_comp_hom z (y.comp x)).trans
    (Eq.trans ?_ (comparison_comp_hom (z.comp y) x).symm)
  dsimp only [comp_fst]
  simp only [comparison_comp_hom, Functor.map_comp, Category.assoc]
  rw [extendScalars_assoc_app_assoc, ← reassoc_of% hn]

end Comp

end ScalarExtensionModelOf

section BaseChange

variable {R' S' : Type u} [CommRing R'] [CommRing S']
  {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f hf} {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {j : S →+* S'}
  {hi : i.comp σ = σ'.comp i} {hj : j.comp τ = τ'.comp j}

namespace ScalarExtensionModel

/-- The two extended projections agree via the base-change square and the model comparison. -/
noncomputable def baseChangeComparison (hsq : f'.comp i = j.comp f) :
    (π₁ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective i hi) ⋙
        extendScalarsFiniteProjective f' hf' ≅
      (π₂ (extendScalarsFiniteProjective f hf) (𝟭 _) ⋙ extendScalarsFiniteProjective j hj) ⋙
        𝟭 _ := by
  let I := extendScalarsFiniteProjective i hi
  let J := extendScalarsFiniteProjective j hj
  let F' := extendScalarsFiniteProjective f' hf'
  let e := extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
  refine NatIso.ofComponents (fun x ↦ e.app x.fst ≪≫ J.mapIso x.iso) ?_
  intro x y a
  -- The naturality square uses the pullback projections on both objects and morphisms.
  change F'.map (I.map a.fst) ≫ (e.app y.fst ≪≫ J.mapIso y.iso).hom =
    (e.app x.fst ≪≫ J.mapIso x.iso).hom ≫ J.map a.snd
  have hn := e.hom.naturality a.fst
  simp only [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hn, ← J.map_comp, a.w, Functor.id_map, J.map_comp]

/-- Base change of models along a commuting square of equivariant ring maps. The source,
target, and both components of every horizontal map are extended along the vertical maps. -/
-- Expose the source and target projections to type their comparison over the extended objects.
@[expose, simps! obj_fst obj_snd map_fst map_snd]
noncomputable def baseChange (hsq : f'.comp i = j.comp f) :
    ScalarExtensionModel f hf ⥤ ScalarExtensionModel f' hf' :=
  (CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    ⟨π₁ _ _ ⋙ extendScalarsFiniteProjective i hi, π₂ _ _ ⋙ extendScalarsFiniteProjective j hj,
      baseChangeComparison (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq⟩

/-- The base-changed comparison is the square isomorphism followed by the extended comparison. -/
@[simp]
theorem baseChange_obj_comparison (hsq : f'.comp i = j.comp f) (x : ScalarExtensionModel f hf) :
    ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj x).comparison =
      (extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf')
        (hi := hi) (hj := hj) hsq).app x.fst ≪≫
        (extendScalarsFiniteProjective j hj).mapIso x.comparison :=
  (rfl)

/-- Forgetting projectivity identifies the model comparison with the scalar extension square. -/
theorem baseChange_comparison_mapIso (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    (isFiniteProjective τ').ι.mapIso
      ((baseChange (hf' := hf') (hi := hi) (hj := hj) hsq).obj x).comparison =
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).app x.fst.obj ≪≫
        (extendScalars j hj).mapIso ((isFiniteProjective τ).ι.mapIso x.comparison) := by
  rw [baseChange_obj_comparison]
  -- Use the endpoints of the composite so the forgetful functor's map lemmas can match.
  change (isFiniteProjective τ').ι.mapIso
      ((extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf')
        (hi := hi) (hj := hj) hsq).app x.fst ≪≫
        (extendScalarsFiniteProjective j hj).mapIso x.comparison) = _
  apply Iso.ext
  simp only [Functor.mapIso_hom, ObjectProperty.ι_map, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, extendScalarsFiniteProjective_map_hom, Iso.app_hom]
  rw [extendScalarsFiniteProjectiveSquareIso_hom_app_hom, extendScalarsSquareIso_hom_app]

@[simp] theorem baseChangeComparison_hom_app (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    (baseChangeComparison (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app x =
      (extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf')
        (hi := hi) (hj := hj) hsq).hom.app x.fst ≫
        (extendScalarsFiniteProjective j hj).map x.comparison.hom := by
  rw [← Iso.app_hom]
  -- Under the categorical pullback lift, the comparison at x is the lifted object’s iso.
  exact congrArg Iso.hom (baseChange_obj_comparison (hf' := hf') (hi := hi) (hj := hj) hsq x)

/-- Inverting the base-change comparison reverses the order of its two inverse maps. -/
@[simp] theorem baseChangeComparison_inv_app (hsq : f'.comp i = j.comp f)
    (x : ScalarExtensionModel f hf) :
    (baseChangeComparison (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app x =
      (extendScalarsFiniteProjective j hj).map x.comparison.inv ≫
        (extendScalarsFiniteProjectiveSquareIso (hf := hf) (hf' := hf')
          (hi := hi) (hj := hj) hsq).inv.app x.fst := by
  rw [← Iso.app_inv]
  -- The lifted object's comparison is the natural isomorphism evaluated at `x`.
  exact congrArg Iso.inv (baseChange_obj_comparison (hf' := hf') (hi := hi) (hj := hj) hsq x)

theorem baseChange_comp_π₁ (hsq : f'.comp i = j.comp f) :
    baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₁ _ _ =
      π₁ _ _ ⋙ extendScalarsFiniteProjective i hi := (rfl)

theorem baseChange_comp_π₂ (hsq : f'.comp i = j.comp f) :
    baseChange (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq ⋙ π₂ _ _ =
      π₂ _ _ ⋙ extendScalarsFiniteProjective j hj := (rfl)

end ScalarExtensionModel

end BaseChange

end TauCeti.FrobeniusModuleCat
