/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Proper
public import TauCeti.AlgebraicGeometry.MarkedModel.Basic
public import TauCeti.AlgebraicGeometry.MarkedModel.DVR
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Base change, localization, and local properness for marked models

Let `S` be an irreducible scheme with function field `K = K(S)` and let `C` be a scheme over
`Spec K`. Given a dominant morphism `g : S' ⟶ S` of irreducible schemes and a Cartesian square
`C' ≅ C ×_{Spec K} Spec K(S')`, or in particular the canonical pullback
`C' = C ×_{Spec K} Spec K(S')`, pulling back a marked model `M` of `C` over `S` along `g` yields
a marked model `TauCeti.MarkedModel.baseChangeOfIsPullback` of `C'` over `S'`. This operation
is functorial in `M` (`TauCeti.MarkedModel.baseChangeOfIsPullbackFunctor`), satisfies identity
and composition coherence, preserves properness, separatedness, and smoothness, and has flat
base-change projection `TauCeti.MarkedModel.baseChangeOfIsPullbackFst` whenever `g` is flat
(`TauCeti.MarkedModel.flat_baseChangeOfIsPullbackFst`).

When `g` induces an isomorphism on function fields (`TauCeti.MarkedModel.baseChangeOfIsIso`), the
generic scheme `C` itself is preserved, with its marking transported along `Spec g^*`. This
covers:

* restriction of the base to a nonempty open subscheme (`TauCeti.MarkedModel.restrict`), and
* localization at a point `s : S` (`TauCeti.MarkedModel.localize`).

At any point `s` of an integral scheme `S` whose stalk `𝒪_{S,s}` is a discrete valuation ring (for
example a codimension-one point of a Dedekind base), localizing a marked model recovers a
`TauCeti.Model` over `𝒪_{S,s}` (`TauCeti.MarkedModel.localizeToModel`). Over affine integral bases,
dominant base change compares with chosen fraction fields (`TauCeti.MarkedModel.baseChangeSpec`).

A marked model over `S` is proper if and only if its localizations at all points of `S` are proper
(`TauCeti.MarkedModel.isProper_iff_forall_localize`). Whenever every point of `S` specializes to a
closed point (`TauCeti.MarkedModel.isProper_iff_forall_isClosed_localize_of_forall_specializes`) —
for example over a quasi-compact base (`TauCeti.MarkedModel.isProper_iff_forall_isClosed_localize`),
or over an irreducible base of dimension at most one such as any Dedekind scheme
(`TauCeti.MarkedModel.isProper_iff_forall_isClosed_localize_of_topologicalKrullDim_le_one`) — it
suffices to check properness at the closed points. Over a field base, properness of a marked model
is equivalent to properness of the generic scheme over the base field
(`TauCeti.MarkedModel.isProper_iff_isProper_toK`).

## References

* The Stacks Project, Lemma 32.13.1 (tag 081F, spreading properness from localizations).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §10.1.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry

namespace TauCeti.MarkedModel

universe u

/-! ### Dominant base change -/

section BaseChangeOfIsPullback

variable {S S' : Scheme.{u}} [IrreducibleSpace S] [IrreducibleSpace S']
  {C C' : Scheme.{u}} {toK : C ⟶ Spec S.functionField} {toK' : C' ⟶ Spec S'.functionField}

/-- The pullback of a marked model `M` along a dominant morphism `g : S' ⟶ S` of irreducible
schemes, equipped with a Cartesian identification `C' ≅ C ×_{Spec K(S)} Spec K(S')`. -/
def baseChangeOfIsPullback (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    MarkedModel S' C' toK' where
  total := pullback M.toBase g
  toBase := pullback.snd M.toBase g
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance
  quasiCompact := inferInstance
  quasiSeparated := inferInstance
  genericι := pullback.lift (c' ≫ M.genericι) (toK' ≫ S'.fromSpecStalk (genericPoint S')) (by
    rw [Category.assoc, M.genericι_toBase, ← Category.assoc, H.w, Category.assoc, Category.assoc,
      g.SpecMap_functionFieldMap_fromSpecStalk])
  isPullback := IsPullback.of_right
    (by
      rw [pullback.lift_fst, ← g.SpecMap_functionFieldMap_fromSpecStalk]
      exact H.paste_horiz M.isPullback)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

/-- The canonical projection from the total space of a base-changed marked model to the total space
of the original model. -/
def baseChangeOfIsPullbackFst (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    (M.baseChangeOfIsPullback g H).total ⟶ M.total :=
  pullback.fst M.toBase g

/-- The base-changed marked model sits in a Cartesian square over the original model. -/
theorem baseChangeOfIsPullback_isPullback (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    IsPullback (M.baseChangeOfIsPullbackFst g H) (M.baseChangeOfIsPullback g H).toBase
      M.toBase g := by
  unfold baseChangeOfIsPullback baseChangeOfIsPullbackFst
  exact IsPullback.of_hasPullback M.toBase g

/-- The base-change square commutes with the structure morphisms to the bases. -/
@[reassoc (attr := simp)]
lemma baseChangeOfIsPullback_fst_toBase (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    M.baseChangeOfIsPullbackFst g H ≫ M.toBase = (M.baseChangeOfIsPullback g H).toBase ≫ g :=
  (M.baseChangeOfIsPullback_isPullback g H).w

/-- The projection of a base-changed marked model restricts to `c'` on the marked generic
fibres. -/
@[reassoc (attr := simp)]
lemma baseChangeOfIsPullback_genericι_fst (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    (M.baseChangeOfIsPullback g H).genericι ≫ M.baseChangeOfIsPullbackFst g H =
      c' ≫ M.genericι := by
  unfold baseChangeOfIsPullback baseChangeOfIsPullbackFst
  exact pullback.lift_fst _ _ _

/-- Properness of the base-changed marked model is properness of the pulled-back structure
morphism. -/
lemma isProper_baseChangeOfIsPullback_iff (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    (M.baseChangeOfIsPullback g H).IsProper ↔
      _root_.AlgebraicGeometry.IsProper (pullback.snd M.toBase g) := by
  unfold IsProper baseChangeOfIsPullback
  rfl

/-- Dominant base change preserves properness of marked models. -/
instance isProper_baseChangeOfIsPullback (M : MarkedModel S C toK) [M.IsProper] (g : S' ⟶ S)
    [IsDominant g] {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    (M.baseChangeOfIsPullback g H).IsProper := by
  rw [isProper_baseChangeOfIsPullback_iff]
  infer_instance

/-- Dominant base change preserves separatedness of marked models. -/
instance isSeparated_baseChangeOfIsPullback (M : MarkedModel S C toK) [IsSeparated M.toBase]
    (g : S' ⟶ S) [IsDominant g] {c' : C' ⟶ C}
    (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    IsSeparated (M.baseChangeOfIsPullback g H).toBase := by
  rw [← (M.baseChangeOfIsPullback_isPullback g H).isoPullback_hom_snd]
  infer_instance

/-- Dominant base change preserves smoothness of marked models. -/
instance smooth_baseChangeOfIsPullback (M : MarkedModel S C toK) [Smooth M.toBase]
    (g : S' ⟶ S) [IsDominant g] {c' : C' ⟶ C}
    (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    Smooth (M.baseChangeOfIsPullback g H).toBase := by
  rw [← (M.baseChangeOfIsPullback_isPullback g H).isoPullback_hom_snd]
  infer_instance

/-- Base change along a flat dominant morphism has flat projection on total spaces. -/
instance flat_baseChangeOfIsPullbackFst (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g]
    [Flat g] {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    Flat (M.baseChangeOfIsPullbackFst g H) := by
  rw [← (M.baseChangeOfIsPullback_isPullback g H).isoPullback_hom_fst]
  infer_instance

/-- Dominant base change as a functor on categories of marked models. -/
-- The body is exposed so that its objects compute to `TauCeti.MarkedModel.baseChangeOfIsPullback`.
@[expose] def baseChangeOfIsPullbackFunctor (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap)) :
    MarkedModel S C toK ⥤ MarkedModel S' C' toK' where
  obj M := M.baseChangeOfIsPullback g H
  map {M N} f :=
    { hom := (N.baseChangeOfIsPullback_isPullback g H).lift
        (M.baseChangeOfIsPullbackFst g H ≫ f.hom) (M.baseChangeOfIsPullback g H).toBase
        (by simp)
      overBase := (N.baseChangeOfIsPullback_isPullback g H).lift_snd _ _ _
      genericι_hom := by
        apply (N.baseChangeOfIsPullback_isPullback g H).hom_ext
        · simp [Category.assoc]
        · simp }
  map_id M := by
    apply hom_ext
    apply (M.baseChangeOfIsPullback_isPullback g H).hom_ext <;> simp
  map_comp {M N P} f g' := by
    apply hom_ext
    apply (P.baseChangeOfIsPullback_isPullback g H).hom_ext <;> simp

/-- `baseChangeOfIsPullbackFunctor` acts on objects by `baseChangeOfIsPullback`. -/
@[simp]
lemma baseChangeOfIsPullbackFunctor_obj (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap))
    (M : MarkedModel S C toK) :
    (baseChangeOfIsPullbackFunctor g H).obj M = M.baseChangeOfIsPullback g H :=
  (rfl)

/-- The action of `baseChangeOfIsPullbackFunctor` on morphisms commutes with the base-change
projections. -/
@[simp, reassoc]
lemma baseChangeOfIsPullbackFunctor_map_fst (g : S' ⟶ S) [IsDominant g]
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map g.functionFieldMap))
    {M N : MarkedModel S C toK} (f : M ⟶ N) :
    ((baseChangeOfIsPullbackFunctor g H).map f).hom ≫ N.baseChangeOfIsPullbackFst g H =
      M.baseChangeOfIsPullbackFst g H ≫ f.hom := by
  unfold baseChangeOfIsPullbackFunctor
  exact (N.baseChangeOfIsPullback_isPullback g H).lift_fst _ _ _

end BaseChangeOfIsPullback

section Id

variable {S C : Scheme.{u}} [IrreducibleSpace S] {toK : C ⟶ Spec S.functionField}

/-- Base change along the identity morphism is canonically isomorphic to the original marked
model, via the base-change projection. -/
def baseChangeOfIsPullbackIdIso (M : MarkedModel S C toK)
    (H : IsPullback (𝟙 C) toK toK (Spec.map (Scheme.Hom.functionFieldMap (𝟙 S)))) :
    M.baseChangeOfIsPullback (𝟙 S) H ≅ M :=
  have : IsIso (M.baseChangeOfIsPullbackFst (𝟙 S) H) :=
    (M.baseChangeOfIsPullback_isPullback (𝟙 S) H).isIso_fst_of_isIso
  isoMk (asIso (M.baseChangeOfIsPullbackFst (𝟙 S) H)) (by simp) (by simp)

/-- The identity base-change isomorphism is given on total spaces by `baseChangeOfIsPullbackFst`. -/
@[simp]
lemma baseChangeOfIsPullbackIdIso_hom_hom (M : MarkedModel S C toK)
    (H : IsPullback (𝟙 C) toK toK (Spec.map (Scheme.Hom.functionFieldMap (𝟙 S)))) :
    (M.baseChangeOfIsPullbackIdIso H).hom.hom = M.baseChangeOfIsPullbackFst (𝟙 S) H := by
  simp [baseChangeOfIsPullbackIdIso]

/-- Base change along the identity morphism is naturally isomorphic to the identity functor. -/
def baseChangeOfIsPullbackIdNatIso
    (H : IsPullback (𝟙 C) toK toK (Spec.map (Scheme.Hom.functionFieldMap (𝟙 S)))) :
    baseChangeOfIsPullbackFunctor (toK := toK) (toK' := toK) (𝟙 S) H ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ M.baseChangeOfIsPullbackIdIso H) fun f ↦ by
    apply hom_ext
    simp
    rfl

end Id

section Comp

variable {S S' S'' C C' C'' : Scheme.{u}}
  [IrreducibleSpace S] [IrreducibleSpace S'] [IrreducibleSpace S'']
  {toK : C ⟶ Spec S.functionField} {toK' : C' ⟶ Spec S'.functionField}
  {toK'' : C'' ⟶ Spec S''.functionField}

/-- Iterated dominant base change agrees with base change along the composite morphism. -/
def baseChangeOfIsPullbackCompIso (M : MarkedModel S C toK)
    (g₁ : S'' ⟶ S') (g₂ : S' ⟶ S) [IsDominant g₁] [IsDominant g₂]
    {c' : C' ⟶ C} {c'' : C'' ⟶ C'}
    (H₂ : IsPullback c' toK' toK (Spec.map g₂.functionFieldMap))
    (H₁ : IsPullback c'' toK'' toK' (Spec.map g₁.functionFieldMap))
    (H₁₂ : IsPullback (c'' ≫ c') toK'' toK (Spec.map (g₁ ≫ g₂).functionFieldMap)) :
    (M.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullback g₁ H₁ ≅
      M.baseChangeOfIsPullback (g₁ ≫ g₂) H₁₂ :=
  let Hpaste :=
    ((M.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullback_isPullback g₁ H₁).paste_horiz
      (M.baseChangeOfIsPullback_isPullback g₂ H₂)
  isoMk (Hpaste.isoIsPullback _ _ (M.baseChangeOfIsPullback_isPullback (g₁ ≫ g₂) H₁₂))
    (by simp)
    (by
      apply (M.baseChangeOfIsPullback_isPullback (g₁ ≫ g₂) H₁₂).hom_ext
      · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst]
        simp [Category.assoc]
      · simp)

/-- The composition isomorphism commutes with the base-change projections. -/
@[reassoc (attr := simp)]
lemma baseChangeOfIsPullbackCompIso_hom_fst (M : MarkedModel S C toK)
    (g₁ : S'' ⟶ S') (g₂ : S' ⟶ S) [IsDominant g₁] [IsDominant g₂]
    {c' : C' ⟶ C} {c'' : C'' ⟶ C'}
    (H₂ : IsPullback c' toK' toK (Spec.map g₂.functionFieldMap))
    (H₁ : IsPullback c'' toK'' toK' (Spec.map g₁.functionFieldMap))
    (H₁₂ : IsPullback (c'' ≫ c') toK'' toK (Spec.map (g₁ ≫ g₂).functionFieldMap)) :
    (M.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂).hom.hom ≫
        M.baseChangeOfIsPullbackFst (g₁ ≫ g₂) H₁₂ =
      (M.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullbackFst g₁ H₁ ≫
        M.baseChangeOfIsPullbackFst g₂ H₂ := by
  simp [baseChangeOfIsPullbackCompIso]

private lemma baseChangeOfIsPullbackCompIso_naturality
    (g₁ : S'' ⟶ S') (g₂ : S' ⟶ S) [IsDominant g₁] [IsDominant g₂]
    {c' : C' ⟶ C} {c'' : C'' ⟶ C'}
    (H₂ : IsPullback c' toK' toK (Spec.map g₂.functionFieldMap))
    (H₁ : IsPullback c'' toK'' toK' (Spec.map g₁.functionFieldMap))
    (H₁₂ : IsPullback (c'' ≫ c') toK'' toK (Spec.map (g₁ ≫ g₂).functionFieldMap))
    {M N : MarkedModel S C toK} (f : M ⟶ N) :
    ((baseChangeOfIsPullbackFunctor g₁ H₁).map
          ((baseChangeOfIsPullbackFunctor g₂ H₂).map f) ≫
        (N.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂).hom) =
      ((M.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂).hom ≫
        (baseChangeOfIsPullbackFunctor (g₁ ≫ g₂) H₁₂).map f) := by
  let f₂ : M.baseChangeOfIsPullback g₂ H₂ ⟶ N.baseChangeOfIsPullback g₂ H₂ :=
    (baseChangeOfIsPullbackFunctor g₂ H₂).map f
  let f₁₂ : (M.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullback g₁ H₁ ⟶
      (N.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullback g₁ H₁ :=
    (baseChangeOfIsPullbackFunctor g₁ H₁).map f₂
  let fcomp : M.baseChangeOfIsPullback (g₁ ≫ g₂) H₁₂ ⟶
      N.baseChangeOfIsPullback (g₁ ≫ g₂) H₁₂ :=
    (baseChangeOfIsPullbackFunctor (g₁ ≫ g₂) H₁₂).map f
  have h₁ :
      f₁₂.hom ≫ (N.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullbackFst g₁ H₁ =
        (M.baseChangeOfIsPullback g₂ H₂).baseChangeOfIsPullbackFst g₁ H₁ ≫ f₂.hom :=
    baseChangeOfIsPullbackFunctor_map_fst g₁ H₁ f₂
  have h₂ :
      f₂.hom ≫ N.baseChangeOfIsPullbackFst g₂ H₂ = M.baseChangeOfIsPullbackFst g₂ H₂ ≫ f.hom :=
    baseChangeOfIsPullbackFunctor_map_fst g₂ H₂ f
  have h₁₂ :
      fcomp.hom ≫ N.baseChangeOfIsPullbackFst (g₁ ≫ g₂) H₁₂ =
        M.baseChangeOfIsPullbackFst (g₁ ≫ g₂) H₁₂ ≫ f.hom :=
    baseChangeOfIsPullbackFunctor_map_fst (g₁ ≫ g₂) H₁₂ f
  change f₁₂ ≫ (N.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂).hom =
    (M.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂).hom ≫ fcomp
  apply hom_ext
  rw [comp_hom, comp_hom]
  apply (N.baseChangeOfIsPullback_isPullback (g₁ ≫ g₂) H₁₂).hom_ext
  · rw [Category.assoc, baseChangeOfIsPullbackCompIso_hom_fst, reassoc_of% h₁, h₂,
      Category.assoc, h₁₂, baseChangeOfIsPullbackCompIso_hom_fst_assoc]
  · simp [Category.assoc, f₁₂.overBase, fcomp.overBase]

/-- Functoriality of dominant base change with respect to composition of base morphisms. -/
def baseChangeOfIsPullbackCompNatIso
    (g₁ : S'' ⟶ S') (g₂ : S' ⟶ S) [IsDominant g₁] [IsDominant g₂]
    {c' : C' ⟶ C} {c'' : C'' ⟶ C'}
    (H₂ : IsPullback c' toK' toK (Spec.map g₂.functionFieldMap))
    (H₁ : IsPullback c'' toK'' toK' (Spec.map g₁.functionFieldMap))
    (H₁₂ : IsPullback (c'' ≫ c') toK'' toK (Spec.map (g₁ ≫ g₂).functionFieldMap)) :
    baseChangeOfIsPullbackFunctor g₂ H₂ ⋙ baseChangeOfIsPullbackFunctor g₁ H₁ ≅
      baseChangeOfIsPullbackFunctor (g₁ ≫ g₂) H₁₂ :=
  NatIso.ofComponents (fun M ↦ M.baseChangeOfIsPullbackCompIso g₁ g₂ H₂ H₁ H₁₂)
    (fun f ↦ baseChangeOfIsPullbackCompIso_naturality g₁ g₂ H₂ H₁ H₁₂ f)

end Comp

/-! ### Canonical and fixed-generic-fibre base change -/

section CanonicalBaseChange

variable {S S' : Scheme.{u}} [IrreducibleSpace S] [IrreducibleSpace S']
  {C : Scheme.{u}} {toK : C ⟶ Spec S.functionField}

/-- The canonical dominant base change of a marked model `M` along `g : S' ⟶ S`, using the
pullback `C ×_{Spec K(S)} Spec K(S')` as the new generic scheme. -/
abbrev baseChange (M : MarkedModel S C toK) (g : S' ⟶ S) [IsDominant g] :
    MarkedModel S' (pullback toK (Spec.map g.functionFieldMap)) (pullback.snd _ _) :=
  M.baseChangeOfIsPullback g (IsPullback.of_hasPullback toK (Spec.map g.functionFieldMap))

/-- The canonical dominant base-change functor on marked models. -/
abbrev baseChangeFunctor (g : S' ⟶ S) [IsDominant g] :
    MarkedModel S C toK ⥤
      MarkedModel S' (pullback toK (Spec.map g.functionFieldMap)) (pullback.snd _ _) :=
  baseChangeOfIsPullbackFunctor g (IsPullback.of_hasPullback toK (Spec.map g.functionFieldMap))

/-- The pullback square for base change along a morphism inducing an isomorphism on generic
stalks, keeping the generic scheme `C` fixed. -/
lemma isPullback_of_isIso_functionFieldMap (toK : C ⟶ Spec S.functionField)
    (g : S' ⟶ S) [IsDominant g] [IsIso g.functionFieldMap] :
    IsPullback (𝟙 C) (toK ≫ inv (Spec.map g.functionFieldMap)) toK (Spec.map g.functionFieldMap) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Base change of a marked model along a dominant morphism inducing an isomorphism on generic
stalks, preserving the generic scheme `C`. -/
abbrev baseChangeOfIsIso (M : MarkedModel S C toK) (g : S' ⟶ S)
    [IsDominant g] [IsIso g.functionFieldMap] :
    MarkedModel S' C (toK ≫ inv (Spec.map g.functionFieldMap)) :=
  M.baseChangeOfIsPullback g (isPullback_of_isIso_functionFieldMap toK g)

/-- Functoriality of base change along a dominant morphism inducing an isomorphism on generic
stalks. -/
abbrev baseChangeOfIsIsoFunctor (g : S' ⟶ S) [IsDominant g] [IsIso g.functionFieldMap] :
    MarkedModel S C toK ⥤ MarkedModel S' C (toK ≫ inv (Spec.map g.functionFieldMap)) :=
  baseChangeOfIsPullbackFunctor g (isPullback_of_isIso_functionFieldMap toK g)

end CanonicalBaseChange

/-! ### Restriction to open bases -/

section Restrict

variable {S : Scheme.{u}} [IrreducibleSpace S] {C : Scheme.{u}}
  {toK : C ⟶ Spec S.functionField}

/-- Restriction of a marked model to a nonempty open subscheme of the base. -/
abbrev restrict (M : MarkedModel S C toK) (U : S.Opens) [Nonempty U] :
    MarkedModel U.toScheme C (toK ≫ inv (Spec.map U.ι.functionFieldMap)) :=
  M.baseChangeOfIsIso U.ι

/-- Restriction of marked models to a nonempty open subscheme of the base, as a functor. -/
abbrev restrictFunctor (U : S.Opens) [Nonempty U] :
    MarkedModel S C toK ⥤
      MarkedModel U.toScheme C (toK ≫ inv (Spec.map U.ι.functionFieldMap)) :=
  baseChangeOfIsIsoFunctor U.ι

/-- Restriction to an open subscheme is proper if and only if the restricted structure morphism
`M.toBase ∣_ U` is proper. -/
theorem isProper_restrict_iff (M : MarkedModel S C toK) (U : S.Opens) [Nonempty U] :
    (M.restrict U).IsProper ↔ _root_.AlgebraicGeometry.IsProper (M.toBase ∣_ U) := by
  have H := M.baseChangeOfIsPullback_isPullback U.ι (isPullback_of_isIso_functionFieldMap toK U.ι)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h
    rw [← (isPullback_morphismRestrict M.toBase U).flip.isoIsPullback_hom_snd _ _ H]
    infer_instance
  · have := h
    change _root_.AlgebraicGeometry.IsProper (M.restrict U).toBase
    rw [← (isPullback_morphismRestrict M.toBase U).flip.isoIsPullback_inv_snd _ _ H]
    infer_instance

/-- A marked model is proper if and only if its restrictions to an open cover by nonempty opens
are proper. -/
theorem isProper_iff_forall_restrict (M : MarkedModel S C toK) {ι : Type*} (U : ι → S.Opens)
    [∀ i, Nonempty (U i)] (hU : iSup U = ⊤) :
    M.IsProper ↔ ∀ i, (M.restrict (U i)).IsProper := by
  simp_rw [isProper_restrict_iff]
  exact IsZariskiLocalAtTarget.iff_of_iSup_eq_top U hU

end Restrict

/-! ### Localization and the local properness criterion -/

section Localize

variable {S : Scheme.{u}} [IrreducibleSpace S] {C : Scheme.{u}}
  {toK : C ⟶ Spec S.functionField}

/-- Localization of a marked model at a point `s` of the base, yielding a marked model over
`Spec 𝒪_{S,s}`. -/
abbrev localize (M : MarkedModel S C toK) (s : S) :
    MarkedModel (Spec (S.presheaf.stalk s)) C
      (toK ≫ inv (Spec.map (S.fromSpecStalk s).functionFieldMap)) :=
  M.baseChangeOfIsIso (S.fromSpecStalk s)

/-- Localization of marked models at a point of the base, as a functor. -/
abbrev localizeFunctor (s : S) :
    MarkedModel S C toK ⥤
      MarkedModel (Spec (S.presheaf.stalk s)) C
        (toK ≫ inv (Spec.map (S.fromSpecStalk s).functionFieldMap)) :=
  baseChangeOfIsIsoFunctor (S.fromSpecStalk s)

/-- Properness of a localized marked model is properness of the pulled-back structure morphism to
`Spec 𝒪_{S,s}`. -/
lemma isProper_localize_iff (M : MarkedModel S C toK) (s : S) :
    (M.localize s).IsProper ↔
      _root_.AlgebraicGeometry.IsProper (pullback.snd M.toBase (S.fromSpecStalk s)) :=
  isProper_baseChangeOfIsPullback_iff M (S.fromSpecStalk s) _

/-- **Local properness criterion for marked models.** A marked model is proper if and only if
its localization at every point of the base is proper. -/
theorem isProper_iff_forall_localize (M : MarkedModel S C toK) :
    M.IsProper ↔ ∀ s : S, (M.localize s).IsProper :=
  Scheme.Hom.isProper_iff_forall_fromSpecStalk M.toBase

/-- **Local properness criterion at closed points.** If every point of the irreducible base `S`
specializes to a closed point, then a marked model over `S` is proper if and only if its
localization at every closed point is proper. -/
theorem isProper_iff_forall_isClosed_localize_of_forall_specializes (M : MarkedModel S C toK)
    (hclosed : ∀ x : S, ∃ s : S, x ⤳ s ∧ IsClosed ({s} : Set S)) :
    M.IsProper ↔ ∀ s : S, IsClosed ({s} : Set S) → (M.localize s).IsProper :=
  Scheme.Hom.isProper_iff_forall_isClosed_fromSpecStalk_of_forall_specializes M.toBase hclosed

/-- **Local properness criterion at closed points over a quasi-compact base.** Over a quasi-compact
irreducible base, a marked model is proper if and only if its localization at every closed point is
proper. -/
theorem isProper_iff_forall_isClosed_localize [CompactSpace S] (M : MarkedModel S C toK) :
    M.IsProper ↔ ∀ s : S, IsClosed ({s} : Set S) → (M.localize s).IsProper :=
  Scheme.Hom.isProper_iff_forall_isClosed_fromSpecStalk M.toBase

/-- **Local properness criterion at closed points over a base of dimension at most one.** Over an
irreducible base `S` with `topologicalKrullDim S ≤ 1` (for example any Dedekind scheme, not
necessarily quasi-compact), a marked model is proper if and only if its localization at every
closed point is proper. -/
theorem isProper_iff_forall_isClosed_localize_of_topologicalKrullDim_le_one
    (M : MarkedModel S C toK) (hS : topologicalKrullDim S ≤ 1) :
    M.IsProper ↔ ∀ s : S, IsClosed ({s} : Set S) → (M.localize s).IsProper := by
  refine M.isProper_iff_forall_isClosed_localize_of_forall_specializes fun x ↦ ?_
  by_cases hx : x = genericPoint S
  · by_cases hsub : ∃ y : S, y ≠ genericPoint S
    · obtain ⟨y, hy⟩ := hsub
      exact ⟨y, hx ▸ genericPoint_specializes y,
        TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hS hy⟩
    · push Not at hsub
      refine ⟨x, specializes_rfl, ?_⟩
      convert isClosed_univ
      ext y
      simp [hx, hsub y]
  · exact ⟨x, specializes_rfl,
      TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hS hx⟩

/-- Over a field base, or any base whose generic point `Spec K(S) ⟶ S` is an isomorphism, a
marked model is proper if and only if the generic scheme `C` is proper over `Spec K(S)`. -/
theorem isProper_iff_isProper_toK [IsIso (S.fromSpecStalk (genericPoint S))]
    (M : MarkedModel S C toK) :
    M.IsProper ↔ _root_.AlgebraicGeometry.IsProper toK := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : _root_.AlgebraicGeometry.IsProper (M.genericι ≫ M.toBase) := inferInstance
    rw [M.genericι_toBase] at this
    exact (MorphismProperty.cancel_right_of_respectsIso @_root_.AlgebraicGeometry.IsProper toK
      (S.fromSpecStalk (genericPoint S))).mp this
  · have : _root_.AlgebraicGeometry.IsProper (toK ≫ S.fromSpecStalk (genericPoint S)) :=
      inferInstance
    rw [← M.genericι_toBase] at this
    exact (MorphismProperty.cancel_left_of_respectsIso @_root_.AlgebraicGeometry.IsProper
      M.genericι M.toBase).mp this

end Localize

/-! ### DVR localizations and affine base change -/

section DVRAndAffine

private lemma inv_specMap_functionFieldMap_fromSpecStalk_eq {S : Scheme.{u}} [IsIntegral S]
    (s : S) :
    inv (Spec.map (S.fromSpecStalk s).functionFieldMap) =
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).hom := by
  refine IsIso.inv_eq_of_inv_hom_id ?_
  have h :
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).hom ≫
          (Spec (S.presheaf.stalk s)).fromSpecStalk
            (genericPoint (Spec (S.presheaf.stalk s))) =
        Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s) S.functionField)) :=
    specFractionRingIsoFunctionField_hom_fromSpecStalk (S.presheaf.stalk s) S.functionField
  rw [← cancel_mono (S.fromSpecStalk (genericPoint S)), Category.assoc,
    Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, reassoc_of% h, Category.id_comp]
  exact S.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes s)

/-- The localization of a marked model over an integral scheme `S` at a point `s` whose stalk
`𝒪_{S,s}` is a discrete valuation ring, regarded as a `TauCeti.Model` over `𝒪_{S,s}`. -/
def localizeToModel {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
    {toK : C ⟶ Spec (.of S.functionField)} (M : MarkedModel S C toK)
    (s : S) [IsDiscreteValuationRing (S.presheaf.stalk s)] :
    Model (S.presheaf.stalk s) S.functionField C toK :=
  have h1 :
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).hom ≫
          (Spec (S.presheaf.stalk s)).fromSpecStalk
            (genericPoint (Spec (S.presheaf.stalk s))) =
        Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s) S.functionField)) :=
    specFractionRingIsoFunctionField_hom_fromSpecStalk (S.presheaf.stalk s) S.functionField
  have hsq : IsPullback (M.localize s).genericι toK
      ((M.localize s).toBase : (M.localize s).total ⟶ Spec (.of (S.presheaf.stalk s)))
      (Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s) S.functionField))) := by
    refine (M.localize s).isPullback.of_iso (Iso.refl _) (Iso.refl _)
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).symm
      (Iso.refl _) (by exact (Category.id_comp _).symm)
      (by
        rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc,
          inv_specMap_functionFieldMap_fromSpecStalk_eq, Iso.hom_inv_id, Category.comp_id])
      (by exact (Category.id_comp _).symm) ?_
    rw [Iso.refl_hom, Category.comp_id]
    exact (Iso.eq_inv_comp _).mpr h1
  Model.ofIsPullback ((M.localize s).toBase : _ ⟶ Spec (.of (S.presheaf.stalk s))) hsq

/-- The total space of `localizeToModel` is that of the localized marked model. -/
@[simp]
lemma localizeToModel_total {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
    {toK : C ⟶ Spec (.of S.functionField)} (M : MarkedModel S C toK)
    (s : S) [IsDiscreteValuationRing (S.presheaf.stalk s)] :
    (M.localizeToModel s).total = (M.localize s).total :=
  (rfl)

/-- Properness of `localizeToModel` is properness of the localized marked model. -/
lemma isProper_localizeToModel_iff {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
    {toK : C ⟶ Spec (.of S.functionField)} (M : MarkedModel S C toK)
    (s : S) [IsDiscreteValuationRing (S.presheaf.stalk s)] :
    (M.localizeToModel s).IsProper ↔ (M.localize s).IsProper :=
  Iff.rfl

section AffineBaseChange

variable {R R' K K' : Type u} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
  [CommRing K] [Algebra R K] [IsFractionRing R K]
  [CommRing K'] [Algebra R' K'] [IsFractionRing R' K']
  (φ : R →+* R') [IsDominant (Spec.map (CommRingCat.ofHom φ))]
  (φK : K →+* K') (hφK : ∀ r : R, φK (algebraMap R K r) = algebraMap R' K' (φ r))
  {C C' : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {toK' : C' ⟶ Spec (.of K')}

include hφK

/-- Given a Cartesian square over chosen fraction fields `K → K'` compatible with a dominant
morphism `Spec R' ⟶ Spec R`, transport it to a Cartesian square over the function fields of
`Spec R` and `Spec R'`. -/
lemma isPullback_specFractionRingIsoFunctionField {c' : C' ⟶ C}
    (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    IsPullback c' (toK' ≫ (specFractionRingIsoFunctionField R' K').hom)
      (toK ≫ (specFractionRingIsoFunctionField R K).hom)
      (Spec.map (Spec.map (CommRingCat.ofHom φ)).functionFieldMap) :=
  H.of_iso (Iso.refl _) (Iso.refl _) (specFractionRingIsoFunctionField R' K')
    (specFractionRingIsoFunctionField R K) (by simp) (by simp) (by simp)
    (specFractionRingIsoFunctionField_hom_specMap_functionFieldMap R K φ φK hφK).symm

/-- Base change of a marked model over `Spec R` along a dominant morphism `Spec R' ⟶ Spec R`,
using chosen fraction fields `K` and `K'` and a Cartesian identification
`C' ≅ C ×_{Spec K} Spec K'`. -/
abbrev baseChangeSpec
    (M : MarkedModel (Spec (.of R)) C (toK ≫ (specFractionRingIsoFunctionField R K).hom))
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    MarkedModel (Spec (.of R')) C' (toK' ≫ (specFractionRingIsoFunctionField R' K').hom) :=
  M.baseChangeOfIsPullback (Spec.map (CommRingCat.ofHom φ))
    (isPullback_specFractionRingIsoFunctionField φ φK hφK H)

/-- Functoriality of affine dominant base change with chosen fraction fields. -/
abbrev baseChangeSpecFunctor
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    MarkedModel (Spec (.of R)) C (toK ≫ (specFractionRingIsoFunctionField R K).hom) ⥤
      MarkedModel (Spec (.of R')) C' (toK' ≫ (specFractionRingIsoFunctionField R' K').hom) :=
  baseChangeOfIsPullbackFunctor (Spec.map (CommRingCat.ofHom φ))
    (isPullback_specFractionRingIsoFunctionField φ φK hφK H)

/-- The affine base-changed marked model sits in a Cartesian square over the original model. -/
lemma baseChangeSpec_isPullback
    (M : MarkedModel (Spec (.of R)) C (toK ≫ (specFractionRingIsoFunctionField R K).hom))
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    IsPullback
      (M.baseChangeOfIsPullbackFst (Spec.map (CommRingCat.ofHom φ))
        (isPullback_specFractionRingIsoFunctionField φ φK hφK H))
      (M.baseChangeSpec φ φK hφK H).toBase M.toBase (Spec.map (CommRingCat.ofHom φ)) :=
  M.baseChangeOfIsPullback_isPullback (Spec.map (CommRingCat.ofHom φ))
    (isPullback_specFractionRingIsoFunctionField φ φK hφK H)

/-- Properness of an affine base-changed marked model is properness of the pulled-back structure
morphism. -/
lemma isProper_baseChangeSpec_iff
    (M : MarkedModel (Spec (.of R)) C (toK ≫ (specFractionRingIsoFunctionField R K).hom))
    {c' : C' ⟶ C} (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    (M.baseChangeSpec φ φK hφK H).IsProper ↔
      _root_.AlgebraicGeometry.IsProper (pullback.snd M.toBase (Spec.map (CommRingCat.ofHom φ))) :=
  M.isProper_baseChangeOfIsPullback_iff (Spec.map (CommRingCat.ofHom φ))
    (isPullback_specFractionRingIsoFunctionField φ φK hφK H)

end AffineBaseChange

end DVRAndAffine

end TauCeti.MarkedModel
