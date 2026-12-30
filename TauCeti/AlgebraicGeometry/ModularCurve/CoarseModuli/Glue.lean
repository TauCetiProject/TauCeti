/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Quotient
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Coarse moduli schemes over an arbitrary base

Let `𝒫` be a relatively representable moduli problem over `Ell/B` which is affine over `Ell/B`.
Where some `N ≥ 3` is invertible, the coarse moduli scheme of `𝒫` is the quotient of the moduli
scheme `𝕄(𝒫, [Γ(N)]^naive)` by `GL₂(ℤ/N)`
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero`). Every base
`B` is the union of its open subschemes `B[1/3]` and `B[1/4]`. This file glues the two coarse moduli
schemes, and so removes the hypothesis on `B`.

Let `B₁` and `B₂` be open subschemes covering `B`, with coarse moduli data `C₁` and `C₂` for the
restrictions of `𝒫`. The transition morphism from the inverse image of `B₂` in `C₁.M` to `C₂.M` is
constructed from the universal property of `C₁`. This needs the universal property not of `C₁.M` but
of an open subscheme of it, which is the condition `CoarseModuliData.IsZariskiLocal`.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.exists_isPullback_of_isOpenImmersion`: Zariski-local
  coarse moduli data over two open subschemes covering `B` glue to coarse moduli data over `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_isPullback_basicOpen_three_four`: the coarse
  moduli scheme over `B` restricts to the ones over `B[1/3]` and `B[1/4]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_coarseModuliData`: a relatively representable
  moduli problem which is affine over `Ell/B` has a coarse moduli scheme, affine over `B`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isAffineHom_structureMap`: every coarse moduli scheme
  of such a problem is affine over `B`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.hasInvariantAffineCover`: the coarse moduli scheme of
  such a problem is covered by affine opens invariant under a given group action on the problem.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace CoarseModuliData

variable {B : Scheme.{u}} {P : ModuliProblem B}

section Partial

variable {B' : Scheme.{u}} {j : B' ⟶ B} (C : CoarseModuliData (P.restrict j))

/-- The **partial classifying morphism**: for coarse moduli data `C` of the restriction of `𝒫` along
`j : B' ⟶ B`, a level structure `α` on an object `X` of `Ell/B` is classified, after restriction to
the inverse image of `B'` in the base of `X`, by a morphism to `C.M`. This inverse image is the base
of `X.pullback j` and of `(EllObj.map j).obj (X.pullback j)`, by `EllObj.pullback_base` and
`EllObj.map_obj_base`; the proofs below use this identification. -/
private noncomputable def classifyOn (X : EllObj B) (α : P.obj (op X)) :
    pullback X.structureMap j ⟶ C.M :=
  C.classify (X.pullback j) (P.map (X.pullbackHom j).op α)

/-- The partial classifying morphism is a morphism over `B'`. -/
@[reassoc (attr := simp)]
private theorem classifyOn_over (X : EllObj B) (α : P.obj (op X)) :
    C.classifyOn X α ≫ C.structureMap = pullback.snd X.structureMap j :=
  C.classify_over _ _

/-- Naturality of the partial classifying morphism along an arrow `f : X ⟶ Y`, tested on a
`W`-valued point `w` of the inverse image of `B'` in the base of `X` with image `w'` in that of `Y`.
-/
private theorem classifyOn_natural {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y))
    {W : Scheme.{u}} (w : W ⟶ pullback X.structureMap j) (w' : W ⟶ pullback Y.structureMap j)
    (h₁ : w ≫ pullback.fst _ _ ≫ f.base = w' ≫ pullback.fst _ _)
    (h₂ : w ≫ pullback.snd _ _ = w' ≫ pullback.snd _ _) :
    w ≫ C.classifyOn X (P.map f.op α) = w' ≫ C.classifyOn Y α := by
  -- `(EllObj.pullbackFunctor j).obj X` is `X.pullback j` by `EllObj.pullbackFunctor_obj`
  let e : X.pullback j ⟶ Y.pullback j := (EllObj.pullbackFunctor j).map f
  have he : e.base = pullback.map X.structureMap j Y.structureMap j f.base (𝟙 B') (𝟙 B) (by simp)
      (by simp) := EllObj.pullbackFunctor_map_base j f
  have hf : (EllObj.map j).map e ≫ Y.pullbackHom j = X.pullbackHom j ≫ f :=
    EllObj.map_pullbackFunctor_map_comp_pullbackHom j f
  have hα : P.map ((EllObj.map j).map e).op (P.map (Y.pullbackHom j).op α) =
      P.map (X.pullbackHom j).op (P.map f.op α) := by
    rw [← Functor.map_comp_apply, ← op_comp, hf, op_comp, Functor.map_comp_apply]
  have h : C.classifyOn X (P.map f.op α) = e.base ≫ C.classifyOn Y α :=
    (congrArg (C.classify _) hα).symm.trans (C.classify_natural e _)
  have hw : w ≫ pullback.map X.structureMap j Y.structureMap j f.base (𝟙 B') (𝟙 B) (by simp)
      (by simp) = w' := pullback.hom_ext (by simpa using h₁) (by simpa using h₂)
  rw [h, he, ← hw]
  -- the base of `Y.pullback j` is the fibre product, by `EllObj.pullback_base`
  exact (Category.assoc _ _ _).symm

/-- For an object `X` of `Ell/B'`, regarded as an object of `Ell/B`, and a morphism `c` from its
base to `B₂` over `B`: the section `(𝟙, c)` of the projection from the inverse image of `B₂` in the
base of `X`. The base and the structure morphism of `(EllObj.map j).obj X` are `X.base` and
`X.structureMap ≫ j`, by `EllObj.map_obj_base` and `EllObj.map_obj_structureMap`; this definition
and the lemmas on it are the place where the two are identified. -/
private noncomputable def mapLift {B₂ : Scheme.{u}} {j₂ : B₂ ⟶ B} (X : EllObj B') (c : X.base ⟶ B₂)
    (hc : c ≫ j₂ = X.structureMap ≫ j) :
    X.base ⟶ pullback ((EllObj.map j).obj X).structureMap j₂ :=
  pullback.lift (W := X.base) (𝟙 X.base) c ((Category.id_comp _).trans hc.symm)

private theorem mapLift_fst {B₂ : Scheme.{u}} {j₂ : B₂ ⟶ B} (X : EllObj B') (c : X.base ⟶ B₂)
    (hc : c ≫ j₂ = X.structureMap ≫ j) : mapLift X c hc ≫ pullback.fst _ _ = 𝟙 X.base :=
  pullback.lift_fst _ _ _

private theorem mapLift_fst_assoc {B₂ T : Scheme.{u}} {j₂ : B₂ ⟶ B} (X : EllObj B')
    (c : X.base ⟶ B₂) (hc : c ≫ j₂ = X.structureMap ≫ j)
    (k : ((EllObj.map j).obj X).base ⟶ T) : mapLift X c hc ≫ pullback.fst _ _ ≫ k = k :=
  pullback.lift_fst_assoc _ _ _ _ |>.trans (Category.id_comp k)

private theorem mapLift_snd {B₂ : Scheme.{u}} {j₂ : B₂ ⟶ B} (X : EllObj B') (c : X.base ⟶ B₂)
    (hc : c ≫ j₂ = X.structureMap ≫ j) : mapLift X c hc ≫ pullback.snd _ _ = c :=
  pullback.lift_snd _ _ _

/-- On an object coming from `Ell/B'`, the partial classifying morphism recovers the classifying
morphism. -/
private theorem mapLift_classifyOn (X : EllObj B') (α : (P.restrict j).obj (op X)) :
    mapLift X X.structureMap rfl ≫ C.classifyOn ((EllObj.map j).obj X) α = C.classify X α := by
  let e := (EllObj.pullbackHomEquiv j X ((EllObj.map j).obj X)).symm (𝟙 _)
  have he : e.base = mapLift X X.structureMap rfl := EllObj.pullbackHomEquiv_symm_base j _
  have h : C.classify X (P.map ((EllObj.map j).map e).op
      (P.map (((EllObj.map j).obj X).pullbackHom j).op α)) = e.base ≫ C.classifyOn _ α :=
    C.classify_natural e _
  have hα : P.map ((EllObj.map j).map e).op
      (P.map (((EllObj.map j).obj X).pullbackHom j).op α) = α := by
    rw [← Functor.map_comp_apply, ← op_comp, EllObj.map_pullbackHomEquiv_symm_comp_pullbackHom,
      op_id, Functor.map_id_apply]
  rw [hα, he] at h
  exact h.symm

end Partial

section Overlap

variable {B₁ B₂ : Scheme.{u}} {j₁ : B₁ ⟶ B} {j₂ : B₂ ⟶ B}
  (C₁ : CoarseModuliData (P.restrict j₁)) (C₂ : CoarseModuliData (P.restrict j₂))
  {O O' : Scheme.{u}} {i : O ⟶ C₁.M} {t : O ⟶ B₂} {i' : O' ⟶ C₂.M} {t' : O' ⟶ B₁}

/-- Let `X` be an object of `Ell/B` with a level structure `α`, whose restrictions to `B₁` and `B₂`
are classified by morphisms to `C₁.M` and `C₂.M`. For an open subscheme `i : O ⟶ C₁.M`, an *overlap
point* of `(X, α)` with values in `W` is a morphism from `W` to the bases of both restrictions, over
the base of `X`, whose image in `C₁.M` lies in `O`. -/
private structure OverlapPoint (i : O ⟶ C₁.M) (j₂ : B₂ ⟶ B) (X : EllObj B) (α : P.obj (op X))
    (W : Scheme.{u}) where
  /-- The morphism to the base of the restriction of `X` to `B₁`. -/
  w₁ : W ⟶ pullback X.structureMap j₁
  /-- The morphism to the base of the restriction of `X` to `B₂`. -/
  w₂ : W ⟶ pullback X.structureMap j₂
  /-- The morphism to `O`. -/
  c : W ⟶ O
  fst_eq : w₁ ≫ pullback.fst _ _ = w₂ ≫ pullback.fst _ _
  c_fst : c ≫ i = w₁ ≫ C₁.classifyOn X α

/-- A morphism `φ : O ⟶ C₂.M` from an open subscheme of `C₁.M` is a *transition morphism* if it
sends the point of `C₁.M` classifying an object over the overlap to the point of `C₂.M` classifying
the same object. -/
private def IsTransition (i : O ⟶ C₁.M) (j₂ : B₂ ⟶ B) (C₂ : CoarseModuliData (P.restrict j₂))
    (φ : O ⟶ C₂.M) : Prop :=
  ∀ (X : EllObj B) (α : P.obj (op X)) (W : Scheme.{u}) (p : OverlapPoint C₁ i j₂ X α W),
    p.c ≫ φ = p.w₂ ≫ C₂.classifyOn X α

variable {C₁ C₂}

/-- A morphism `c` to `O` which lifts the classifying morphism of an object `X` of `Ell/B₁` gives
the base of `X` a morphism to `B₂` over `B`. -/
private theorem comp_overlap_snd (w : i ≫ C₁.structureMap ≫ j₁ = t ≫ j₂)
    {X : EllObj B₁} {α : (P.restrict j₁).obj (op X)}
    {c : X.base ⟶ O} (hc : c ≫ i = C₁.classify X α) :
    (c ≫ t) ≫ j₂ = X.structureMap ≫ j₁ := by
  rw [Category.assoc, ← w, reassoc_of% hc, C₁.classify_over_assoc]

/-- Morphisms out of `O` are determined by their values on overlap points. -/
private theorem overlap_hom_ext [IsOpenImmersion i] (h₁ : C₁.IsZariskiLocal)
    (w : i ≫ C₁.structureMap ≫ j₁ = t ≫ j₂) {T : Scheme.{u}} {φ ψ : O ⟶ T}
    (h : ∀ X α W (p : OverlapPoint C₁ i j₂ X α W), p.c ≫ φ = p.c ≫ ψ) : φ = ψ := by
  have key (X : EllObj B₁) (α : (P.restrict j₁).obj (op X)) (c : X.base ⟶ O)
      (hc : c ≫ i = C₁.classify X α) : c ≫ φ = c ≫ ψ := by
    have e₁ := mapLift_fst (j := j₁) (j₂ := j₁) X X.structureMap rfl
    have e₂ := mapLift_fst (j := j₁) (j₂ := j₂) X (c ≫ t) (comp_overlap_snd w hc)
    have e₃ := hc.trans (C₁.mapLift_classifyOn X α).symm
    exact h ((EllObj.map j₁).obj X) α X.base ⟨_, _, c, e₁.trans e₂.symm, e₃⟩
  exact h₁.hom_ext i key

/-- The two morphisms from an overlap point to `B₂` agree. -/
private theorem OverlapPoint.c_snd [Mono j₂] (w : i ≫ C₁.structureMap ≫ j₁ = t ≫ j₂)
    {X : EllObj B} {α : P.obj (op X)} {W : Scheme.{u}}
    (p : OverlapPoint C₁ i j₂ X α W) : p.c ≫ t = p.w₂ ≫ pullback.snd _ _ := by
  rw [← cancel_mono j₂, Category.assoc, Category.assoc, ← w, reassoc_of% p.c_fst,
    classifyOn_over_assoc, ← pullback.condition, ← pullback.condition, reassoc_of% p.fst_eq]

variable (C₂) in
/-- If `C₁` is Zariski-local and `O ⊆ C₁.M` lies over `B₂`, then `O` has a transition morphism to
`C₂.M`. -/
private theorem exists_transition [IsOpenImmersion i] [Mono j₂] (h₁ : C₁.IsZariskiLocal)
    (w : i ≫ C₁.structureMap ≫ j₁ = t ≫ j₂) : ∃ φ : O ⟶ C₂.M,
    IsTransition C₁ i j₂ C₂ φ := by
  obtain ⟨φ, hφ, -⟩ := h₁.existsUnique i
    (fun X α c hc ↦ mapLift X (c ≫ t) (comp_overlap_snd w hc) ≫
      C₂.classifyOn ((EllObj.map j₁).obj X) α) fun {X Y} f α c hc ↦ by
    refine (C₂.classifyOn_natural ((EllObj.map j₁).map f) α _
      (f.base ≫ mapLift Y (c ≫ t) (comp_overlap_snd w hc)) ?_ ?_).trans (Category.assoc _ _ _)
    · rw [mapLift_fst_assoc, Category.assoc, mapLift_fst, EllObj.map_map_base]
      -- the base of `(EllObj.map j₁).obj Y` is `Y.base`, by `EllObj.map_obj_base`
      exact (Category.comp_id _).symm
    · rw [mapLift_snd, Category.assoc, Category.assoc, mapLift_snd]
  refine ⟨φ, fun X α W p ↦ ?_⟩
  -- compare over the base change `Y` of `X` to `W`, as an object over `B₁`
  let r := (X.pullback j₁).baseChangeFunctorHom (Over.mk p.w₁)
  let Y := (X.pullback j₁).baseChangeFunctor.obj (Over.mk p.w₁)
  have hr : r.base = p.w₁ := EllObj.baseChangeFunctorHom_base _
  have hq : ((EllObj.map j₁).map r ≫ X.pullbackHom j₁).base = p.w₁ ≫ pullback.fst _ _ := by
    rw [EllObj.comp_base, EllObj.map_map_base, hr, EllObj.pullbackHom_base]
    -- the base of `X.pullback j₁` is the fibre product, by `EllObj.pullback_base`
    rfl
  let α' : (P.restrict j₁).obj (op Y) := P.map ((EllObj.map j₁).map r ≫ X.pullbackHom j₁).op α
  have hα : α' = (P.restrict j₁).map r.op (P.map (X.pullbackHom j₁).op α) := by
    simp only [α', op_comp, Functor.map_comp_apply, Functor.comp_map, Functor.op_map,
      Quiver.Hom.unop_op]
  have hc : p.c ≫ i = C₁.classify Y α' := by
    rw [hα, C₁.classify_natural, hr]
    exact p.c_fst
  refine (hφ Y α' p.c hc).trans (C₂.classifyOn_natural _ α _ _ ?_ ?_)
  -- the base of `Y` is `W`, by definition of `baseChangeFunctor`
  · rw [hq]
    exact (mapLift_fst_assoc Y _ _ _).trans p.fst_eq
  · exact (mapLift_snd Y _ _).trans (p.c_snd w)

/-- Going from `O ⊆ C₁.M` to `O' ⊆ C₂.M` and back by transition morphisms is the inclusion of `O`.
-/
private theorem transition_lift_comp [IsOpenImmersion i] (h₁ : C₁.IsZariskiLocal)
    (w : i ≫ C₁.structureMap ≫ j₁ = t ≫ j₂) {φ : O ⟶ C₂.M} {φ' : O' ⟶ C₁.M} {l : O ⟶ O'}
    (hφ : IsTransition C₁ i j₂ C₂ φ)
    (hφ' : IsTransition C₂ i' j₁ C₁ φ')
    (hl : l ≫ i' = φ) : l ≫ φ' = i := by
  refine overlap_hom_ext h₁ w fun X α W p ↦ ?_
  have hc : (p.c ≫ l) ≫ i' = p.w₂ ≫ C₂.classifyOn X α := by rw [Category.assoc, hl, hφ]
  rw [← Category.assoc, hφ' X α W ⟨p.w₂, p.w₁, p.c ≫ l, p.fst_eq.symm, hc⟩, p.c_fst]

/-- The inverse image `O` of `B₂` in `C₁.M` is also the inverse image of `B₁` in `C₂.M`, by a
transition morphism `φ`: both are cartesian over `B₁ ∩ B₂`. -/
private theorem exists_transition_isPullback [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (h₁ : C₁.IsZariskiLocal) (h₂ : C₂.IsZariskiLocal)
    (sq : IsPullback i t (C₁.structureMap ≫ j₁) j₂) :
    ∃ (φ : O ⟶ C₂.M) (r : O ⟶ pullback j₁ j₂),
      IsPullback i r C₁.structureMap (pullback.fst j₁ j₂) ∧
      IsPullback φ r C₂.structureMap (pullback.snd j₁ j₂) ∧
      IsTransition C₁ i j₂ C₂ φ := by
  have sq' := IsPullback.of_hasPullback (C₂.structureMap ≫ j₂) j₁
  have : IsOpenImmersion i := MorphismProperty.of_isPullback sq.flip ‹IsOpenImmersion j₂›
  obtain ⟨φ, hφ⟩ := exists_transition C₂ h₁ sq.w
  obtain ⟨φ', hφ'⟩ := exists_transition C₁ h₂ sq'.w
  have hφt : φ ≫ C₂.structureMap = t := overlap_hom_ext h₁ sq.w fun X α W p ↦ by
    rw [← Category.assoc, hφ, Category.assoc, classifyOn_over, p.c_snd sq.w]
  have hφt' : φ' ≫ C₁.structureMap = pullback.snd _ _ :=
    overlap_hom_ext h₂ sq'.w fun X α W p ↦ by
      rw [← Category.assoc, hφ', Category.assoc, classifyOn_over, p.c_snd sq'.w]
  let l := sq'.lift φ (i ≫ C₁.structureMap) (by rw [reassoc_of% hφt, Category.assoc, sq.w])
  let l' := sq.lift φ' (pullback.fst _ _ ≫ C₂.structureMap)
    (by rw [reassoc_of% hφt', Category.assoc, sq'.w])
  have hl : l ≫ φ' = i := transition_lift_comp h₁ sq.w hφ hφ' (sq'.lift_fst _ _ _)
  have hl' : l' ≫ φ = pullback.fst _ _ :=
    transition_lift_comp h₂ sq'.w hφ' hφ (sq.lift_fst _ _ _)
  let e : O ≅ pullback (C₂.structureMap ≫ j₂) j₁ :=
    { hom := l
      inv := l'
      hom_inv_id := sq.hom_ext (by simp [l', hl]) (by simp [l', l, hφt])
      inv_hom_id := sq'.hom_ext (by simp [l, hl'])
        (by rw [Category.assoc, sq'.lift_snd, ← Category.assoc, sq.lift_fst, hφt',
          Category.id_comp]) }
  have sq'' : IsPullback φ (i ≫ C₁.structureMap) (C₂.structureMap ≫ j₂) j₁ :=
    .of_iso sq' e.symm (.refl _) (.refl _) (.refl _) (by simp [e, hl'])
      (by simp [e, l', reassoc_of% sq.lift_fst, hφt']) (by simp) (by simp)
  -- `O` lies over the intersection of `B₁` and `B₂`
  have sqB := IsPullback.of_hasPullback j₁ j₂
  let r : O ⟶ pullback j₁ j₂ := sqB.lift (i ≫ C₁.structureMap) t (by rw [Category.assoc, sq.w])
  have hr₁ : r ≫ pullback.fst _ _ = i ≫ C₁.structureMap := sqB.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd _ _ = t := sqB.lift_snd _ _ _
  exact ⟨φ, r, .of_bot (by rwa [hr₂]) hr₁.symm sqB,
    .of_bot (by rwa [hr₁]) (hφt.trans hr₂.symm) sqB.flip, hφ⟩

end Overlap

section Charts

variable {B' : Scheme.{u}} {j : B' ⟶ B} (C : CoarseModuliData (P.restrict j)) {M : Scheme.{u}}
  {ι : C.M ⟶ M} {γ : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ M)}

/-- The glued classifying morphisms `γ` extend those of `C`. -/
private theorem classify_comp
    (hγ : ∀ X α, pullback.fst X.structureMap j ≫ γ X α = C.classifyOn X α ≫ ι)
    (X : EllObj B') (α : (P.restrict j).obj (op X)) :
    C.classify X α ≫ ι = γ ((EllObj.map j).obj X) α := by
  rw [← C.mapLift_classifyOn X α, Category.assoc, ← hγ, mapLift_fst_assoc]

/-- Glued classifying morphisms are natural over the inverse image of `B'`. -/
private theorem fst_comp_natural
    (hγ : ∀ X α, pullback.fst X.structureMap j ≫ γ X α = C.classifyOn X α ≫ ι)
    {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)) :
    pullback.fst X.structureMap j ≫ γ X (P.map f.op α) =
      pullback.fst X.structureMap j ≫ f.base ≫ γ Y α := by
  let m : pullback X.structureMap j ⟶ pullback Y.structureMap j :=
    pullback.lift (pullback.fst _ _ ≫ f.base) (pullback.snd _ _)
      (by rw [Category.assoc, f.base_structureMap, pullback.condition])
  have hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.base := pullback.lift_fst _ _ _
  have h := C.classifyOn_natural f α (𝟙 _) m (by rw [Category.id_comp, hm])
    (by rw [Category.id_comp, pullback.lift_snd])
  rw [Category.id_comp] at h
  rw [hγ, h, Category.assoc, ← hγ, reassoc_of% hm]

/-- A natural family of morphisms `g` on `P` restricts to `P.restrict j`, so it descends to the
coarse moduli scheme of `P.restrict j`. -/
private theorem exists_classify_comp_eq {Z : Scheme.{u}}
    (g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z))
    (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)),
      g X (P.map f.op α) = f.base ≫ g Y α) :
    ∃ ψ : C.M ⟶ Z, (∀ X α, C.classify X α ≫ ψ = g ((EllObj.map j).obj X) α) ∧
      ∀ X α, C.classifyOn X α ≫ ψ = pullback.fst _ _ ≫ g X α := by
  obtain ⟨ψ, hψ, -⟩ := C.universal Z (fun X α ↦ g ((EllObj.map j).obj X) α)
    fun f α ↦ hg ((EllObj.map j).map f) α
  -- by definition, `C.classifyOn X α` is a classifying morphism of `X.pullback j`, whose base is
  -- the base of `(EllObj.map j).obj (X.pullback j)` by `EllObj.map_obj_base`
  exact ⟨ψ, hψ, fun X α ↦ (hψ _ _).trans <| (hg (X.pullbackHom j) α).trans <|
    congrArg (· ≫ g X α) (EllObj.pullbackHom_base j X)⟩

/-- Geometric points of `M` which lie in `C.M` are classified by an elliptic curve with level
structure. -/
private theorem exists_eq_of_comp
    (hγ : ∀ X α, pullback.fst X.structureMap j ≫ γ X α = C.classifyOn X α ≫ ι)
    (k : Type u) [Field k] [IsAlgClosed k]
    (t : Spec (.of k) ⟶ C.M) :
    ∃ (s : Spec (.of k) ⟶ B) (E : EllipticCurveGeom (Spec (.of k))) (α : P.obj (op ⟨_, s, E⟩)),
      γ ⟨_, s, E⟩ α = t ≫ ι := by
  obtain ⟨s, E, α, h⟩ := C.surjective_algClosed k t
  -- `(EllObj.map j).obj ⟨_, s, E⟩` is `⟨_, s ≫ j, E⟩`, by definition of `EllObj.map`
  exact ⟨s ≫ j, E, α, (C.classify_comp hγ ⟨_, s, E⟩ α).symm.trans (congrArg (· ≫ ι) h)⟩

/-- Elliptic curves with level structure over a geometric point of `B'` which have the same image in
`M` are isomorphic. -/
private theorem exists_iso_of_eq
    (hγ : ∀ X α, pullback.fst X.structureMap j ≫ γ X α = C.classifyOn X α ≫ ι)
    [Mono ι] (k : Type u) [Field k] [IsAlgClosed k]
    (s : Spec (.of k) ⟶ B') (E E' : EllipticCurveGeom (Spec (.of k)))
    (α : P.obj (op ⟨_, s ≫ j, E⟩)) (α' : P.obj (op ⟨_, s ≫ j, E'⟩))
    (h : γ ⟨_, s ≫ j, E⟩ α = γ ⟨_, s ≫ j, E'⟩ α') :
    ∃ σ : (⟨_, s ≫ j, E⟩ : EllObj B) ≅ ⟨_, s ≫ j, E'⟩,
      σ.hom.base = 𝟙 _ ∧ P.map σ.hom.op α' = α := by
  -- `(EllObj.map j).obj ⟨_, s, E⟩` is `⟨_, s ≫ j, E⟩`, by definition of `EllObj.map`
  obtain ⟨σ, hσ, hα⟩ := C.injective_algClosed k s E E' α α' <| (cancel_mono ι).mp <|
    (C.classify_comp hγ ⟨_, s, E⟩ α).trans (h.trans (C.classify_comp hγ ⟨_, s, E'⟩ α').symm)
  -- `(EllObj.map j).mapIso σ` has the same morphism of bases as `σ`, by `EllObj.map_map_base`, and
  -- `P.restrict j` is the composite of `EllObj.map j` with `P`
  exact ⟨(EllObj.map j).mapIso σ, hσ, hα⟩

end Charts

section Glued

variable {B₁ B₂ : Scheme.{u}} {j₁ : B₁ ⟶ B} {j₂ : B₂ ⟶ B} [IsOpenImmersion j₁]
  [IsOpenImmersion j₂] (hj : j₁.opensRange ⊔ j₂.opensRange = ⊤)

variable {C₁ : CoarseModuliData (P.restrict j₁)} {C₂ : CoarseModuliData (P.restrict j₂)}
  {O M : Scheme.{u}} {i : O ⟶ C₁.M} {t : O ⟶ B₂} {φ : O ⟶ C₂.M} {ι₁ : C₁.M ⟶ M} {ι₂ : C₂.M ⟶ M}
  (sq : IsPullback i t (C₁.structureMap ≫ j₁) j₂)

include hj sq in
/-- If `C₁.M` and `C₂.M` are glued along a transition morphism `φ`, then the classifying morphisms
over `B₁` and over `B₂` agree on the overlap, hence glue. -/
private theorem exists_classify_glued (hφ : IsTransition C₁ i j₂ C₂ φ) (w : i ≫ ι₁ = φ ≫ ι₂)
    (X : EllObj B) (α : P.obj (op X)) :
    ∃ γ : X.base ⟶ M, pullback.fst X.structureMap j₁ ≫ γ = C₁.classifyOn X α ≫ ι₁ ∧
      pullback.fst X.structureMap j₂ ≫ γ = C₂.classifyOn X α ≫ ι₂ := by
  have hX := Scheme.isPushout_pullbackFst j₁ j₂ X.structureMap hj
  let c := sq.lift (pullback.fst (pullback.fst X.structureMap j₁) (pullback.fst X.structureMap j₂) ≫
    C₁.classifyOn X α) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, classifyOn_over_assoc, Category.assoc, ← pullback.condition,
        ← pullback.condition, pullback.condition_assoc])
  have hc : c ≫ i = _ ≫ C₁.classifyOn X α := sq.lift_fst _ _ _
  have := hφ X α _ ⟨_, _, c, pullback.condition, hc⟩
  exact ⟨hX.desc _ _ (by rw [← reassoc_of% hc, w, reassoc_of% this]), hX.inl_desc _ _ _,
    hX.inr_desc _ _ _⟩

include hj sq in
/-- The universal property of the glued scheme: morphisms out of it are glued from morphisms out of
the two coarse moduli schemes. -/
private theorem existsUnique_glued (hφ : IsTransition C₁ i j₂ C₂ φ) (h₁ : C₁.IsZariskiLocal)
    (po : IsPushout i φ ι₁ ι₂)
    {γ : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ M)}
    (hγ₁ : ∀ X α, pullback.fst X.structureMap j₁ ≫ γ X α = C₁.classifyOn X α ≫ ι₁)
    (hγ₂ : ∀ X α, pullback.fst X.structureMap j₂ ≫ γ X α = C₂.classifyOn X α ≫ ι₂)
    {Z : Scheme.{u}} (g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z))
    (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)),
      g X (P.map f.op α) = f.base ≫ g Y α) :
    ∃! ψ : M ⟶ Z, ∀ X α, γ X α ≫ ψ = g X α := by
  have : IsOpenImmersion i := MorphismProperty.of_isPullback sq.flip ‹IsOpenImmersion j₂›
  obtain ⟨ψ₁, hψ₁, hψ₁'⟩ := C₁.exists_classify_comp_eq g hg
  obtain ⟨ψ₂, hψ₂, hψ₂'⟩ := C₂.exists_classify_comp_eq g hg
  have hψ : i ≫ ψ₁ = φ ≫ ψ₂ := overlap_hom_ext h₁ sq.w fun X α W p ↦ by
    rw [reassoc_of% p.c_fst, hψ₁', reassoc_of% hφ X α W p, hψ₂', reassoc_of% p.fst_eq]
  refine ⟨po.desc ψ₁ ψ₂ hψ, fun X α ↦
    (Scheme.isPushout_pullbackFst j₁ j₂ X.structureMap hj).hom_ext ?_ ?_, fun ψ h ↦ ?_⟩
  · rw [reassoc_of% hγ₁, po.inl_desc, hψ₁']
  · rw [reassoc_of% hγ₂, po.inr_desc, hψ₂']
  · refine po.hom_ext (C₁.hom_ext fun X α ↦ ?_) (C₂.hom_ext fun X α ↦ ?_)
    · rw [po.inl_desc, hψ₁, ← h]
      exact (reassoc_of% C₁.classify_comp hγ₁ X α) ψ
    · rw [po.inr_desc, hψ₂, ← h]
      exact (reassoc_of% C₂.classify_comp hγ₂ X α) ψ

end Glued

/-- **Coarse moduli schemes glue over the base.** Let `B₁` and `B₂` be open subschemes covering `B`,
and let `C₁` and `C₂` be Zariski-local coarse moduli data for the restrictions of `𝒫` to `B₁` and
to `B₂`. Then `𝒫` has a coarse moduli scheme `C.M` over `B`, whose inverse images over `B₁` and `B₂`
are `C₁.M` and `C₂.M`, compatibly with the classifying morphisms. -/
theorem exists_isPullback_of_isOpenImmersion {B₁ B₂ : Scheme.{u}} (j₁ : B₁ ⟶ B) (j₂ : B₂ ⟶ B)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] (hj : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (C₁ : CoarseModuliData (P.restrict j₁)) (C₂ : CoarseModuliData (P.restrict j₂))
    (h₁ : C₁.IsZariskiLocal) (h₂ : C₂.IsZariskiLocal) :
    ∃ (C : CoarseModuliData P) (ι₁ : C₁.M ⟶ C.M) (ι₂ : C₂.M ⟶ C.M),
      IsPullback ι₁ C₁.structureMap C.structureMap j₁ ∧
      IsPullback ι₂ C₂.structureMap C.structureMap j₂ ∧
      (∀ X α, C₁.classify X α ≫ ι₁ = C.classify ((EllObj.map j₁).obj X) α) ∧
      ∀ X α, C₂.classify X α ≫ ι₂ = C.classify ((EllObj.map j₂).obj X) α := by
  -- glue along the inverse image of `B₂` in `C₁.M`
  have sq := IsPullback.of_hasPullback (C₁.structureMap ≫ j₁) j₂
  obtain ⟨φ, r, hO₁, hO₂, hφ⟩ := exists_transition_isPullback h₁ h₂ sq
  set i := pullback.fst (C₁.structureMap ≫ j₁) j₂
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hO₁.flip inferInstance
  have : IsOpenImmersion φ := MorphismProperty.of_isPullback hO₂.flip inferInstance
  have w : i ≫ C₁.structureMap ≫ j₁ = φ ≫ C₂.structureMap ≫ j₂ := by
    rw [reassoc_of% hO₁.w, reassoc_of% hO₂.w, pullback.condition]
  let q : pushout i φ ⟶ B := pushout.desc (C₁.structureMap ≫ j₁) (C₂.structureMap ≫ j₂) w
  choose γ hγ₁ hγ₂ using exists_classify_glued hj sq hφ (pushout.condition (f := i) (g := φ))
  have sqB := IsPullback.of_hasPullback j₁ j₂
  refine ⟨{
    M := pushout i φ
    structureMap := q
    classify := γ
    classify_over X α := (Scheme.isPushout_pullbackFst j₁ j₂ X.structureMap hj).hom_ext
      (by rw [reassoc_of% hγ₁, pushout.inl_desc, classifyOn_over_assoc, pullback.condition])
      (by rw [reassoc_of% hγ₂, pushout.inr_desc, classifyOn_over_assoc, pullback.condition])
    classify_natural f α := (Scheme.isPushout_pullbackFst j₁ j₂ _ hj).hom_ext
      (C₁.fst_comp_natural hγ₁ f α) (C₂.fst_comp_natural hγ₂ f α)
    universal Z g hg := existsUnique_glued hj sq hφ h₁ (.of_hasPushout i φ) hγ₁ hγ₂ g hg
    surjective_algClosed k _ _ t := ?_
    injective_algClosed k _ _ s E E' α α' h := ?_ }, pushout.inl i φ, pushout.inr i φ,
      (Scheme.isPullback_pushout_desc_comp_inl sqB hO₁.toCommSq hO₂ w).flip,
      (Scheme.isPullback_pushout_desc_comp_inr sqB hO₁ hO₂.toCommSq w).flip,
      C₁.classify_comp hγ₁, C₂.classify_comp hγ₂⟩
  · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ :=
      Scheme.exists_comp_eq_or_exists_comp_eq_of_opensRange_sup_eq_top t _ _
        (Scheme.opensRange_pushout_inl_sup_opensRange_pushout_inr i φ)
    · exact C₁.exists_eq_of_comp hγ₁ k t
    · exact C₂.exists_eq_of_comp hγ₂ k t
  · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ :=
      Scheme.exists_comp_eq_or_exists_comp_eq_of_opensRange_sup_eq_top s j₁ j₂ hj
    · exact C₁.exists_iso_of_eq hγ₁ k s E E' α α' h
    · exact C₂.exists_iso_of_eq hγ₂ k s E E' α α' h

end CoarseModuliData

namespace ModuliProblem

variable {B : Scheme.{u}} {P : ModuliProblem B} (D : P.RelRepData)
  (hD : D.HasProperty @IsAffineHom)

include hD

/-- The coarse moduli scheme over `B` of a relatively representable moduli problem `𝒫` which is
affine over `Ell/B` is glued from coarse moduli schemes over `B[1/3]` and `B[1/4]`, which are affine
over these open subschemes. -/
theorem exists_isPullback_basicOpen_three_four :
    ∃ (C : CoarseModuliData P)
      (C₁ : CoarseModuliData (P.restrict (B.basicOpen ((3 : ℕ) : Γ(B, ⊤))).ι))
      (C₂ : CoarseModuliData (P.restrict (B.basicOpen ((4 : ℕ) : Γ(B, ⊤))).ι))
      (ι₁ : C₁.M ⟶ C.M) (ι₂ : C₂.M ⟶ C.M),
      (IsAffineHom C₁.structureMap ∧ IsAffineHom C₂.structureMap) ∧
      IsPullback ι₁ C₁.structureMap C.structureMap (B.basicOpen ((3 : ℕ) : Γ(B, ⊤))).ι ∧
      IsPullback ι₂ C₂.structureMap C.structureMap (B.basicOpen ((4 : ℕ) : Γ(B, ⊤))).ι ∧
      (∀ X α, C₁.classify X α ≫ ι₁ = C.classify ((EllObj.map _).obj X) α) ∧
      ∀ X α, C₂.classify X α ≫ ι₂ = C.classify ((EllObj.map _).obj X) α := by
  let U (N : ℕ) : B.Opens := B.basicOpen (N : Γ(B, ⊤))
  have hloc (N : ℕ) (h3 : 3 ≤ N) := exists_coarseModuliData_of_natCast_ne_zero h3
    (B.natCast_residueField_basicOpen_natCast_ne_zero (n := N)) (D.restrict (U N).ι)
    (hD.restrict _)
  obtain ⟨C₁, h, h₁⟩ := hloc 3 le_rfl
  obtain ⟨C₂, h', h₂⟩ := hloc 4 (by norm_num)
  have hU : (U 3).ι.opensRange ⊔ (U 4).ι.opensRange = ⊤ := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact B.basicOpen_natCast_sup_basicOpen_natCast_eq_top (by norm_num)
  obtain ⟨C, ι₁, ι₂, H⟩ :=
    CoarseModuliData.exists_isPullback_of_isOpenImmersion _ _ hU C₁ C₂ h₁ h₂
  exact ⟨C, C₁, C₂, ι₁, ι₂, ⟨h, h'⟩, H⟩

/-- **Existence of coarse moduli schemes** (Katz–Mazur 8.1.1). A relatively representable moduli
problem `𝒫` over `Ell/B` which is affine over `Ell/B` has a coarse moduli scheme, which is affine
over `B`. Nothing is assumed about `B`, and `𝒫` need not be rigid. -/
theorem exists_coarseModuliData : ∃ C : CoarseModuliData P, IsAffineHom C.structureMap := by
  obtain ⟨C, C₁, C₂, _, _, h, e₁, e₂, -⟩ := exists_isPullback_basicOpen_three_four D hD
  exact ⟨C, (IsZariskiLocalAtTarget.iff_of_isPullback_of_isPullback (P := @IsAffineHom) e₁ e₂ (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact B.basicOpen_natCast_sup_basicOpen_natCast_eq_top (by norm_num))).2 h⟩

end ModuliProblem

/-- Every coarse moduli scheme of a relatively representable moduli problem over `Ell/B` which is
affine over `Ell/B` is affine over `B`. -/
theorem CoarseModuliData.isAffineHom_structureMap {B : Scheme.{u}} {P : ModuliProblem B}
    (C : CoarseModuliData P) (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom) :
    IsAffineHom C.structureMap := by
  obtain ⟨C₀, _⟩ := ModuliProblem.exists_coarseModuliData D hD
  rw [← C.map_structureMap C₀ (Iso.refl P).hom, ← C.mapIso_hom C₀]
  infer_instance

/-- Let a group `H` act on a relatively representable moduli problem `𝒫` which is affine over
`Ell/B`. Then `M(𝒫)` is covered by affine opens invariant under the induced action of `H`. -/
theorem CoarseModuliData.hasInvariantAffineCover {B : Scheme.{u}} {P : ModuliProblem B}
    {H : Type*} [Group H] (C : CoarseModuliData P) (ρ : H →* Aut P) (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) :
    InvariantQuotient.HasInvariantAffineCover (C.mapAut.comp ρ) :=
  have := C.isAffineHom_structureMap D hD
  InvariantQuotient.hasInvariantAffineCover_of_isAffineHom C.structureMap fun h ↦ by simp

end TauCeti.AlgebraicGeometry
