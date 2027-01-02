/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Polynomial coordinates on base changes of affine space

For `g : T ⟶ S`, the polynomial coordinate map identifies the global functions on
`T ×_S 𝔸(n; S)` with `Γ(T)[n]` when `T` is affine. Its constants, coordinates and naturality
laws use the first projection to `T`, as in the functor of ideal sheaves on base changes.

In particular the fibre of `𝔸(n; X) ⟶ X` over a point `x` is the affine space over the residue
field, `AlgebraicGeometry.AffineSpace.fiberIso : (𝔸(n; X) ↘ X).fiber x ≅ Spec κ(x)[n]`.

The map `𝔸(n; T) ⟶ 𝔸(n; S)` induced by `g` inherits properties stable under base change from `g`,
and cartesian squares of bases induce cartesian squares of affine spaces
(`AlgebraicGeometry.AffineSpace.isPullback_map_of_isPullback`).

An affine space over an affine space does not depend on the order of the two sets of coordinates:
`AlgebraicGeometry.AffineSpace.commIso` is the isomorphism `𝔸(σ; 𝔸(τ; S)) ≅ 𝔸(τ; 𝔸(σ; S))` over
`S` matching the coordinates.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MvPolynomial

namespace AlgebraicGeometry.AffineSpace

variable (n : Type u) {S T : Scheme.{u}}

/-- A universally closed map of bases induces a universally closed map of affine spaces. -/
instance (g : T ⟶ S) [UniversallyClosed g] : UniversallyClosed (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A morphism of bases locally of finite type induces a morphism of affine spaces locally of finite
type. -/
instance (g : T ⟶ S) [LocallyOfFiniteType g] : LocallyOfFiniteType (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A proper morphism of bases induces a proper morphism of affine spaces. -/
instance (g : T ⟶ S) [IsProper g] : IsProper (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A finite morphism of bases induces a finite morphism of affine spaces. -/
instance (g : T ⟶ S) [IsFinite g] : IsFinite (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A closed immersion of bases induces a closed immersion of affine spaces. -/
instance (g : T ⟶ S) [IsClosedImmersion g] : IsClosedImmersion (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- An open immersion of bases induces an open immersion of affine spaces. -/
instance (g : T ⟶ S) [IsOpenImmersion g] : IsOpenImmersion (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A cartesian square of bases induces a cartesian square of affine spaces. -/
theorem isPullback_map_of_isPullback {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (H : IsPullback g' f' f g) :
    IsPullback (map n g') (map n f') (map n f) (map n g) :=
  .of_bot (by simpa only [map_over] using (isPullback_map (n := n) g').paste_vert H)
    (by rw [← map_comp, ← map_comp, H.w]) (isPullback_map g)

/-- **Exchange of two affine factors.** The affine space with coordinates `σ` over the affine space
with coordinates `τ` over `S` is the affine space with coordinates `τ` over the one with coordinates
`σ`, since both are the product of `𝔸(σ; S)` and `𝔸(τ; S)` over `S`. -/
def commIso (σ τ : Type u) (S : Scheme.{u}) : 𝔸(σ; 𝔸(τ; S)) ≅ 𝔸(τ; 𝔸(σ; S)) :=
  (isPullback_map (𝔸(τ; S) ↘ S)).flip.isoIsPullback _ _ (isPullback_map (𝔸(σ; S) ↘ S))

section commIso

variable {σ τ : Type u}

/-- The exchange of two affine factors is compatible with the projections to `𝔸(σ; S)`. -/
@[reassoc (attr := simp)]
theorem commIso_hom_over : (commIso σ τ S).hom ≫ 𝔸(τ; 𝔸(σ; S)) ↘ 𝔸(σ; S) = map σ (𝔸(τ; S) ↘ S) :=
  IsPullback.isoIsPullback_hom_snd ..

/-- The exchange of two affine factors is compatible with the projections to `𝔸(τ; S)`. -/
@[reassoc (attr := simp)]
theorem commIso_hom_map_over :
    (commIso σ τ S).hom ≫ map τ (𝔸(σ; S) ↘ S) = 𝔸(σ; 𝔸(τ; S)) ↘ 𝔸(τ; S) :=
  IsPullback.isoIsPullback_hom_fst ..

/-- Exchanging two affine factors twice is the identity. -/
@[reassoc (attr := simp)]
theorem commIso_hom_comp_commIso_hom : (commIso σ τ S).hom ≫ (commIso τ σ S).hom = 𝟙 _ := by
  apply (isPullback_map (𝔸(τ; S) ↘ S)).hom_ext <;> simp

/-- The inverse of the exchange of two affine factors is the exchange in the other order. -/
@[simp]
theorem commIso_inv : (commIso σ τ S).inv = (commIso τ σ S).hom :=
  Iso.inv_ext commIso_hom_comp_commIso_hom

/-- The exchange of two affine factors pulls the outer coordinates back to the inner ones. -/
@[simp]
theorem commIso_hom_appTop_coord (t : τ) :
    (commIso σ τ S).hom.appTop (coord 𝔸(σ; S) t) =
      (𝔸(σ; 𝔸(τ; S)) ↘ 𝔸(τ; S)).appTop (coord S t) := by
  rw [← map_appTop_coord (𝔸(σ; S) ↘ S), ← commIso_hom_map_over, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

/-- The exchange of two affine factors pulls the inner coordinates back to the outer ones. -/
@[simp]
theorem commIso_hom_appTop_over_appTop_coord (s : σ) :
    (commIso σ τ S).hom.appTop ((𝔸(τ; 𝔸(σ; S)) ↘ 𝔸(σ; S)).appTop (coord S s)) =
      coord 𝔸(τ; S) s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, commIso_hom_over, map_appTop_coord]

/-- The exchange of two affine factors is natural in the base. -/
@[reassoc]
theorem map_map_comp_commIso_hom (g : T ⟶ S) :
    map σ (map τ g) ≫ (commIso σ τ S).hom = (commIso σ τ T).hom ≫ map τ (map σ g) := by
  apply (isPullback_map (𝔸(σ; S) ↘ S)).hom_ext
  · rw [Category.assoc, Category.assoc, commIso_hom_map_over, map_over, ← map_comp, map_over,
      map_comp, commIso_hom_map_over_assoc]
  · simp [← map_comp]

/-- The exchange of two affine factors is natural in the coordinates of the inner one. -/
@[reassoc]
theorem map_reindex_comp_commIso_hom {τ' : Type u} (i : τ' → τ) :
    map σ (reindex i S) ≫ (commIso σ τ' S).hom = (commIso σ τ S).hom ≫ reindex i 𝔸(σ; S) := by
  apply (isPullback_map (𝔸(σ; S) ↘ S)).hom_ext
  · simp [← map_reindex]
  · simp [← map_comp]

end commIso

/-- A flat map of bases induces a flat map of affine spaces. -/
instance (g : T ⟶ S) [Flat g] : Flat (map n g) :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- A map of bases over `B` induces a map of affine spaces over `B`. -/
instance (B : Scheme.{u}) [S.Over B] [T.Over B] (g : T ⟶ S) [g.IsOver B] :
    (map n g).IsOver B where
  comp_over := by
    rw [← comp_over (𝔸(n; S) ↘ S) B, ← comp_over (𝔸(n; T) ↘ T) B, map_over_assoc, comp_over]

/-- The polynomial coordinate map of `T ×_S 𝔸(n; S)` over `T`. -/
def toΓBaseChange (g : T ⟶ S) :
    MvPolynomial n Γ(T, ⊤) →+* Γ(pullback g (𝔸(n; S) ↘ S), ⊤) :=
  eval₂Hom (pullback.fst g (𝔸(n; S) ↘ S)).appTop.hom
    fun i ↦ (pullback.snd g (𝔸(n; S) ↘ S)).appTop (coord S i)

/-- Constants pull back from the test scheme. -/
@[simp]
theorem toΓBaseChange_C (g : T ⟶ S) (a : Γ(T, ⊤)) :
    toΓBaseChange n g (C a) = (pullback.fst g (𝔸(n; S) ↘ S)).appTop a :=
  eval₂_C _ _ _

/-- Indeterminates pull back from the corresponding affine-space coordinates. -/
@[simp]
theorem toΓBaseChange_X (g : T ⟶ S) (i : n) :
    toΓBaseChange n g (X i) = (pullback.snd g (𝔸(n; S) ↘ S)).appTop (coord S i) :=
  eval₂_X _ _ _

/-- Over an affine test scheme, the base-changed affine space has polynomial coordinate ring. -/
theorem toΓBaseChange_bijective (g : T ⟶ S) [IsAffine T] :
    Function.Bijective (toΓBaseChange n g) := by
  let e := (isPullback_map (n := n) g).flip.isoPullback
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  have he : Function.Bijective e.hom.appTop := ConcreteCategory.bijective_of_isIso _
  have key : e.hom.appTop.hom.comp (toΓBaseChange n g) =
      eval₂Hom (𝔸(n; T) ↘ T).appTop.hom (coord T) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e]
    · simp [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e]
  rw [← Function.Bijective.of_comp_iff' he, ← RingHom.coe_comp, key]
  have h : eval₂Hom (𝔸(n; T) ↘ T).appTop.hom (coord T) =
      ((Scheme.ΓSpecIso _).inv ≫ (isoOfIsAffine n T).hom.appTop).hom := by
    rw [isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc, CommRingCat.hom_ofHom]
  rw [h]
  have : IsIso (isoOfIsAffine n T).hom.appTop :=
    Scheme.Γ.map_isIso (isoOfIsAffine n T).hom.op
  exact ConcreteCategory.bijective_of_isIso _

/-- The polynomial coordinate isomorphism of an affine base change of affine space. -/
def toΓBaseChangeEquiv (g : T ⟶ S) [IsAffine T] :
    MvPolynomial n Γ(T, ⊤) ≃+* Γ(pullback g (𝔸(n; S) ↘ S), ⊤) :=
  RingEquiv.ofBijective _ (toΓBaseChange_bijective n g)

/-- The coordinate isomorphism has the original polynomial coordinate map as ring map. -/
@[simp]
theorem toΓBaseChangeEquiv_toRingHom (g : T ⟶ S) [IsAffine T] :
    (toΓBaseChangeEquiv n g : _ →+* _) = toΓBaseChange n g :=
  (rfl)

/-- Applying the coordinate isomorphism gives the original polynomial coordinate map. -/
@[simp]
theorem toΓBaseChangeEquiv_apply (g : T ⟶ S) [IsAffine T]
    (p : MvPolynomial n Γ(T, ⊤)) :
    toΓBaseChangeEquiv n g p = toΓBaseChange n g p :=
  (rfl)

/-- The coordinate isomorphism sends constants to functions from the test scheme. -/
theorem toΓBaseChangeEquiv_comp_C (g : T ⟶ S) [IsAffine T] :
    (toΓBaseChangeEquiv n g).toRingHom.comp C =
      (pullback.fst g (𝔸(n; S) ↘ S)).appTop.hom := by
  ext a
  exact toΓBaseChange_C n g a

/-- Polynomial coordinates commute with a change of test scheme. -/
theorem appTop_pullbackMap_toΓBaseChange {T' : Scheme.{u}} (g : T ⟶ S) (g' : T' ⟶ S)
    (h : T' ⟶ T) (hh : h ≫ g = g') (p : MvPolynomial n Γ(T, ⊤)) :
    (pullback.map g' (𝔸(n; S) ↘ S) g (𝔸(n; S) ↘ S) h (𝟙 _) (𝟙 S)
        (by simp [hh]) (by simp)).appTop (toΓBaseChange n g p) =
      toΓBaseChange n g' (MvPolynomial.map h.appTop.hom p) := by
  refine RingHom.congr_fun (f := RingHom.comp _ (toΓBaseChange n g))
    (g := (toΓBaseChange n g').comp (MvPolynomial.map h.appTop.hom)) ?_ p
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
  · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, toΓBaseChange_C]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, pullback.lift_fst]
  · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, toΓBaseChange_X]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_snd,
      Category.comp_id]

/-- The fibre of `𝔸(n; X) ⟶ X` over `x` is the affine space `Spec κ(x)[n]` over the residue
field. -/
def fiberIso (X : Scheme.{u}) (x : X) :
    (𝔸(n; X) ↘ X).fiber x ≅ Spec (.of (MvPolynomial n (X.residueField x))) :=
  (isPullback_map (n := n) (X.fromSpecResidueField x)).isoPullback.symm ≪≫
    SpecIso n (X.residueField x)

/-- Through `fiberIso`, the projection of the fibre to `Spec κ(x)` is induced by the inclusion of
the constants `κ(x) → κ(x)[n]`. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_comp_SpecMap_C (X : Scheme.{u}) (x : X) :
    (fiberIso n X x).hom ≫ Spec.map (CommRingCat.ofHom C) =
      (𝔸(n; X) ↘ X).fiberToSpecResidueField x := by
  have H := isPullback_map (n := n) (X.fromSpecResidueField x)
  -- The fibre is by definition the pullback along `X.fromSpecResidueField x`, with
  -- `fiberToSpecResidueField` as its second projection, and `fiberIso` is a composite of
  -- isomorphisms. Rewriting with these definitions leaves `fiber` and `pullback` mismatched in the
  -- goal, so it is restated in terms of the pullback.
  change (H.isoPullback.inv ≫ (SpecIso n (X.residueField x)).hom) ≫ _ = pullback.snd _ _
  rw [Category.assoc, ← SpecIso_inv_over, Iso.hom_inv_id_assoc, IsPullback.isoPullback_inv_snd]

/-- Through `fiberIso`, the inclusion of the fibre into `𝔸(n; X)` is the map of affine spaces
induced by `Spec κ(x) ⟶ X`. -/
@[reassoc (attr := simp)]
theorem fiberIso_inv_comp_fiberι (X : Scheme.{u}) (x : X) :
    (fiberIso n X x).inv ≫ (𝔸(n; X) ↘ X).fiberι x =
      (SpecIso n (X.residueField x)).inv ≫ map n (X.fromSpecResidueField x) := by
  have H := isPullback_map (n := n) (X.fromSpecResidueField x)
  -- As in `fiberIso_hom_comp_SpecMap_C`: `fiberι` is by definition the first projection of the
  -- pullback defining the fibre.
  change ((SpecIso n (X.residueField x)).inv ≫ H.isoPullback.hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, IsPullback.isoPullback_hom_fst]

end AlgebraicGeometry.AffineSpace
