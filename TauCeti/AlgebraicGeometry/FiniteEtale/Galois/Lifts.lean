/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected

/-!
# Étale paths acting on lifts of geometric points

Let `φ : Y ⟶ X` be a finite étale morphism of schemes over a base `S`, and let `y` be a geometric
point of `S`. The geometric fibre of `φ` at a point `P` of `X` over `y` is the set of lifts of `P`
to `Y`, the morphisms `Q : Over.mk y ⟶ Y` over `S` with `Q ≫ φ = P`. So an étale path in `X` from
`P` to `P'` gives a bijection from the lifts of `P` to the lifts of `P'`
(`TauCeti.FiniteEtaleScheme.liftsEquiv`). This file computes it in two cases.

* For the image in `X` of a path in a scheme `T` over `X`, the bijection commutes with every
  morphism of covers of `T`, and not only with morphisms of covers of `X`
  (`TauCeti.FiniteEtaleScheme.liftsEquiv_mapFiberIso_lift_comp`). For `T = X_K` with `K`
  separably closed, this says that the geometric fundamental group commutes with the automorphisms
  of `Y` that are defined over `K`.
* For `S = Spec k` and a rational point `a` of `X`, the loop at `a` given by an automorphism `σ` of
  a separable closure of `k` acts on lifts of `a` by the Galois action on points
  (`TauCeti.FiniteEtaleScheme.liftsEquiv_mapAutFiber_toAut`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.fiberEquivLifts`: the geometric fibre is the set of lifts.
* `TauCeti.FiniteEtaleScheme.liftsEquiv`: the bijection of lifts given by an étale path.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Lifts

variable {S : Scheme.{u}} {y : Spec (.of Ω) ⟶ S} {X Y Z : Over S}

section Basic

variable (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]

/-- **The geometric fibre is the set of lifts.** For a finite étale morphism `φ : Y ⟶ X` of schemes
over `S` and a point `P` of `X` over the geometric point `y` of `S`, the geometric fibre of `φ` at
`P` is the set of points `Q` of `Y` over `y` with `Q ≫ φ = P`. -/
noncomputable def fiberEquivLifts (P : Over.mk y ⟶ X) :
    (fiber P.left).obj (ofHom φ.left) ≃ {Q : Over.mk y ⟶ Y // Q ≫ φ = P} :=
  ((fiberCompInclIso P.left).app (ofHom φ.left)).toEquiv.trans
    { toFun (l : Over.mk P.left ⟶ Over.mk φ.left) := ⟨Over.homMk l.left
          (((congrArg (l.left ≫ ·) (Over.w φ).symm).trans (Category.assoc _ _ _).symm).trans
            ((congrArg (· ≫ X.hom) (Over.w l)).trans (Over.w P))),
        Over.OverMorphism.ext (Over.w l)⟩
      invFun Q := Over.homMk Q.val.left (congrArg Over.Hom.left Q.property)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The lift given by a point of the geometric fibre is that of `fiberCompInclIso`. -/
@[simp]
theorem fiberEquivLifts_apply_left (P : Over.mk y ⟶ X)
    (w : (fiber P.left).obj (ofHom φ.left)) :
    (fiberEquivLifts φ P w).val.left = ((fiberCompInclIso P.left).hom.app _ w).left :=
  (rfl)

/-- **The bijection of lifts given by an étale path** from `P` to `P'`: its action on the geometric
fibre of `φ`, under the identification `fiberEquivLifts` of geometric fibres with sets of lifts. -/
noncomputable def liftsEquiv {P P' : Over.mk y ⟶ X} (γ : fiber P.left ≅ fiber P'.left) :
    {Q : Over.mk y ⟶ Y // Q ≫ φ = P} ≃ {Q : Over.mk y ⟶ Y // Q ≫ φ = P'} :=
  (fiberEquivLifts φ P).symm.trans <|
    (FintypeCat.equivEquivIso.symm (γ.app (ofHom φ.left))).trans (fiberEquivLifts φ P')

@[simp]
theorem liftsEquiv_fiberEquivLifts {P P' : Over.mk y ⟶ X} (γ : fiber P.left ≅ fiber P'.left)
    (w : (fiber P.left).obj (ofHom φ.left)) :
    liftsEquiv φ γ (fiberEquivLifts φ P w) = fiberEquivLifts φ P' (γ.hom.app _ w) := by
  simp [liftsEquiv]

@[simp]
theorem liftsEquiv_refl (P : Over.mk y ⟶ X) :
    liftsEquiv φ (Iso.refl (fiber P.left)) = Equiv.refl _ := by
  ext1 Q
  obtain ⟨w, rfl⟩ := (fiberEquivLifts φ P).surjective Q
  simp

/-- The bijection of lifts given by a composite path is the composite of the bijections. -/
theorem liftsEquiv_trans {P P' P'' : Over.mk y ⟶ X} (γ : fiber P.left ≅ fiber P'.left)
    (δ : fiber P'.left ≅ fiber P''.left) (Q : {Q : Over.mk y ⟶ Y // Q ≫ φ = P}) :
    liftsEquiv φ (γ ≪≫ δ) Q = liftsEquiv φ δ (liftsEquiv φ γ Q) := by
  obtain ⟨w, rfl⟩ := (fiberEquivLifts φ P).surjective Q
  simp

theorem liftsEquiv_symm {P P' : Over.mk y ⟶ X} (γ : fiber P.left ≅ fiber P'.left) :
    liftsEquiv φ γ.symm = (liftsEquiv φ γ).symm := by
  ext1 Q
  rw [Equiv.eq_symm_apply, ← liftsEquiv_trans, Iso.symm_self_id, liftsEquiv_refl,
    Equiv.refl_apply]

end Basic

/-- **Étale paths commute with morphisms of covers.** For finite étale morphisms `φ : Y ⟶ X` and
`ψ : Z ⟶ Y`, the bijections of lifts to `Z` and to `Y` given by an étale path in `X` are compatible
with `ψ`. -/
theorem liftsEquiv_comp (φ : Y ⟶ X) (ψ : Z ⟶ Y) [IsFinite φ.left] [Etale φ.left]
    [IsFinite (ψ ≫ φ).left] [Etale (ψ ≫ φ).left] {P P' : Over.mk y ⟶ X}
    (γ : fiber P.left ≅ fiber P'.left) (Q : {Q : Over.mk y ⟶ Z // Q ≫ ψ ≫ φ = P}) :
    (liftsEquiv (ψ ≫ φ) γ Q).val ≫ ψ =
      (liftsEquiv φ γ ⟨Q.val ≫ ψ, by rw [Category.assoc, Q.property]⟩).val := by
  obtain ⟨w, rfl⟩ := (fiberEquivLifts (ψ ≫ φ) P).surjective Q
  let g : ofHom (ψ ≫ φ).left ⟶ ofHom φ.left :=
    ObjectProperty.homMk (Over.homMk ψ.left (Over.comp_left ψ φ).symm)
  have h (R : Over.mk y ⟶ X) (v : (fiber R.left).obj (ofHom (ψ ≫ φ).left)) :
      (fiberEquivLifts (ψ ≫ φ) R v).val ≫ ψ = (fiberEquivLifts φ R ((fiber R.left).map g v)).val :=
    Over.OverMorphism.ext (congrArg Over.Hom.left (fiberCompInclIso_hom_app_map g v)).symm
  simp only [liftsEquiv_fiberEquivLifts, h, Subtype.coe_eta]
  rw [← FintypeCat.comp_apply, ← FintypeCat.comp_apply, γ.hom.naturality]

/-- A lift `Q` of `x ≫ f` to a finite étale cover `Y` of `X` is the lift `(Q, x)` of `x` to the
cover `Y ×_X T` of `T`, and the bijection given by the image in `X` of a path `γ` of `T` is the
action of `γ` on lifts to `Y ×_X T`. -/
private theorem exists_lift_pullback (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]
    {T : Scheme.{u}} (f : T ⟶ X.left) {x x' : Spec (.of Ω) ⟶ T} {P P' : Over.mk y ⟶ X}
    (hx : x ≫ f = P.left) (hx' : x' ≫ f = P'.left) (γ : fiber x ≅ fiber x')
    (Q : {Q : Over.mk y ⟶ Y // Q ≫ φ = P}) :
    ∃ z : (fiber x).obj ((pullback f).obj (ofHom φ.left)),
      ((fiberCompInclIso x).hom.app _ z).left = Limits.pullback.lift (f := φ.left) (g := f)
        Q.val.left x ((congrArg Over.Hom.left Q.property).trans hx.symm) ∧
      ((fiberCompInclIso x').hom.app _ (γ.hom.app _ z)).left =
        Limits.pullback.lift (f := φ.left) (g := f)
          (liftsEquiv φ (mapFiberIso f hx hx' γ) Q).val.left x'
          ((congrArg Over.Hom.left (liftsEquiv φ (mapFiberIso f hx hx' γ) Q).property).trans
            hx'.symm) := by
  have hQ : Q.val.left ≫ φ.left = x ≫ f := (congrArg Over.Hom.left Q.property).trans hx.symm
  let l : Over.mk x ⟶ (Over.pullback f).obj (Over.mk φ.left) :=
    Over.homMk (Limits.pullback.lift Q.val.left x hQ) (Limits.pullback.lift_snd _ _ _)
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
    ((fiberCompInclIso x).hom.app ((pullback f).obj (ofHom φ.left)))).2 l
  have hzl : ((fiberCompInclIso x).hom.app _ z).left = Limits.pullback.lift Q.val.left x hQ :=
    congrArg Over.Hom.left hz
  refine ⟨z, hzl, ?_⟩
  have key : ∀ {p p' : Spec (.of Ω) ⟶ X.left} (h : x ≫ f = p) (h' : x' ≫ f = p'),
      ∃ w : (fiber p).obj (ofHom φ.left),
        ((fiberCompInclIso p).hom.app _ w).left =
          ((fiberCompInclIso x).hom.app _ z).left ≫ Limits.pullback.fst φ.left f ∧
        ((fiberCompInclIso p').hom.app _ ((mapFiberIso f h h' γ).hom.app _ w)).left =
          ((fiberCompInclIso x').hom.app _ (γ.hom.app _ z)).left ≫
            Limits.pullback.fst φ.left f := by
    rintro _ _ rfl rfl
    refine ⟨(pullbackCompFiberIso f x).hom.app _ z,
      fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left f x _ z, ?_⟩
    rw [mapFiberIso_hom_app]
    simp only [FintypeCat.comp_apply, ← Iso.app_hom, ← Iso.app_inv, FintypeCat.hom_inv_id_apply]
    exact fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left f x' _ _
  obtain ⟨w, hw, hw'⟩ := key hx hx'
  have hwQ : fiberEquivLifts φ P w = Q := by
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    rw [fiberEquivLifts_apply_left, hw, hzl]
    exact Limits.pullback.lift_fst _ _ _
  refine Limits.pullback.hom_ext (f := φ.left) (g := f) ?_ ?_
  · rw [Limits.pullback.lift_fst, ← hwQ, liftsEquiv_fiberEquivLifts, fiberEquivLifts_apply_left]
    exact hw'.symm
  · rw [Limits.pullback.lift_snd]
    exact Over.w ((fiberCompInclIso x').hom.app _ (γ.hom.app _ z))

/-- **The image of a path of `T` commutes with morphisms of covers of `T`.** Let `f : T ⟶ X`, and
let `u : Y ×_X T ⟶ Y` be a morphism over `X`, so that `(u, pr₂)` is an endomorphism of the finite
étale cover `Y ×_X T` of `T`. The bijection of lifts given by the image in `X` of an étale path of
`T` from `x` to `x'` is compatible with `u`. -/
theorem liftsEquiv_mapFiberIso_lift_comp (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]
    {T : Scheme.{u}} (f : T ⟶ X.left) (u : Limits.pullback φ.left f ⟶ Y.left)
    (hu : u ≫ φ.left = Limits.pullback.snd φ.left f ≫ f) {x x' : Spec (.of Ω) ⟶ T}
    {P P' : Over.mk y ⟶ X} (hx : x ≫ f = P.left) (hx' : x' ≫ f = P'.left)
    (γ : fiber x ≅ fiber x') (Q R : {Q : Over.mk y ⟶ Y // Q ≫ φ = P})
    (hR : R.val.left = Limits.pullback.lift Q.val.left x
      ((congrArg Over.Hom.left Q.property).trans hx.symm) ≫ u) :
    (liftsEquiv φ (mapFiberIso f hx hx' γ) R).val.left =
      Limits.pullback.lift (liftsEquiv φ (mapFiberIso f hx hx' γ) Q).val.left x'
        ((congrArg Over.Hom.left (liftsEquiv φ (mapFiberIso f hx hx' γ) Q).property).trans
          hx'.symm) ≫ u := by
  obtain ⟨z, hz, hz'⟩ := exists_lift_pullback φ f hx hx' γ Q
  obtain ⟨v, hv, hv'⟩ := exists_lift_pullback φ f hx hx' γ R
  -- The endomorphism `(u, pr₂)` of the cover `Y ×_X T` of `T`.
  let m : (pullback f).obj (ofHom φ.left) ⟶ (pullback f).obj (ofHom φ.left) :=
    ObjectProperty.homMk (Over.homMk (U := (Over.pullback f).obj (Over.mk φ.left))
      (V := (Over.pullback f).obj (Over.mk φ.left))
      (Limits.pullback.lift u (Limits.pullback.snd φ.left f) hu) (Limits.pullback.lift_snd _ _ _))
  have hlift {q : Spec (.of Ω) ⟶ Y.left} {t : Spec (.of Ω) ⟶ T} (h : q ≫ φ.left = t ≫ f) :
      Limits.pullback.lift q t h ≫ Limits.pullback.lift u (Limits.pullback.snd φ.left f) hu =
        Limits.pullback.lift (Limits.pullback.lift q t h ≫ u) t (by simp [hu]) :=
    Limits.pullback.hom_ext (by simp) (by simp)
  have hm {x : Spec (.of Ω) ⟶ T} (z : (fiber x).obj ((pullback f).obj (ofHom φ.left))) :
      ((fiberCompInclIso x).hom.app _ ((fiber x).map m z)).left =
        ((fiberCompInclIso x).hom.app _ z).left ≫
          Limits.pullback.lift u (Limits.pullback.snd φ.left f) hu :=
    congrArg Over.Hom.left (fiberCompInclIso_hom_app_map m z)
  have hvz : v = (fiber x).map m z := by
    refine (ConcreteCategory.bijective_of_isIso
      ((fiberCompInclIso x).hom.app ((pullback f).obj (ofHom φ.left)))).1
      (Over.OverMorphism.ext ?_)
    rw [hm, hv, hz]
    exact (Limits.pullback.hom_ext (by simpa using hR) (by simp)).trans (hlift _).symm
  have hγ : γ.hom.app _ v = (fiber x').map m (γ.hom.app _ z) := by
    rw [hvz, ← FintypeCat.comp_apply, ← FintypeCat.comp_apply, γ.hom.naturality]
  rw [hγ, hm, hz'] at hv'
  exact (Limits.pullback.lift_fst _ _ _).symm.trans <|
    (congrArg (· ≫ Limits.pullback.fst φ.left f) (hv'.symm.trans (hlift _))).trans
      (Limits.pullback.lift_fst _ _ _)

/-- **The fundamental group of a connected cover acts transitively on lifts.** Let `f : T ⟶ X` be
such that the cover `Y ×_X T` of `T` is connected. Any two lifts to `Y` of the image of a geometric
point `x` of `T` are related by the image of a loop at `x`. -/
theorem exists_liftsEquiv_mapAutFiber_eq (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]
    {T : Scheme.{u}} [ConnectedSpace T] (f : T ⟶ X.left)
    [ConnectedSpace ↥(Limits.pullback φ.left f)] {x : Spec (.of Ω) ⟶ T} {P : Over.mk y ⟶ X}
    (hx : x ≫ f = P.left) (Q R : {Q : Over.mk y ⟶ Y // Q ≫ φ = P}) :
    ∃ σ : Aut (fiber x), liftsEquiv φ (mapAutFiber f hx σ).asIso Q = R := by
  have : PreGaloisCategory.IsConnected ((pullback f).obj (ofHom φ.left)) :=
    (isConnected_iff_connectedSpace _).2 ‹ConnectedSpace ↥(Limits.pullback φ.left f)›
  obtain ⟨z, hz, -⟩ := exists_lift_pullback φ f hx hx (Iso.refl _) Q
  obtain ⟨v, hv, -⟩ := exists_lift_pullback φ f hx hx (Iso.refl _) R
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut (fiber x)) z v
  refine ⟨σ, Subtype.ext (Over.OverMorphism.ext ?_)⟩
  obtain ⟨z', hz', h⟩ := exists_lift_pullback φ f hx hx σ.asIso Q
  obtain rfl : z' = z := (ConcreteCategory.bijective_of_isIso
    ((fiberCompInclIso x).hom.app ((pullback f).obj (ofHom φ.left)))).1
      (Over.OverMorphism.ext (hz'.trans hz.symm))
  rw [mapAutFiber_apply_asIso]
  exact (Limits.pullback.lift_fst _ _ _).symm.trans <|
    (congrArg (· ≫ Limits.pullback.fst φ.left f) (h.symm.trans ((congrArg (fun w ↦
      ((fiberCompInclIso x).hom.app ((pullback f).obj (ofHom φ.left)) w).left) hσ).trans hv))).trans
      (Limits.pullback.lift_fst _ _ _)

/-- The action of loops on a lift is locally constant. -/
theorem isLocallyConstant_liftsEquiv (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]
    {P : Over.mk y ⟶ X} (Q : {Q : Over.mk y ⟶ Y // Q ≫ φ = P}) :
    IsLocallyConstant fun σ : Aut (fiber P.left) ↦ liftsEquiv φ σ.asIso Q := by
  obtain ⟨w, rfl⟩ := (fiberEquivLifts φ P).surjective Q
  let : TopologicalSpace ((fiber P.left).obj (ofHom φ.left)) := ⊥
  have : DiscreteTopology ((fiber P.left).obj (ofHom φ.left)) := ⟨rfl⟩
  have h : Continuous fun σ : Aut (fiber P.left) ↦ σ • w :=
    continuous_id.smul continuous_const
  have e : (fun σ : Aut (fiber P.left) ↦ liftsEquiv φ σ.asIso (fiberEquivLifts φ P w)) =
      fiberEquivLifts φ P ∘ fun σ ↦ σ • w :=
    funext fun σ ↦ liftsEquiv_fiberEquivLifts φ σ.asIso w
  exact e ▸ ((IsLocallyConstant.iff_continuous _).2 h).comp _

end Lifts

section Field

open scoped Over

variable {k : Type u} [Field k] [Algebra k Ω] [IsGalois k Ω] {X Y : Over (Spec (.of k))}

/-- **The loop of a Galois automorphism at a rational point acts on lifts by the Galois action on
points.** Let `a` be a rational point of `X`, with geometric point `P`. For `σ ∈ Gal(Ω/k)`, the
image under `a` of the loop `σ` of `Spec k` sends a lift `Q` of `P` to a finite étale cover of `X`
to `σ • Q`. -/
theorem liftsEquiv_mapAutFiber_toAut (φ : Y ⟶ X) [IsFinite φ.left] [Etale φ.left]
    {a : Spec (.of k) ⟶ X.left} {P : Over.mk (Spec.algebraMap k Ω) ⟶ X}
    (ha : Spec.algebraMap k Ω ≫ a = P.left) (σ : Gal(Ω/k))
    (Q : {Q : Over.mk (Spec.algebraMap k Ω) ⟶ Y // Q ≫ φ = P}) :
    (liftsEquiv φ (mapAutFiber a ha (toAut (fiber (Spec.algebraMap k Ω)) _ σ)).asIso Q).val =
      σ • Q.val := by
  let c := Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))
  have key : ∀ {p : Spec (.of Ω) ⟶ X.left} (h : Spec.algebraMap k Ω ≫ a = p)
      (w : (fiber p).obj (ofHom φ.left)),
      ((fiberCompInclIso p).hom.app _ ((mapAutFiber a h
        (toAut (fiber (Spec.algebraMap k Ω)) _ σ)).asIso.hom.app _ w)).left =
          c ≫ ((fiberCompInclIso p).hom.app _ w).left := by
    rintro _ rfl w
    obtain ⟨z, rfl⟩ : ∃ z, (pullbackCompFiberIso a (Spec.algebraMap k Ω)).hom.app _ z = w :=
      ⟨_, FintypeCat.inv_hom_id_apply ((pullbackCompFiberIso a _).app _) w⟩
    rw [mapAutFiber_apply_asIso, mapFiberIso_hom_app]
    simp only [FintypeCat.comp_apply, ← Iso.app_hom, ← Iso.app_inv, FintypeCat.hom_inv_id_apply]
    simp only [Iso.app_hom]
    rw [fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left,
      fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left, toAut_hom_app_apply,
      fiberCompInclIso_hom_app_smul_left]
    exact Category.assoc _ _ _
  obtain ⟨w, rfl⟩ := (fiberEquivLifts φ P).surjective Q
  refine Over.OverMorphism.ext ?_
  rw [liftsEquiv_fiberEquivLifts, Over.pointGaloisAction_smul_left]
  exact key ha w

end Field

end TauCeti.FiniteEtaleScheme
