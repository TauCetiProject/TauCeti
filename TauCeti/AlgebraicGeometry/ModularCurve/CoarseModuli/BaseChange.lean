/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Representable

/-!
# Base change of coarse moduli schemes

Let `𝒫` be a moduli problem over `Ell/B`, let `p : B' ⟶ B` be a morphism of schemes, and let `𝒫'` be
the restriction of `𝒫` to `Ell/B'`. The coarse moduli schemes are related by a natural morphism
`M(𝒫') ⟶ M(𝒫)` over `p` (`CoarseModuliData.baseChangeMap`), and hence by a morphism
`M(𝒫') ⟶ M(𝒫) ×_B B'` (`CoarseModuliData.toPullback`). In general the latter is not an isomorphism.
This file proves that it is one, that is, that `M(𝒫')` is a fibre product
(`CoarseModuliData.isIso_toPullback_iff`), in each of the following cases:

1. `𝒫` is representable;
2. `𝒫` is relatively representable and affine over `Ell/B`, and `p` is flat;
3. `𝒫` is relatively representable and affine over `Ell/B`, and `6` is invertible on `B'`.

These are the first three cases of Katz–Mazur 8.1.6. In the third case nothing is assumed about `B`.
The fourth case, on quotients of representable problems affine over `Ell/B` by finite groups, is
`ModuliProblem.KatzMazurQuotientData.isPullback_baseChangeMap_of_representableBy`.

For the second and the third case, suppose first that some `N ≥ 3` is invertible on `B`. Then `M(𝒫)`
is the quotient of `V.base = 𝕄(𝒫, [Γ(N)]^naive)` by `GL₂(ℤ/N)`. The formation of this quotient
commutes with flat base change, and with every base change to a scheme on which the order of
`GL₂(ℤ/N)` is invertible, because the same is true for rings of invariants. So the base change of
`V.base ⟶ M(𝒫)` to `B'` is a coarse atlas for `𝒫'`
(`ModuliProblem.IsCoarseAtlas.restrict`).

In the second case, `B` is covered by `B[1/3]` and `B[1/4]`, and `M(𝒫)` is glued from the coarse
moduli schemes over these open subschemes. The assertion is therefore local on `B`. In the third
case, `p` factors through `B[1/3]`, and the order `48` of `GL₂(𝔽₃)` is invertible on `B'`.

## Main definitions

* `TauCeti.AlgebraicGeometry.CoarseModuliData.baseChangeMap`: the morphism `M(𝒫') ⟶ M(𝒫)` over `p`.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.toPullback`: the morphism `M(𝒫') ⟶ M(𝒫) ×_B B'`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsCoarseAtlas.restrict`: base change of a coarse atlas.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_of_representableBy`,
  `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_of_flat` and
  `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_of_isInvertibleOn_six`: the
  formation of the coarse moduli scheme commutes with base change in the three cases above.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isPullback_baseChangeMap_of_openCover`: whether it
  commutes with the base change `p : B' ⟶ B` can be tested on an open cover of `B'`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1.6.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B B' : Scheme.{u}} {P : ModuliProblem B}

namespace ModuliProblem

section Atlas

variable {V : EllObj B} {M M' : Scheme.{u}} {s : P.obj (op V)} {q : V.base ⟶ M} {f : M ⟶ B}
  {p : B' ⟶ B} {b : M' ⟶ M} {f' : M' ⟶ B'} {r : (V.pullback p).base ⟶ V.base}
  {q' : (V.pullback p).base ⟶ M'}

/- In this section `r` is the morphism of bases of `V.pullbackHom p`, typed with the base of
`V.pullback p` in place of the base of its image under `EllObj.map p`. The two are equal by
`EllObj.map_obj_base`, but `rw` does not identify them. -/

/-- The morphism of bases of the arrow of `Ell/B` attached to an arrow `k` to `V.pullback p`. -/
private theorem map_comp_pullbackHom_base (hr : (V.pullbackHom p).base = r) {W : EllObj B'}
    (k : W ⟶ V.pullback p) : ((EllObj.map p).map k ≫ V.pullbackHom p).base = k.base ≫ r :=
  -- `(EllObj.map p).obj W` has the same base as `W`, by `EllObj.map_obj_base`
  (EllObj.comp_base _ _).trans (congrArg (k.base ≫ ·) hr)

/-- If `q` is universal over `i ≫ b`, then its base change `q'` is universal over `i`. -/
private theorem isUniversalOver_restrict (hq : q ≫ f = V.structureMap)
    (hM : IsPullback b f' f p) (hr : (V.pullbackHom p).base = r) (h₁ : q' ≫ b = r ≫ q)
    (h₂ : q' ≫ f' = (V.pullback p).structureMap) {O : Scheme.{u}} {i : O ⟶ M'}
    (h : IsUniversalOver s q (i ≫ b)) :
    IsUniversalOver (P := P.restrict p) (V := V.pullback p) (P.map (V.pullbackHom p).op s)
      q' i := by
  refine isUniversalOver_iff.mpr fun Z g hg ↦ ?_
  have hsq : IsPullback r q' q b :=
    .of_bot (by rw [h₂, hq]; exact hr ▸ V.isPullback_pullbackHom_base p) h₁.symm hM
  let E := ((IsPullback.of_hasPullback q' i).flip.paste_vert hsq.flip).flip.isoPullback
  have hE₁ : E.hom ≫ pullback.fst q (i ≫ b) = pullback.fst q' i ≫ r :=
    IsPullback.isoPullback_hom_fst _
  have hE₂ : E.hom ≫ pullback.snd q (i ≫ b) = pullback.snd q' i := IsPullback.isoPullback_hom_snd _
  have key (φ : O ⟶ Z) :
      pullback.snd q (i ≫ b) ≫ φ = E.inv ≫ g ↔ pullback.snd q' i ≫ φ = g := by
    rw [Iso.eq_inv_comp, reassoc_of% hE₂]
  have hlift {S : Scheme.{u}} {x : S ⟶ V.base} {y : S ⟶ (V.pullback p).base} {c : S ⟶ O}
      (hyx : y ≫ r = x) (hx : x ≫ q = c ≫ i ≫ b) (hy : y ≫ q' = c ≫ i) :
      pullback.lift x c hx ≫ E.inv ≫ g = pullback.lift y c hy ≫ g := by
    have hxy : pullback.lift x c hx = pullback.lift y c hy ≫ E.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hE₁, pullback.lift_fst, pullback.lift_fst_assoc, hyx]
      · rw [Category.assoc, hE₂, pullback.lift_snd, pullback.lift_snd]
    rw [hxy, Category.assoc, E.hom_inv_id_assoc]
  simp only [← key]
  refine isUniversalOver_iff.mp h (E.inv ≫ g) fun {W} k l c hk hl hkl ↦ ?_
  -- `W` is an object of `Ell/B'` through `c`
  obtain ⟨S, t, C⟩ := W
  -- the base of `⟨S, t, C⟩` is `S`, by definition
  change S ⟶ O at c
  obtain rfl : (c ≫ i ≫ f') ≫ p = t := by
    refine Eq.trans ?_ k.base_structureMap
    rw [← hq, reassoc_of% hk, hM.w]
    simp only [Category.assoc]
  let W' : EllObj B' := ⟨S, c ≫ i ≫ f', C⟩
  let a (m : (EllObj.map p).obj W' ⟶ V) : W' ⟶ V.pullback p :=
    (EllObj.pullbackHomEquiv p W' V).symm m
  have ha (m : (EllObj.map p).obj W' ⟶ V) : (EllObj.map p).map (a m) ≫ V.pullbackHom p = m :=
    EllObj.map_pullbackHomEquiv_symm_comp_pullbackHom p m
  have har (m : (EllObj.map p).obj W' ⟶ V) : (a m).base ≫ r = m.base := by
    rw [← map_comp_pullbackHom_base hr, ha]
  have hac (m : (EllObj.map p).obj W' ⟶ V) (hm : m.base ≫ q = c ≫ i ≫ b) :
      (a m).base ≫ q' = c ≫ i := by
    refine hM.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, reassoc_of% har]
      exact hm
    · rw [Category.assoc, Category.assoc, h₂, (a m).base_structureMap]
  have hkl' := hg (a k) (a l) c (hac k hk) (hac l hl)
    ((restrict_map_pullbackHomEquiv_symm p (X := W') k s).trans
      (hkl.trans (restrict_map_pullbackHomEquiv_symm p (X := W') l s).symm))
  exact (hlift (har k) hk (hac k hk)).trans (hkl'.trans (hlift (har l) hl (hac l hl)).symm)

/-- Every level structure for the restriction of `P` is fppf locally a pullback of the pullback of
`s` to the base change of `V`. -/
private theorem isFppfLocallyPullback_restrict {X : EllObj B'} {α : (P.restrict p).obj (op X)}
    (h : IsFppfLocallyPullback s (X := (EllObj.map p).obj X) α) :
    IsFppfLocallyPullback (P := P.restrict p) (V := V.pullback p)
      (P.map (V.pullbackHom p).op s) α := by
  obtain ⟨𝒰, h𝒰⟩ := (isFppfLocallyPullback_iff s _).mp h
  refine (isFppfLocallyPullback_iff _ α).mpr ⟨𝒰, fun j ↦ ?_⟩
  obtain ⟨k, hk⟩ := h𝒰 j
  let T : Over X.base := Over.mk (𝒰.f j)
  let e := (X.baseChangeFunctorCompMapIso p).hom.app T
  refine ⟨(EllObj.pullbackHomEquiv p _ V).symm (e ≫ k), ?_⟩
  calc _ = P.map (e ≫ k).op s := restrict_map_pullbackHomEquiv_symm p _ _
    _ = P.map e.op (P.map k.op s) := Functor.map_comp_apply P k.op e.op s
    _ = P.map e.op (P.map (((EllObj.map p).obj X).baseChangeFunctorHom T).op α) :=
      congrArg (P.map e.op) hk
    _ = P.map (e ≫ ((EllObj.map p).obj X).baseChangeFunctorHom T).op α :=
      (Functor.map_comp_apply P _ e.op α).symm
    _ = P.map ((EllObj.map p).map (X.baseChangeFunctorHom T)).op α :=
      congrArg (fun m ↦ P.map m.op α)
        (X.baseChangeFunctorCompMapIso_hom_app_comp_baseChangeFunctorHom p T)

/-- Points `x` and `y` of the base change of `V` with the same image in `M` and in `B'` lift to a
point of the base change of some `W` with two arrows to `V` along which `s` has the same
pullback. -/
private theorem exists_lifts_restrict (h : IsCoarseAtlas s q f) (hr : (V.pullbackHom p).base = r)
    {K : Type u} [Field K] [IsAlgClosed K] {x y : Spec (.of K) ⟶ (V.pullback p).base}
    (hxy : x ≫ r ≫ q = y ≫ r ≫ q)
    (hxy' : x ≫ (V.pullback p).structureMap = y ≫ (V.pullback p).structureMap) :
    ∃ (W : EllObj B') (k l : W ⟶ V.pullback p) (e : Spec (.of K) ⟶ W.base),
      (P.restrict p).map k.op (P.map (V.pullbackHom p).op s) =
        (P.restrict p).map l.op (P.map (V.pullbackHom p).op s) ∧
        e ≫ k.base = x ∧ e ≫ l.base = y := by
  have hV : IsPullback r (V.pullback p).structureMap V.structureMap p :=
    hr ▸ V.isPullback_pullbackHom_base p
  obtain ⟨W, k, l, e, hkl, hk, hl⟩ := h.exists_lifts (x := x ≫ r) (y := y ≫ r)
    (by rw [Category.assoc, Category.assoc, hxy])
  obtain ⟨w, hw⟩ : ∃ w : (W.pullback p).base ⟶ W.base, (W.pullbackHom p).base = w := ⟨_, rfl⟩
  have hW : IsPullback w (W.pullback p).structureMap W.structureMap p :=
    hw ▸ W.isPullback_pullbackHom_base p
  let e' := hW.lift e (x ≫ (V.pullback p).structureMap) (by
    rw [← k.base_structureMap, reassoc_of% hk, hV.w, Category.assoc])
  let a (m : W ⟶ V) : W.pullback p ⟶ V.pullback p := (EllObj.pullbackFunctor p).map m
  have ha (m : W ⟶ V) : (EllObj.map p).map (a m) ≫ V.pullbackHom p = W.pullbackHom p ≫ m :=
    EllObj.map_pullbackFunctor_map_comp_pullbackHom p m
  have har (m : W ⟶ V) : (a m).base ≫ r = w ≫ m.base := by
    rw [← map_comp_pullbackHom_base hr, ha, EllObj.comp_base, hw]
    -- `(EllObj.map p).obj (W.pullback p)` has the same base as `W.pullback p`
    rfl
  have hz {z : Spec (.of K) ⟶ (V.pullback p).base} {m : W ⟶ V} (hm : e ≫ m.base = z ≫ r)
      (hz' : z ≫ (V.pullback p).structureMap = x ≫ (V.pullback p).structureMap) :
      e' ≫ (a m).base = z := by
    refine hV.hom_ext ?_ ?_
    · rw [Category.assoc, har, hW.lift_fst_assoc, hm]
    · rw [Category.assoc, (a m).base_structureMap, hW.lift_snd, hz']
  refine ⟨W.pullback p, a k, a l, e', ?_, hz hk rfl, hz hl hxy'.symm⟩
  rw [restrict_map_pullbackHom, restrict_map_pullbackHom, ha, ha, op_comp, op_comp,
    Functor.map_comp_apply, Functor.map_comp_apply, hkl]

/-- **Base change of a coarse atlas.** Let `q : V.base ⟶ M` be a coarse atlas for `𝒫`, let `M'` be
the base change of `M` along `p : B' ⟶ B`, with projection `b : M' ⟶ M`, and let `q'` be the base
change of `q`. If `q` is universal over `i ≫ b` for every open subscheme `i : O ⟶ M'`, then `q'` is
a coarse atlas for the restriction of `𝒫` to `Ell/B'`. -/
theorem IsCoarseAtlas.restrict (h : IsCoarseAtlas s q f) (hM : IsPullback b f' f p)
    (h₁ : q' ≫ b = (V.pullbackHom p).base ≫ q) (h₂ : q' ≫ f' = (V.pullback p).structureMap)
    (hu : ∀ {O : Scheme.{u}} (i : O ⟶ M') [IsOpenImmersion i], IsUniversalOver s q (i ≫ b)) :
    IsCoarseAtlas (P := P.restrict p) (V := V.pullback p) (P.map (V.pullbackHom p).op s) q' f' := by
  obtain ⟨r, hr⟩ : ∃ r : (V.pullback p).base ⟶ V.base, (V.pullbackHom p).base = r := ⟨_, rfl⟩
  replace h₁ : q' ≫ b = r ≫ q := h₁.trans (congrArg (· ≫ q) hr)
  have hV : IsPullback r (V.pullback p).structureMap V.structureMap p :=
    hr ▸ V.isPullback_pullbackHom_base p
  exact {
    comp_structureMap := h₂
    isFppfLocallyPullback X α := isFppfLocallyPullback_restrict (h.isFppfLocallyPullback _ α)
    base_comp_eq {W} k l hkl := by
      rw [restrict_map_pullbackHom, restrict_map_pullbackHom] at hkl
      have := h.base_comp_eq _ _ hkl
      rw [map_comp_pullbackHom_base hr, map_comp_pullbackHom_base hr] at this
      refine hM.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, h₁]
        exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
      · rw [Category.assoc, Category.assoc, h₂, k.base_structureMap, l.base_structureMap]
    isUniversalOver i _ := isUniversalOver_restrict h.comp_structureMap hM hr h₁ h₂ (hu i)
    exists_comp_eq t := by
      obtain ⟨x, hx⟩ := h.exists_comp_eq (t ≫ b)
      have hxt : x ≫ V.structureMap = (t ≫ f') ≫ p := by
        rw [← h.comp_structureMap, reassoc_of% hx, hM.w, Category.assoc]
      refine ⟨hV.lift x (t ≫ f') hxt, hM.hom_ext ?_ ?_⟩
      · rw [Category.assoc, h₁, hV.lift_fst_assoc, hx]
      · rw [Category.assoc, h₂, hV.lift_snd]
    exists_lifts {K _ _ x y} hxy := by
      exact exists_lifts_restrict h hr (by rw [← h₁, reassoc_of% hxy])
        (by rw [← h₂, reassoc_of% hxy]) }

end Atlas

end ModuliProblem

namespace CoarseModuliData

variable {p : B' ⟶ B} {P' : ModuliProblem B'}

section BaseChangeMap

variable (C' : CoarseModuliData P') (C : CoarseModuliData P) (φ : P' ⟶ P.restrict p)

variable {C φ} in
private theorem classify_map_app_natural {X Y : EllObj B'} (f : X ⟶ Y) (α : P'.obj (op Y)) :
    C.classify ((EllObj.map p).obj X) (φ.app (op X) (P'.map f.op α)) =
      f.base ≫ C.classify ((EllObj.map p).obj Y) (φ.app (op Y) α) := by
  rw [NatTrans.naturality_apply]
  exact C.classify_natural ((EllObj.map p).map f) _

/-- **The base change map of coarse moduli schemes.** Let `𝒫'` be a moduli problem over `Ell/B'`
with a morphism `φ` to the restriction of `𝒫` along `p : B' ⟶ B`. The induced morphism
`M(𝒫') ⟶ M(𝒫)` over `p` sends the point classifying `α` to the point classifying `φ(α)`. -/
noncomputable def baseChangeMap : C'.M ⟶ C.M :=
  C'.desc (fun X α ↦ C.classify ((EllObj.map p).obj X) (φ.app (op X) α)) classify_map_app_natural

/-- The defining property of `baseChangeMap`. -/
@[reassoc (attr := simp)]
theorem classify_baseChangeMap (X : EllObj B') (α : P'.obj (op X)) :
    C'.classify X α ≫ C'.baseChangeMap C φ =
      C.classify ((EllObj.map p).obj X) (φ.app (op X) α) :=
  C'.classify_desc _ classify_map_app_natural X α

/-- The base change map lies over `p`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_structureMap :
    C'.baseChangeMap C φ ≫ C.structureMap = C'.structureMap ≫ p :=
  C'.hom_ext fun X α ↦ by
    rw [classify_baseChangeMap_assoc, C'.classify_over_assoc]
    exact C.classify_over _ _

/-- Base change maps are compatible with morphisms of moduli problems over `Ell/B'`. -/
@[reassoc (attr := simp)]
theorem map_comp_baseChangeMap {P'' : ModuliProblem B'} (C'' : CoarseModuliData P'')
    (ψ : P'' ⟶ P') :
    C''.map C' ψ ≫ C'.baseChangeMap C φ = C''.baseChangeMap C (ψ ≫ φ) :=
  C''.hom_ext fun X α ↦ by
    rw [classify_map_assoc, classify_baseChangeMap, classify_baseChangeMap, NatTrans.comp_app_apply]

/-- Base change maps are compatible with morphisms of moduli problems over `Ell/B`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_map {Q : ModuliProblem B} (D : CoarseModuliData Q) (χ : P ⟶ Q) :
    C'.baseChangeMap C φ ≫ C.map D χ =
      C'.baseChangeMap D (φ ≫ Functor.whiskerLeft (EllObj.map p).op χ) :=
  C'.hom_ext fun X α ↦ by
    rw [classify_baseChangeMap_assoc, classify_baseChangeMap]
    exact C.classify_map D χ _ _

/-- The base change maps along `q : B'' ⟶ B'` and `p : B' ⟶ B` compose to the base change map along
the composite of `q` and `p`. -/
theorem baseChangeMap_comp_baseChangeMap {B'' : Scheme.{u}} {q : B'' ⟶ B'} {r : B'' ⟶ B}
    (h : q ≫ p = r) {P'' : ModuliProblem B''} (C'' : CoarseModuliData P'')
    (ψ : P'' ⟶ P'.restrict q) :
    C''.baseChangeMap C' ψ ≫ C'.baseChangeMap C φ =
      C''.baseChangeMap C
        (ψ ≫ Functor.whiskerLeft (EllObj.map q).op φ ≫ (P.restrictCompIso h).hom) :=
  C''.hom_ext fun X α ↦ by
    rw [classify_baseChangeMap_assoc, classify_baseChangeMap, NatTrans.comp_app, NatTrans.comp_app,
      ModuliProblem.restrictCompIso_hom_app]
    let β : P.obj (op ((EllObj.map p).obj ((EllObj.map q).obj X))) := φ.app _ (ψ.app (op X) α)
    let c := (EllObj.mapCompIso h).inv.app X
    have hc : c.base = 𝟙 X.base := EllObj.mapCompIso_inv_app_base h X
    refine (C'.classify_baseChangeMap C φ _ _).trans (.trans ?_ (C.classify_natural c β).symm)
    rw [hc]
    exact (Category.id_comp _).symm

/-- The morphism `M(𝒫') ⟶ M(𝒫) ×_B B'` induced by a morphism `φ` from `𝒫'` to the restriction of
`𝒫` along `p : B' ⟶ B`. -/
noncomputable def toPullback : C'.M ⟶ pullback C.structureMap p :=
  pullback.lift (C'.baseChangeMap C φ) C'.structureMap (C'.baseChangeMap_structureMap C φ)

/-- The first component of `toPullback` is the base change map. -/
@[reassoc (attr := simp)]
theorem toPullback_fst :
    C'.toPullback C φ ≫ pullback.fst C.structureMap p = C'.baseChangeMap C φ :=
  pullback.lift_fst _ _ _

/-- The morphism `toPullback` is a morphism over `B'`. -/
@[reassoc (attr := simp)]
theorem toPullback_snd : C'.toPullback C φ ≫ pullback.snd C.structureMap p = C'.structureMap :=
  pullback.lift_snd _ _ _

/-- The morphism `M(𝒫') ⟶ M(𝒫) ×_B B'` is an isomorphism exactly when `M(𝒫')` is a fibre product
through the base change map. -/
theorem isIso_toPullback_iff : IsIso (C'.toPullback C φ) ↔
    IsPullback (C'.baseChangeMap C φ) C'.structureMap C.structureMap p :=
  ⟨fun _ ↦ .of_iso_pullback ⟨C'.baseChangeMap_structureMap C φ⟩ (asIso (C'.toPullback C φ))
    (C'.toPullback_fst C φ) (C'.toPullback_snd C φ), fun h ↦ by
      rw [show C'.toPullback C φ = h.isoPullback.hom from pullback.hom_ext (by simp) (by simp)]
      infer_instance⟩

end BaseChangeMap

/-- Whether the formation of the coarse moduli scheme of `𝒫` commutes with the base change `p` does
not depend on the choice of the coarse moduli data, nor on the problem `𝒫'` isomorphic to the
restriction of `𝒫`. -/
theorem isPullback_baseChangeMap_congr {P₁ P₂ : ModuliProblem B'} {C₁' : CoarseModuliData P₁}
    {C₁ : CoarseModuliData P} {e₁ : P₁ ≅ P.restrict p}
    (h : IsPullback (C₁'.baseChangeMap C₁ e₁.hom) C₁'.structureMap C₁.structureMap p)
    (C₂' : CoarseModuliData P₂) (C₂ : CoarseModuliData P) (e₂ : P₂ ≅ P.restrict p) :
    IsPullback (C₂'.baseChangeMap C₂ e₂.hom) C₂'.structureMap C₂.structureMap p := by
  refine h.of_iso (C₁'.mapIso C₂' (e₁ ≪≫ e₂.symm)) (C₁.mapIso C₂ (Iso.refl P)) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · refine C₁'.hom_ext fun X α ↦ ?_
    simp only [mapIso_hom, Iso.refl_hom, baseChangeMap_comp_map, map_comp_baseChangeMap,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.whiskerLeft_id']
  · simp
  · simp
  · simp

end CoarseModuliData

section Commutes

/-- The formation of the coarse moduli scheme of `𝒫` commutes with the base change `p`. By
`CoarseModuliData.isPullback_baseChangeMap_congr`, one choice of coarse moduli data suffices. -/
private def CommutesWithBaseChange (P : ModuliProblem B) (p : B' ⟶ B) : Prop :=
  ∃ (P' : ModuliProblem B') (e : P' ≅ P.restrict p) (C' : CoarseModuliData P')
    (C : CoarseModuliData P),
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p

variable {p : B' ⟶ B} {B'' : Scheme.{u}} {q : B'' ⟶ B'} {r : B'' ⟶ B}

private theorem CommutesWithBaseChange.comp (hp : CommutesWithBaseChange P p)
    (hq : CommutesWithBaseChange (P.restrict p) q) (h : q ≫ p = r) :
    CommutesWithBaseChange P r := by
  obtain ⟨P', e, C', C, hC⟩ := hp
  obtain ⟨P'', e', C'', D', hD⟩ := hq
  refine ⟨P'', e' ≪≫ P.restrictCompIso h, C'', C, ?_⟩
  have := hD.paste_horiz
    (CoarseModuliData.isPullback_baseChangeMap_congr hC D' C (Iso.refl _))
  rw [CoarseModuliData.baseChangeMap_comp_baseChangeMap _ _ _ h] at this
  subst h
  simpa using this

/-- Commuting with the base change `p : B' ⟶ B` can be tested on an open cover of `B'`. -/
private theorem CommutesWithBaseChange.of_openCover (𝒰 : B'.OpenCover) (C : CoarseModuliData P)
    (C' : CoarseModuliData (P.restrict p))
    (h𝒰 : ∀ i, CommutesWithBaseChange (P.restrict p) (𝒰.f i))
    (h : ∀ i, CommutesWithBaseChange P (𝒰.f i ≫ p)) : CommutesWithBaseChange P p := by
  refine ⟨_, Iso.refl _, C', C, (Scheme.isPullback_of_openCover _ _ _ _ 𝒰 fun i ↦ ?_).flip⟩
  obtain ⟨P', e, C₁, C₁', h₁⟩ := h𝒰 i
  obtain ⟨_, _, _, _, h₂⟩ := h i
  replace h₁ := CoarseModuliData.isPullback_baseChangeMap_congr h₁ C₁ C' e
  replace h₂ := CoarseModuliData.isPullback_baseChangeMap_congr h₂ C₁ C
    (e ≪≫ P.restrictCompIso rfl)
  refine h₂.flip.of_iso h₁.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact h₁.isoPullback_hom_snd.symm
  · rw [Iso.refl_hom, Category.comp_id]
    refine Eq.trans ?_ (h₁.isoPullback_hom_fst_assoc _).symm
    rw [CoarseModuliData.baseChangeMap_comp_baseChangeMap _ _ _ rfl]
    simp
  · simp
  · simp

variable (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom)

include hD

/-- The case where some `N ≥ 3` is invertible on `B`: the coarse moduli scheme is a quotient by
`GL₂(ℤ/N)`. -/
private theorem commutesWithBaseChange_of_natCast_ne_zero {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hp : Flat p ∨ Scheme.IsInvertibleOn (Nat.card (GL (Fin 2) (ZMod N))) B') :
    CommutesWithBaseChange P p := by
  obtain ⟨V, s, M, q, f, h, -, hu⟩ :=
    ModuliProblem.exists_isCoarseAtlas_of_natCast_ne_zero h3 hN D hD
  have hM := IsPullback.of_hasPullback f p
  obtain ⟨q', h₁, h₂⟩ : ∃ q' : (V.pullback p).base ⟶ pullback f p,
      q' ≫ pullback.fst f p = (V.pullbackHom p).base ≫ q ∧
        q' ≫ pullback.snd f p = (V.pullback p).structureMap :=
    ⟨hM.lift _ _ ((Category.assoc _ _ _).trans
      ((congrArg _ h.comp_structureMap).trans (V.pullbackHom p).base_structureMap)),
      hM.lift_fst _ _ _, hM.lift_snd _ _ _⟩
  have h' := h.restrict hM h₁ h₂ fun {O} i _ ↦ hu (hp.imp
    (fun (_ : Flat p) ↦ inferInstance)
    fun (_ : Scheme.IsInvertibleOn _ B') ↦ .of_hom (i ≫ pullback.snd f p))
  refine ⟨_, Iso.refl _, h'.coarseModuliData, h.coarseModuliData, ?_⟩
  have hb : h'.coarseModuliData.baseChangeMap h.coarseModuliData (𝟙 _) = pullback.fst f p := by
    refine (h'.coarseModuliData.epi_classify h'.isFppfLocallyPullback).left_cancellation _ _ ?_
    rw [CoarseModuliData.classify_baseChangeMap, NatTrans.id_app, types_id_apply]
    exact (h.classify_map (V.pullbackHom p)).trans
      (h₁.symm.trans (congrArg (· ≫ _) h'.classify_self).symm)
  rw [Iso.refl_hom, hb]
  exact hM

/-- The case of the open subschemes `B[1/3]` and `B[1/4]`. -/
private theorem commutesWithBaseChange_basicOpen (N : ℕ) (hN : N = 3 ∨ N = 4) :
    CommutesWithBaseChange P (B.basicOpen (N : Γ(B, ⊤))).ι := by
  obtain ⟨C, C₁, C₂, ι₁, ι₂, -, e₁, e₂, h₁, h₂⟩ :=
    ModuliProblem.exists_isPullback_basicOpen_three_four D hD
  obtain rfl | rfl := hN
  · refine ⟨_, Iso.refl _, C₁, C, ?_⟩
    rwa [show C₁.baseChangeMap C _ = ι₁ from C₁.hom_ext fun X α ↦ by
      rw [h₁, CoarseModuliData.classify_baseChangeMap, Iso.refl_hom, NatTrans.id_app,
        types_id_apply]]
  · refine ⟨_, Iso.refl _, C₂, C, ?_⟩
    rwa [show C₂.baseChangeMap C _ = ι₂ from C₂.hom_ext fun X α ↦ by
      rw [h₂, CoarseModuliData.classify_baseChangeMap, Iso.refl_hom, NatTrans.id_app,
        types_id_apply]]

/-- The flat case, by reduction to the open subschemes `B[1/3]` and `B[1/4]`. -/
private theorem commutesWithBaseChange_of_flat [Flat p] : CommutesWithBaseChange P p := by
  obtain ⟨C, _⟩ := ModuliProblem.exists_coarseModuliData D hD
  obtain ⟨C', _⟩ := ModuliProblem.exists_coarseModuliData (D.restrict p) (hD.restrict p)
  let N (b : Bool) : ℕ := cond b 3 4
  have hN (b : Bool) : N b = 3 ∨ N b = 4 := by cases b <;> simp [N]
  let U (b : Bool) : B'.Opens := B'.basicOpen (N b : Γ(B', ⊤))
  let 𝒰 : B'.OpenCover := B'.openCoverOfIsOpenCover U (by
    rw [TopologicalSpace.IsOpenCover, iSup_bool_eq]
    exact B'.basicOpen_natCast_sup_basicOpen_natCast_eq_top (m := 3) (n := 4) (by norm_num))
  refine .of_openCover 𝒰 C C' (fun b ↦ ?_) fun b ↦ ?_
  · exact commutesWithBaseChange_basicOpen (D.restrict p) (hD.restrict p) (N b) (hN b)
  · let p' := p.resLE (B.basicOpen (N b : Γ(B, ⊤))) (U b) (p.preimage_basicOpen_natCast (N b)).ge
    exact (commutesWithBaseChange_basicOpen D hD (N b) (hN b)).comp
      (commutesWithBaseChange_of_natCast_ne_zero (p := p') (N := N b) (D.restrict _) (hD.restrict _)
        (by have := hN b; omega) B.natCast_residueField_basicOpen_natCast_ne_zero
        (.inl inferInstance)) (p.resLE_comp_ι _)

/-- The case where `6` is invertible on `B'`: here `p` factors through `B[1/3]`. -/
private theorem commutesWithBaseChange_of_isInvertibleOn_six [Scheme.IsInvertibleOn 6 B'] :
    CommutesWithBaseChange P p := by
  have h3 : Scheme.IsInvertibleOn 3 B' := .of_dvd (n := 6) (by norm_num)
  have h48 : Scheme.IsInvertibleOn (Nat.card (GL (Fin 2) (ZMod 3))) B' := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcard : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
      (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by simp [Fin.prod_univ_two])
    have h36 := (Scheme.isInvertibleOn_mul_iff (X := B') 6 6).mpr ⟨‹_›, ‹_›⟩
    have := (Scheme.isInvertibleOn_mul_iff (X := B') (6 * 6) (6 * 6)).mpr ⟨h36, h36⟩
    rw [hcard]
    exact .of_dvd (n := 6 * 6 * (6 * 6)) (by norm_num)
  let U := B.basicOpen ((3 : ℕ) : Γ(B, ⊤))
  have hU : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact Scheme.mem_basicOpen_natCast_iff.mpr (p.natCast_residueField_ne_zero_iff.mp
      ((Scheme.isInvertibleOn_iff_forall_residueField_ne_zero 3 B').mp h3 x))
  exact (commutesWithBaseChange_basicOpen D hD 3 (.inl rfl)).comp
    (commutesWithBaseChange_of_natCast_ne_zero (D.restrict _) (hD.restrict _) le_rfl
      B.natCast_residueField_basicOpen_natCast_ne_zero (.inr h48))
    (IsOpenImmersion.lift_fac U.ι p hU)

end Commutes

namespace CoarseModuliData

variable {p : B' ⟶ B} {P' : ModuliProblem B'}

/-- **Base change of coarse moduli schemes for a representable problem** (Katz–Mazur 8.1.6, case 1).
If `𝒫` is representable, then the formation of its coarse moduli scheme commutes with every base
change. -/
theorem isPullback_baseChangeMap_of_representableBy {U : EllObj B} (R : P.RepresentableBy U)
    (C' : CoarseModuliData P') (C : CoarseModuliData P) (e : P' ≅ P.restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  obtain ⟨r, hr⟩ : ∃ r : (U.pullback p).base ⟶ U.base, (U.pullbackHom p).base = r := ⟨_, rfl⟩
  let R' := (ModuliProblem.restrictRepresentableBy p R).ofIso e.symm
  have := C.isIso_classify_homEquiv_id R
  have := C'.isIso_classify_homEquiv_id R'
  have he : P.map (U.pullbackHom p).op (R.homEquiv (𝟙 U)) =
      e.hom.app (op (U.pullback p)) (R'.homEquiv (𝟙 _)) := by
    rw [← R.homEquiv_eq]
    refine .trans ?_ (ModuliProblem.homEquiv_map_comp_pullbackHom p R e.symm (𝟙 _))
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hU : IsPullback r (U.pullback p).structureMap U.structureMap p :=
    hr ▸ U.isPullback_pullbackHom_base p
  refine hU.of_iso
    (asIso (C'.classify _ (R'.homEquiv (𝟙 _)))) (asIso (C.classify _ (R.homEquiv (𝟙 _))))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [asIso_hom, asIso_hom, C'.classify_baseChangeMap, ← hr]
    exact (C.classify_natural (U.pullbackHom p) _).symm.trans (congrArg (C.classify _) he)
  · exact (Category.comp_id _).trans (C'.classify_over _ _).symm
  · simp
  · simp

/-- **Flat base change of coarse moduli schemes** (Katz–Mazur 8.1.6, case 2). Let `𝒫` be a
relatively representable moduli problem over `Ell/B` which is affine over `Ell/B`, and let
`p : B' ⟶ B` be flat. Then `M(𝒫')` is the base change of `M(𝒫)` along `p`, where `𝒫'` is the
restriction of `𝒫` to `Ell/B'`. -/
theorem isPullback_baseChangeMap_of_flat [Flat p] (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) (C' : CoarseModuliData P') (C : CoarseModuliData P)
    (e : P' ≅ P.restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  obtain ⟨_, _, _, _, h⟩ := commutesWithBaseChange_of_flat (p := p) D hD
  exact isPullback_baseChangeMap_congr h C' C e

/-- **Base change of coarse moduli schemes is local on the new base.** Let `𝒫` be a relatively
representable moduli problem over `Ell/B` which is affine over `Ell/B`, let `p : B' ⟶ B` be a
morphism and let `𝒰` be an open cover of `B'`. If the formation of the coarse moduli scheme of `𝒫`
commutes with the base change to every member of `𝒰`, then it commutes with the base change `p`. -/
theorem isPullback_baseChangeMap_of_openCover (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom)
    (𝒰 : B'.OpenCover) (C' : CoarseModuliData P') (C : CoarseModuliData P) (e : P' ≅ P.restrict p)
    (C₁ : ∀ i, CoarseModuliData (P.restrict (𝒰.f i ≫ p)))
    (h : ∀ i, IsPullback ((C₁ i).baseChangeMap C (𝟙 _)) (C₁ i).structureMap C.structureMap
      (𝒰.f i ≫ p)) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  obtain ⟨D', _⟩ := ModuliProblem.exists_coarseModuliData (D.restrict p) (hD.restrict p)
  obtain ⟨_, _, _, _, h⟩ := CommutesWithBaseChange.of_openCover (p := p) 𝒰 C D'
    (fun i ↦ commutesWithBaseChange_of_flat (D.restrict p) (hD.restrict p))
    fun i ↦ ⟨_, Iso.refl _, C₁ i, C, h i⟩
  exact isPullback_baseChangeMap_congr h C' C e

/-- **Base change of coarse moduli schemes where `6` is invertible** (Katz–Mazur 8.1.6, case 3). Let
`𝒫` be a relatively representable moduli problem over `Ell/B` which is affine over `Ell/B`, and let
`p : B' ⟶ B` be a morphism, not necessarily flat, such that `6` is invertible on `B'`. Then `M(𝒫')`
is the base change of `M(𝒫)` along `p`, where `𝒫'` is the restriction of `𝒫` to `Ell/B'`. -/
theorem isPullback_baseChangeMap_of_isInvertibleOn_six [Scheme.IsInvertibleOn 6 B']
    (D : P.RelRepData) (hD : D.HasProperty @IsAffineHom) (C' : CoarseModuliData P')
    (C : CoarseModuliData P) (e : P' ≅ P.restrict p) :
    IsPullback (C'.baseChangeMap C e.hom) C'.structureMap C.structureMap p := by
  obtain ⟨_, _, _, _, h⟩ := commutesWithBaseChange_of_isInvertibleOn_six (p := p) D hD
  exact isPullback_baseChangeMap_congr h C' C e

end CoarseModuliData

end TauCeti.AlgebraicGeometry
