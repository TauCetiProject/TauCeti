/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
public import TauCeti.CategoryTheory.Yoneda

/-!
# Lifting level structures along a morphism of moduli problems

Let `φ : 𝒫 ⟶ 𝒬` be a morphism of relatively representable moduli problems over `Ell/B`, and let
`β` be a `𝒬`-structure on an object `X = (E/S)`. The `𝒫`-structures on the base changes `E_T` which
`φ` sends to the pull-back of `β` are represented by a scheme over `S`: the fibre of
`𝒫_{E/S} ⟶ 𝒬_{E/S}` over the section of `𝒬_{E/S}` which classifies `β` (`RelRepData.lifts`,
`RelRepData.liftsEquiv`). As a base change of `𝒫_{E/S} ⟶ 𝒬_{E/S}`, it is for example étale over `S`
when `𝒫_{E/S}` and `𝒬_{E/S}` are, and finite over `S` when `𝒫_{E/S}` is finite and `𝒬_{E/S}` is
separated (`RelRepData.lifts_hom_mem`).

Suppose now that `𝒬` is represented by an object `U` of `Ell/B`, with universal `𝒬`-structure `β`.
A `𝒫`-structure `α` on `X` determines the arrow `X ⟶ U` classifying `φ(α)`, and `α` is then a lift
of the pull-back of `β`. Hence `𝒫` is represented by the base change of `U` to the scheme of lifts
of `β` (`RelRepData.liftsRepresentableBy`). So a relatively representable problem with a morphism to
a representable one is representable, without any descent of elliptic curves. For example
`[Γ(N)] ⟶ [Γ₁(N)]` reduces the representability of `[Γ(N)]` to that of `[Γ₁(N)]`.

Conversely, if `𝒬` is relatively representable and the lifts to `𝒫` of the universal `𝒬`-structures
are represented by schemes `Z X` over `𝒬_{E/S}`, then `𝒫` is relatively representable, by the
schemes `Z X` over `S` (`RelRepData.ofLifts`). This constructs the representing schemes of a level
structure given in two steps, the second depending on the first.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.lifts D D' φ β`: the scheme over `S` of
  `𝒫`-structures lifting the `𝒬`-structure `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.classifyingSection D' β`: the section of
  `𝒬_{E/S}` which classifies `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.liftsEquiv`: its functor of points.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universalLift`: the universal lift of `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.liftsRepresentableBy`: if `𝒬` is represented
  by `U`, then `𝒫` is represented by the base change of `U` to the scheme of lifts of the universal
  `𝒬`-structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.fibreRepresentableBy`: an object representing the pairs
  of a `𝒫`-structure and an arrow to `X` represents the fibre of `𝒫` over `X`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.ofLifts`: relative representability of `𝒫`
  from that of `𝒬` and schemes of lifts of the universal `𝒬`-structures.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.lifts_hom_mem_of_mapRep_left` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.lifts_hom_mem`: properties of the scheme of
  lifts over `S`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.app_liftsRepresentableBy_homEquiv`: the
  projection to `U` classifies the image under `φ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.homOfNatTrans_base_mem`: properties of the
  morphism between the bases of any two objects representing `𝒫` and `𝒬`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.2 and 4.3 (relatively representable and simultaneous
  moduli problems).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B}

namespace RelRepData

/-! ### The scheme of lifts of a level structure -/

variable (D : P.RelRepData) (D' : Q.RelRepData) (φ : P ⟶ Q) {X : EllObj B} (β : Q.obj (op X))

/-- The section of `𝒬_{E/S}` over `S` which classifies a `𝒬`-structure `β` on `X = (E/S)`. -/
noncomputable def classifyingSection : 𝟙_ (Over X.base) ⟶ D'.rep X :=
  -- the values of `Q.fibre X` are those of `Q` on base changes, by definition of `fibre`
  (D'.representableBy X).homEquiv.symm (Q.map (X.baseChangeFunctorHom (𝟙_ (Over X.base))).op β)

/-- The section `classifyingSection D' β` classifies the pull-back of `β` along the identity of the
base. -/
theorem homEquiv_classifyingSection : (D'.representableBy X).homEquiv (classifyingSection D' β) =
    Q.map (X.baseChangeFunctorHom (𝟙_ (Over X.base))).op β :=
  (D'.representableBy X).homEquiv.apply_symm_apply _

/-- Over an `S`-scheme `T`, the section `classifyingSection D' β` classifies the pull-back of `β` to
`E_T`. -/
@[simp]
theorem homEquiv_toUnit_comp_classifyingSection (T : Over X.base) :
    (D'.representableBy X).homEquiv (toUnit T ≫ classifyingSection D' β) =
      Q.map (X.baseChangeFunctorHom T).op β := by
  rw [(D'.representableBy X).homEquiv_comp, homEquiv_classifyingSection,
    ← EllObj.baseChangeFunctor_map_baseChangeFunctorHom (toUnit T), op_comp]
  -- the maps of `Q.fibre X` are those of `Q` along base changes, by definition of `fibre`
  exact (Q.map_comp_apply _ _ β).symm

/-- A point `t` of `𝒫_{E/S}` lies over the section classifying `β` exactly when `φ` sends the
`𝒫`-structure classified by `t` to the pull-back of `β`. -/
private theorem comp_eq_comp_classifyingSection_iff {T : Over X.base} (t : T ⟶ D.rep X) :
    t ≫ D.mapRep D' φ X = toUnit T ≫ classifyingSection D' β ↔
      φ.app (op (X.baseChangeFunctor.obj T)) ((D.representableBy X).homEquiv t) =
        Q.map (X.baseChangeFunctorHom T).op β :=
  -- the values of `Q.fibre X` are those of `Q` on base changes, by definition of `fibre`
  (D'.representableBy X).homEquiv.injective.eq_iff.symm.trans <|
    Eq.congr (homEquiv_comp_mapRep φ X t) (homEquiv_toUnit_comp_classifyingSection D' β T)

/-- **The scheme of lifts of a level structure.** For a morphism `φ : 𝒫 ⟶ 𝒬` of relatively
representable moduli problems and a `𝒬`-structure `β` on `X = (E/S)`, this is the scheme over `S`
whose points with values in `T` are the `𝒫`-structures on `E_T` which `φ` sends to the pull-back of
`β` (`liftsEquiv`). It is the fibre of `𝒫_{E/S} ⟶ 𝒬_{E/S}` over the section classifying `β`. -/
noncomputable def lifts : Over X.base :=
  pullback (D.mapRep D' φ X) (classifyingSection D' β)

/-- The inclusion of the scheme of lifts of `β` into the scheme of all `𝒫`-structures. -/
noncomputable def liftsι : D.lifts D' φ β ⟶ D.rep X :=
  pullback.fst _ _

/-- **The scheme of lifts of `β` is the fibre** of the morphism `𝒫_{E/S} ⟶ 𝒬_{E/S}` induced by `φ`
over the section `classifyingSection D' β` which classifies `β`. -/
theorem isPullback_liftsι :
    IsPullback (D.liftsι D' φ β) (toUnit _) (D.mapRep D' φ X) (classifyingSection D' β) := by
  rw [toUnit_unique (toUnit (D.lifts D' φ β)) (pullback.snd _ _)]
  exact IsPullback.of_hasPullback _ _

/-- The scheme of lifts of `β` is a subfunctor of the scheme of all `𝒫`-structures. -/
instance mono_liftsι : Mono (D.liftsι D' φ β) :=
  ⟨fun _ _ h ↦ (D.isPullback_liftsι D' φ β).hom_ext h (toUnit_unique _ _)⟩

/-- **The functor of points of the scheme of lifts.** Morphisms from `T` to the scheme of lifts of
`β`, over the base of `X`, are the `𝒫`-structures on the base change of `X` along `T` which `φ`
sends to the pull-back of `β`. -/
noncomputable def liftsEquiv (T : Over X.base) :
    (T ⟶ D.lifts D' φ β) ≃ {α : P.obj (op (X.baseChangeFunctor.obj T)) //
      φ.app _ α = Q.map (X.baseChangeFunctorHom T).op β} where
  -- `P.obj (op (X.baseChangeFunctor.obj T))` is `(P.fibre X).obj (op T)` by definition of `fibre`
  toFun k := ⟨(D.representableBy X).homEquiv (k ≫ D.liftsι D' φ β),
    (comp_eq_comp_classifyingSection_iff D D' φ β _).mp (by
      rw [Category.assoc, (D.isPullback_liftsι D' φ β).w, comp_toUnit_assoc])⟩
  invFun α := (D.isPullback_liftsι D' φ β).lift ((D.representableBy X).homEquiv.symm α.val)
    (toUnit T) ((comp_eq_comp_classifyingSection_iff D D' φ β _).mpr <|
      (congrArg _ (Equiv.apply_symm_apply _ _)).trans α.property)
  left_inv k := (cancel_mono (D.liftsι D' φ β)).mp (by simp)
  right_inv α := Subtype.ext <|
    (congrArg (D.representableBy X).homEquiv (IsPullback.lift_fst _ _ _ _)).trans
      (Equiv.apply_symm_apply _ _)

/-- The `𝒫`-structure attached to a point of the scheme of lifts is the one classified by its
inclusion into the scheme of all `𝒫`-structures. -/
@[simp]
theorem coe_liftsEquiv_apply {T : Over X.base} (k : T ⟶ D.lifts D' φ β) :
    (D.liftsEquiv D' φ β T k).val = (D.representableBy X).homEquiv (k ≫ D.liftsι D' φ β) :=
  (rfl)

/-- The point of the scheme of lifts attached to a lift `α` is sent, by the inclusion into the
scheme of all `𝒫`-structures, to the point classifying `α`. -/
@[reassoc (attr := simp)]
theorem liftsEquiv_symm_comp_liftsι {T : Over X.base}
    (α : {α : P.obj (op (X.baseChangeFunctor.obj T)) //
      φ.app _ α = Q.map (X.baseChangeFunctorHom T).op β}) :
    (D.liftsEquiv D' φ β T).symm α ≫ D.liftsι D' φ β = (D.representableBy X).homEquiv.symm α.val :=
  (D.isPullback_liftsι D' φ β).lift_fst _ _ _

/-- The functor of points `liftsEquiv` is natural: composing a point with `t : T ⟶ T'` pulls the
lift back along the base change of `t`. -/
theorem coe_liftsEquiv_comp {T T' : Over X.base} (t : T ⟶ T') (k : T' ⟶ D.lifts D' φ β) :
    (D.liftsEquiv D' φ β T (t ≫ k)).val =
      P.map (X.baseChangeFunctor.map t).op (D.liftsEquiv D' φ β T' k).val := by
  rw [coe_liftsEquiv_apply, coe_liftsEquiv_apply, Category.assoc]
  -- the values of `P.fibre X` are those of `P` on base changes, by definition of `fibre`
  exact (D.representableBy X).homEquiv_comp t _

/-- If the morphism `𝒫_{E/S} ⟶ 𝒬_{E/S}` induced by `φ` has a property `W` stable under base change,
then the scheme of lifts of a `𝒬`-structure on `E/S` has `W` over `S`. -/
theorem lifts_hom_mem_of_mapRep_left {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    (h : W (D.mapRep D' φ X).left) : W (D.lifts D' φ β).hom := by
  simpa using W.of_isPullback ((D.isPullback_liftsι D' φ β).map (Over.forget _)) h

/-- **Properties of the scheme of lifts.** Let `W` be a property of morphisms of schemes stable
under base change, such that `f` has `W` whenever `f ≫ g` has `W` and `g` has `W'`; for example `W`
and `W'` both étale, or `W` finite and `W'` separated. If `𝒫_{E/S}` has `W` and `𝒬_{E/S}` has `W'`
over `S`, then the scheme of lifts of a `𝒬`-structure on `E/S` has `W` over `S`. -/
theorem lifts_hom_mem {W W' : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.HasOfPostcompProperty W'] (h : W (D.rep X).hom) (h' : W' (D'.rep X).hom) :
    W (D.lifts D' φ β).hom :=
  D.lifts_hom_mem_of_mapRep_left D' φ β (W.of_postcomp _ (D'.rep X).hom h' (by rwa [Over.w]))

/-- **The universal lift** of a `𝒬`-structure `β` on `X`: a `𝒫`-structure on the base change of `X`
to the scheme of lifts of `β`. Every lift of `β` is pulled back from it (`map_universalLift`). -/
noncomputable def universalLift : P.obj (op (X.baseChangeFunctor.obj (D.lifts D' φ β))) :=
  (D.liftsEquiv D' φ β _ (𝟙 _)).val

/-- The universal lift of `β` is a lift of the pull-back of `β`. -/
@[simp]
theorem app_universalLift : φ.app _ (D.universalLift D' φ β) =
    Q.map (X.baseChangeFunctorHom (D.lifts D' φ β)).op β :=
  (D.liftsEquiv D' φ β _ (𝟙 _)).property

/-- The lift of `β` attached to a point `k` of the scheme of lifts is the pull-back of the universal
lift along `k`. -/
@[simp]
theorem map_universalLift {T : Over X.base} (k : T ⟶ D.lifts D' φ β) :
    P.map (X.baseChangeFunctor.map k).op (D.universalLift D' φ β) =
      (D.liftsEquiv D' φ β T k).val := by
  rw [universalLift, ← coe_liftsEquiv_comp, Category.comp_id]

/-! ### Problems with a morphism to a representable problem -/

section Representable

variable {U : EllObj B} (R : Q.RepresentableBy U)

/-- **A relatively representable problem with a morphism to a representable problem is
representable.** Let `φ : 𝒫 ⟶ 𝒬` be a morphism of relatively representable moduli problems, and let
`𝒬` be represented by an object `U` of `Ell/B`. Then `𝒫` is represented by the base change of `U` to
the scheme of lifts of the universal `𝒬`-structure on `U`. An arrow to this base change corresponds
to the pull-back along it of the universal lift (`liftsRepresentableBy_homEquiv`). -/
noncomputable def liftsRepresentableBy :
    P.RepresentableBy (U.baseChangeFunctor.obj (D.lifts D' φ (R.homEquiv (𝟙 U)))) :=
  representableByBaseChange φ R (D.universalLift D' φ _)
    ((D.app_universalLift D' φ _).trans (R.homEquiv_eq _).symm) fun T α hα ↦ by
      simp only [map_universalLift]
      obtain ⟨k, hk, huniq⟩ := (D.liftsEquiv D' φ (R.homEquiv (𝟙 U)) T).bijective.existsUnique
        ⟨α, hα.trans (R.homEquiv_eq _)⟩
      exact ⟨k, congrArg Subtype.val hk, fun k' hk' ↦ huniq k' (Subtype.ext hk')⟩

/-- The bijection of `liftsRepresentableBy` sends an arrow to the pull-back along it of the
universal lift. -/
@[simp]
theorem liftsRepresentableBy_homEquiv {X : EllObj B}
    (f : X ⟶ U.baseChangeFunctor.obj (D.lifts D' φ (R.homEquiv (𝟙 U)))) :
    (D.liftsRepresentableBy D' φ R).homEquiv f =
      P.map f.op (D.universalLift D' φ (R.homEquiv (𝟙 U))) :=
  representableByBaseChange_homEquiv _ _ _ _ _ f

/-- The image under `φ` of the `𝒫`-structure classified by an arrow `f` is the `𝒬`-structure
classified by the composite of `f` with the projection to `U`. -/
theorem app_liftsRepresentableBy_homEquiv {X : EllObj B}
    (f : X ⟶ U.baseChangeFunctor.obj (D.lifts D' φ (R.homEquiv (𝟙 U)))) :
    φ.app _ ((D.liftsRepresentableBy D' φ R).homEquiv f) =
      R.homEquiv (f ≫ U.baseChangeFunctorHom _) := by
  rw [liftsRepresentableBy_homEquiv, NatTrans.naturality_apply, app_universalLift,
    ← R.homEquiv_eq, R.homEquiv_comp]

/-- **Properties of the morphism between representing objects.** Let `φ : 𝒫 ⟶ 𝒬` be a morphism of
relatively representable problems represented by objects `V` and `U` of `Ell/B`, and let `W` and
`W'` be as in `lifts_hom_mem`, for example both étale. If `𝒫_U` has `W` and `𝒬_U` has `W'` over the
base of `U`, then the morphism from the base of `V` to the base of `U` induced by `φ` has `W`. -/
theorem homOfNatTrans_base_mem {W W' : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.HasOfPostcompProperty W'] {V : EllObj B} (S : P.RepresentableBy V)
    (h : W (D.rep U).hom) (h' : W' (D'.rep U).hom) : W (S.homOfNatTrans R φ).base := by
  have he : (S.uniqueUpToIso (D.liftsRepresentableBy D' φ R)).hom ≫ U.baseChangeFunctorHom _ =
      S.homOfNatTrans R φ := R.homEquiv.injective <| by
    rw [← app_liftsRepresentableBy_homEquiv, Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom,
      Functor.RepresentableBy.homEquiv_homOfNatTrans]
  rw [← he, EllObj.comp_base, EllObj.baseChangeFunctorHom_base]
  exact (W.cancel_left_of_respectsIso _ _).mpr (D.lifts_hom_mem D' φ _ h h')

end Representable

end RelRepData

/-! ### Relative representability from schemes of lifts -/

section FibreRepresentableBy

variable {X W : EllObj B} {g : W ⟶ X} {p : W.base ⟶ X.base} (hp : g.base = p)

/-- The arrow `X_T ⟶ W` over `X` given by a morphism from `T` to the base of `W`. -/
private noncomputable def fibreLift {T : Over X.base} (t : T ⟶ Over.mk p) :
    X.baseChangeFunctor.obj T ⟶ W :=
  EllObj.Hom.lift g (X.baseChangeFunctorHom T) t.left
    ((congrArg (t.left ≫ ·) hp).trans ((Over.w t).trans (EllObj.baseChangeFunctorHom_base T).symm))

private theorem fibreLift_base {T : Over X.base} (t : T ⟶ Over.mk p) :
    (fibreLift hp t).base = t.left :=
  EllObj.Hom.lift_base _ _ _ _

private theorem fibreLift_comp {T : Over X.base} (t : T ⟶ Over.mk p) :
    fibreLift hp t ≫ g = X.baseChangeFunctorHom T :=
  EllObj.Hom.lift_comp _ _ _ _

private theorem eq_fibreLift {T : Over X.base} {t : T ⟶ Over.mk p}
    {f : X.baseChangeFunctor.obj T ⟶ W} (hf : f ≫ g = X.baseChangeFunctorHom T)
    (ht : f.base = t.left) : f = fibreLift hp t :=
  EllObj.Hom.eq_lift _ _ _ _ _ hf ht

variable (R : (P ⊗ yoneda.obj X ⋙ uliftFunctor.{u + 1}).RepresentableBy W)
  (hg : (R.homEquiv (𝟙 W)).2 = ⟨g⟩)

include hg in
private theorem homEquiv_snd {Y : EllObj B} (f : Y ⟶ W) : (R.homEquiv f).2 = ⟨f ≫ g⟩ := by
  rw [R.homEquiv_eq, Functor.Monoidal.tensorObj_map_apply_snd, hg]
  rfl

include hg in
private theorem homEquiv_symm_comp {Y : EllObj B} (α : P.obj (op Y)) (a : Y ⟶ X) :
    R.homEquiv.symm (α, ⟨a⟩) ≫ g = a := by
  have h := homEquiv_snd R hg (R.homEquiv.symm (α, ⟨a⟩))
  rw [Equiv.apply_symm_apply] at h
  exact (ULift.up_injective h).symm

/-- The morphism from `T` to the base of `W` given by a `𝒫`-structure on `X_T`. -/
private noncomputable def fibrePoint {T : Over X.base}
    (α : P.obj (op (X.baseChangeFunctor.obj T))) : T ⟶ Over.mk p :=
  Over.homMk (R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩)).base <|
    (congrArg (_ ≫ ·) hp).symm.trans <|
      (congrArg EllObj.Hom.base (homEquiv_symm_comp R hg α (X.baseChangeFunctorHom T))).trans
        (EllObj.baseChangeFunctorHom_base T)

private theorem fibrePoint_left {T : Over X.base} (α : P.obj (op (X.baseChangeFunctor.obj T))) :
    (fibrePoint hp R hg α).left = (R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩)).base :=
  rfl

private theorem fibreLift_fibrePoint {T : Over X.base}
    (α : P.obj (op (X.baseChangeFunctor.obj T))) :
    fibreLift hp (fibrePoint hp R hg α) = R.homEquiv.symm (α, ⟨X.baseChangeFunctorHom T⟩) :=
  (eq_fibreLift hp (homEquiv_symm_comp R hg α _) (fibrePoint_left hp R hg α).symm).symm

private theorem fibrePoint_homEquiv_fibreLift {T : Over X.base} (t : T ⟶ Over.mk p) :
    fibrePoint hp R hg (R.homEquiv (fibreLift hp t)).1 = t := by
  have h : R.homEquiv.symm ((R.homEquiv (fibreLift hp t)).1, ⟨X.baseChangeFunctorHom T⟩) =
      fibreLift hp t := by
    refine R.homEquiv.symm_apply_eq.mpr (Prod.ext rfl ?_)
    rw [homEquiv_snd R hg, fibreLift_comp]
  ext1
  exact (fibrePoint_left hp R hg _).trans <|
    (congrArg EllObj.Hom.base h).trans (fibreLift_base hp t)

private theorem fibreLift_naturality {T T' : Over X.base} (k : T ⟶ T') (t : T' ⟶ Over.mk p) :
    fibreLift hp (k ≫ t) = X.baseChangeFunctor.map k ≫ fibreLift hp t :=
  (eq_fibreLift hp (by rw [Category.assoc, fibreLift_comp,
    EllObj.baseChangeFunctor_map_baseChangeFunctorHom]) (by
      rw [EllObj.comp_base, fibreLift_base, EllObj.baseChangeFunctor_map_base, Over.comp_left]
      rfl)).symm

/-- **Fibres from simultaneous problems.** Let `W` represent the pairs of a `𝒫`-structure and an
arrow to `X = (E/S)`, with universal arrow `g : W ⟶ X`. Then the base of `W`, as a scheme over `S`
through the morphism of bases `p` of `g`, represents the fibre `T ↦ 𝒫(E_T/T)` of `𝒫` over `X`. This
is the converse of `RelRepData.tensorRepresentableBy`, applied to the problem represented by `X`. -/
noncomputable def fibreRepresentableBy : (P.fibre X).RepresentableBy (Over.mk p) where
  homEquiv :=
    { toFun t := (R.homEquiv (fibreLift hp t)).1
      invFun α := fibrePoint hp R hg α
      left_inv t := fibrePoint_homEquiv_fibreLift hp R hg t
      right_inv α := (congrArg (fun f ↦ (R.homEquiv f).1) (fibreLift_fibrePoint hp R hg α)).trans
        (congrArg Prod.fst (R.homEquiv.apply_symm_apply _)) }
  homEquiv_comp k t :=
    congrArg Prod.fst ((congrArg R.homEquiv (fibreLift_naturality hp k t)).trans
      (R.homEquiv_comp _ _))

/-- The `𝒫`-structure on `X_T` attached to a morphism `t` from `T` to the base of `W` is the one
classified by the arrow `X_T ⟶ W` over `X` with morphism of bases `t`. -/
theorem fibreRepresentableBy_homEquiv {T : Over X.base} (t : T ⟶ Over.mk p)
    (f : X.baseChangeFunctor.obj T ⟶ W) (hf : f ≫ g = X.baseChangeFunctorHom T)
    (ht : f.base = t.left) :
    (fibreRepresentableBy hp R hg).homEquiv t = (R.homEquiv f).1 :=
  congrArg (fun f ↦ (R.homEquiv f).1) (eq_fibreLift hp hf ht).symm

end FibreRepresentableBy

namespace RelRepData

section OfLifts

variable (D : Q.RelRepData) (φ : P ⟶ Q)
  (Z : ∀ X : EllObj B, Over (X.baseChangeFunctor.obj (D.rep X)).base)
  (ξ : ∀ X, P.obj (op ((X.baseChangeFunctor.obj (D.rep X)).baseChangeFunctor.obj (Z X))))
  (hξ : ∀ X, φ.app _ (ξ X) = Q.map (EllObj.baseChangeFunctorHom _ (Z X)).op (D.universal X))
  (h : ∀ (X : EllObj B) (T : Over (X.baseChangeFunctor.obj (D.rep X)).base)
    (α : P.obj (op ((X.baseChangeFunctor.obj (D.rep X)).baseChangeFunctor.obj T))),
      φ.app _ α = Q.map (EllObj.baseChangeFunctorHom _ T).op (D.universal X) →
        ∃! k : T ⟶ Z X, P.map (EllObj.baseChangeFunctor _ |>.map k).op (ξ X) = α)

/-- **Relative representability from schemes of lifts.** Let `φ : 𝒫 ⟶ 𝒬` be a morphism of moduli
problems, with `𝒬` relatively representable. For `X = (E/S)`, let `Z X` be a scheme over `𝒬_{E/S}`
representing the lifts to `𝒫` of the universal `𝒬`-structure on the base change of `E` to
`𝒬_{E/S}`: there is a `𝒫`-structure `ξ X` over `Z X` lying over the universal `𝒬`-structure, and
every such structure over a scheme `T` over `𝒬_{E/S}` is the pull-back of `ξ X` along a unique
morphism `T ⟶ Z X`. Then `𝒫` is relatively representable, by the schemes `Z X` regarded as schemes
over `S`. In contrast to `RelRepData.lifts`, the problem `𝒫` is not assumed relatively
representable. -/
-- Exposed so that morphisms to the representing scheme are morphisms to `Z X` by definition.
@[expose, simps rep]
noncomputable def ofLifts : P.RelRepData where
  rep X := Over.mk ((Z X).hom ≫ (D.rep X).hom)
  representableBy X :=
    fibreRepresentableBy (g := EllObj.baseChangeFunctorHom _ (Z X) ≫ X.baseChangeFunctorHom _)
      (by
        rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, EllObj.baseChangeFunctorHom_base]
        rfl)
      (representableByBaseChange (φ ▷ (yoneda.obj X ⋙ uliftFunctor.{u + 1}))
        (D.tensorRepresentableBy (.uliftYoneda X))
        (ξ X, ⟨EllObj.baseChangeFunctorHom _ (Z X) ≫ X.baseChangeFunctorHom _⟩)
        (by
          rw [tensorRepresentableBy_homEquiv, Functor.RepresentableBy.uliftYoneda_homEquiv_apply]
          exact Prod.ext (hξ X) rfl)
        (fun T α hα ↦ by
          rw [tensorRepresentableBy_homEquiv,
            Functor.RepresentableBy.uliftYoneda_homEquiv_apply] at hα
          obtain ⟨k, hk, huniq⟩ := h X T α.1 (congrArg Prod.fst hα)
          refine ⟨k, Prod.ext hk ?_, fun k' hk' ↦ huniq k' (congrArg Prod.fst hk')⟩
          exact (congrArg ULift.up
            (EllObj.baseChangeFunctor_map_baseChangeFunctorHom_assoc k _)).trans
              (congrArg Prod.snd hα).symm))
      (by rw [representableByBaseChange_homEquiv, op_id, Functor.map_id_apply])

/-- The `𝒫`-structure on `X_T` classified by a morphism `t` to the representing scheme of `ofLifts`
is the pull-back of `ξ X` along the arrow over `X` with morphism of bases `t`. -/
theorem ofLifts_homEquiv {X : EllObj B} {T : Over X.base}
    (t : T ⟶ (D.ofLifts φ Z ξ hξ h).rep X)
    (f : X.baseChangeFunctor.obj T ⟶
      (X.baseChangeFunctor.obj (D.rep X)).baseChangeFunctor.obj (Z X))
    (hf : f ≫ EllObj.baseChangeFunctorHom _ (Z X) ≫ X.baseChangeFunctorHom _ =
      X.baseChangeFunctorHom T) (ht : f.base = t.left) :
    ((D.ofLifts φ Z ξ hξ h).representableBy X).homEquiv t = P.map f.op (ξ X) := by
  refine (fibreRepresentableBy_homEquiv _ _ _ t f hf ht).trans ?_
  rw [representableByBaseChange_homEquiv, Functor.Monoidal.tensorObj_map_apply_fst]

variable {D φ Z ξ hξ h} in
/-- If `𝒬` has a property `W` of morphisms of schemes stable under composition, and the schemes of
lifts `Z X` have `W` over `𝒬_{E/S}`, then `𝒫` has `W`. -/
theorem HasProperty.ofLifts {W : MorphismProperty Scheme.{u}} [W.IsStableUnderComposition]
    (hD : D.HasProperty W) (hZ : ∀ X, W (Z X).hom) : (D.ofLifts φ Z ξ hξ h).HasProperty W :=
  (hasProperty_iff _).mpr fun X ↦ W.comp_mem _ _ (hZ X) ((hasProperty_iff _).mp hD X)

end OfLifts

end RelRepData

end ModuliProblem

end TauCeti.AlgebraicGeometry
