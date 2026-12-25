/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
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

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.lifts D D' φ β`: the scheme over `S` of
  `𝒫`-structures lifting the `𝒬`-structure `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.classifyingSection D' β`: the section of `𝒬_{E/S}`
  which classifies `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.liftsEquiv`: its functor of points.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universalLift`: the universal lift of `β`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.liftsRepresentableBy`: if `𝒬` is represented
  by `U`, then `𝒫` is represented by the base change of `U` to the scheme of lifts of the universal
  `𝒬`-structure.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.lifts_hom_mem`: properties of the scheme of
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

/-- The pull-back of a `𝒬`-structure `β` on `X` to the base change of `X` along `T`, as an element
of the fibre of `𝒬` over `X`. -/
private noncomputable def fibreElem (T : Over X.base) : (Q.fibre X).obj (op T) :=
  Q.map (X.baseChangeFunctorHom T).op β

private theorem fibre_map_fibreElem {T T' : Over X.base} (t : T ⟶ T') :
    (Q.fibre X).map t.op (fibreElem β T') = fibreElem β T := by
  have h := Q.map_comp_apply (X.baseChangeFunctorHom T').op (X.baseChangeFunctor.map t).op β
  rw [← op_comp, EllObj.baseChangeFunctor_map_baseChangeFunctorHom] at h
  -- `h` is the claim with `fibreElem` and `fibre` unfolded
  exact h.symm

/-- The section of `𝒬_{E/S}` over `S` which classifies a `𝒬`-structure `β` on `X = (E/S)`. -/
noncomputable def classifyingSection : 𝟙_ (Over X.base) ⟶ D'.rep X :=
  (D'.representableBy X).homEquiv.symm (fibreElem β _)

/-- The section `classifyingSection D' β` classifies the pull-back of `β` along the identity of the
base. -/
@[simp]
theorem homEquiv_classifyingSection : (D'.representableBy X).homEquiv (classifyingSection D' β) =
    Q.map (X.baseChangeFunctorHom (𝟙_ (Over X.base))).op β :=
  -- `fibreElem` unfolds to the right-hand side
  (D'.representableBy X).homEquiv.apply_symm_apply _

/-- A point `t` of `𝒫_{E/S}` lies over the section classifying `β` exactly when `φ` sends the
`𝒫`-structure classified by `t` to the pull-back of `β`. -/
private theorem comp_eq_comp_classifyingSection_iff {T : Over X.base} (t : T ⟶ D.rep X) :
    t ≫ (D'.representableBy X).homEquiv.symm (φ.app _ (D.universal X)) =
        toUnit T ≫ classifyingSection D' β ↔
      φ.app (op (X.baseChangeFunctor.obj T)) ((D.representableBy X).homEquiv t) =
        fibreElem β T := by
  have h : φ.app (op (X.baseChangeFunctor.obj T)) ((D.representableBy X).homEquiv t) =
      (Q.fibre X).map t.op (φ.app _ (D.universal X)) := by
    rw [(D.representableBy X).homEquiv_eq t, representableBy_homEquiv_id]
    -- the values and maps of `P.fibre X` are those of `P` on base changes, by definition of `fibre`
    exact NatTrans.naturality_apply φ (X.baseChangeFunctor.map t).op _
  rw [h, classifyingSection, Functor.RepresentableBy.comp_homEquiv_symm, fibre_map_fibreElem]
  exact (Eq.congr_left ((D'.representableBy X).comp_homEquiv_symm _ t)).trans
    (D'.representableBy X).homEquiv.symm.injective.eq_iff

/-- **The scheme of lifts of a level structure.** For a morphism `φ : 𝒫 ⟶ 𝒬` of relatively
representable moduli problems and a `𝒬`-structure `β` on `X = (E/S)`, this is the scheme over `S`
whose points with values in `T` are the `𝒫`-structures on `E_T` which `φ` sends to the pull-back of
`β` (`liftsEquiv`). It is the fibre of `𝒫_{E/S} ⟶ 𝒬_{E/S}` over the section classifying `β`. -/
noncomputable def lifts : Over X.base :=
  pullback ((D'.representableBy X).homEquiv.symm (φ.app _ (D.universal X)))
    (classifyingSection D' β)

/-- The inclusion of the scheme of lifts of `β` into the scheme of all `𝒫`-structures. -/
noncomputable def liftsι : D.lifts D' φ β ⟶ D.rep X :=
  pullback.fst _ _

/-- **The scheme of lifts of `β` is the fibre** of the morphism `𝒫_{E/S} ⟶ 𝒬_{E/S}` induced by `φ`
over the section `classifyingSection D' β` which classifies `β`. -/
theorem isPullback_liftsι :
    IsPullback (D.liftsι D' φ β) (toUnit _)
      ((D'.representableBy X).homEquiv.symm (φ.app _ (D.universal X))) (classifyingSection D' β) := by
  have h : toUnit (D.lifts D' φ β) =
      pullback.snd ((D'.representableBy X).homEquiv.symm (φ.app _ (D.universal X)))
        (classifyingSection D' β) := toUnit_unique _ _
  rw [h]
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
  -- the condition on `α` is the one of `comp_eq_comp_classifyingSection_iff` with `fibreElem` unfolded,
  -- and `P.obj (op (X.baseChangeFunctor.obj T))` is `(P.fibre X).obj (op T)` by definition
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

/-- The point of the scheme of lifts attached to a lift `α` is sent, by the inclusion into the scheme
of all `𝒫`-structures, to the point classifying `α`. -/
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

/-- **Properties of the scheme of lifts.** Let `W` be a property of morphisms of schemes stable
under base change, such that `f` has `W` whenever `f ≫ g` has `W` and `g` has `W'`; for example `W`
and `W'` both étale, or `W` finite and `W'` separated. If `𝒫_{E/S}` has `W` and `𝒬_{E/S}` has `W'`
over `S`, then the scheme of lifts of a `𝒬`-structure on `E/S` has `W` over `S`. -/
theorem lifts_hom_mem {W W' : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.HasOfPostcompProperty W'] (h : W (D.rep X).hom) (h' : W' (D'.rep X).hom) :
    W (D.lifts D' φ β).hom := by
  have hm : W ((D'.representableBy X).homEquiv.symm (φ.app _ (D.universal X))).left :=
    W.of_postcomp _ (D'.rep X).hom h' (by rwa [Over.w])
  simpa using W.of_isPullback ((D.isPullback_liftsι D' φ β).map (Over.forget _)) hm

/-- **The universal lift** of a `𝒬`-structure `β` on `X`: a `𝒫`-structure on the base change of `X`
to the scheme of lifts of `β`. Every lift of `β` is pulled back from it (`map_universalLift`). -/
noncomputable def universalLift : P.obj (op (X.baseChangeFunctor.obj (D.lifts D' φ β))) :=
  (D.liftsEquiv D' φ β _ (𝟙 _)).val

/-- The universal lift of `β` is a lift of the pull-back of `β`. -/
theorem app_universalLift : φ.app _ (D.universalLift D' φ β) =
    Q.map (X.baseChangeFunctorHom (D.lifts D' φ β)).op β :=
  (D.liftsEquiv D' φ β _ (𝟙 _)).property

/-- The lift of `β` attached to a point `k` of the scheme of lifts is the pull-back of the universal
lift along `k`. -/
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

end ModuliProblem

end TauCeti.AlgebraicGeometry
