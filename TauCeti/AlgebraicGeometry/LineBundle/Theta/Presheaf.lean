/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback.Points

/-!
# The theta group as a presheaf of groups

Let `G` be a group scheme over `S` and `M` a sheaf of modules on `G`, for instance a line bundle.
For an `S`-scheme `T` let `M_T` be the pullback of `M` to the group scheme `G ×_S T` over `T`
(`thetaModule M T`). This file makes the theta groups of the sheaves `M_T` into a presheaf of groups
on `S`-schemes (`thetaPresheaf M`): its elements over `T` are the pairs `(x, ψ)` of a `T`-point `x`
of `G` and an isomorphism `ψ : t_x^* M_T ≅ M_T`. The point `x` is `thetaPresheafPoint`, where
sections of `G ×_S T` over `T` are identified with `T`-points of `G` by
`CategoryTheory.Over.sectionsMulEquivPoints`.

The restriction along `f : T' ⟶ T` is the base change of theta groups for the transition morphism
`(G ×_S T', M_{T'}) ⟶ (G ×_S T, M_T)` (`thetaPairMap`) in the Grothendieck construction of
`X ↦ X.Modules`. Morphisms to `(G ×_S T, M_T)` are the pairs of a morphism to `(G, M)` and a
morphism of schemes to `T` that agree over `S` (`isPullback_thetaPairFst_base`), so the transition
morphisms compose by construction, and the restrictions compose because the base change of an
element is unique.

## Main definitions

* `TauCeti.AlgebraicGeometry.thetaModule M T`: the pullback `M_T` of `M` to `G ×_S T`.
* `TauCeti.AlgebraicGeometry.thetaPairFst M T` and `TauCeti.AlgebraicGeometry.thetaPairMap M f`: the
  projection `(G ×_S T, M_T) ⟶ (G, M)` and the transition morphisms.
* `TauCeti.AlgebraicGeometry.thetaPresheafPoint a`: the `T`-point of `G` of an element of the theta
  group of `M_T`.
* `TauCeti.AlgebraicGeometry.thetaRestrict M f`: the restriction of theta groups along `f`.
* `TauCeti.AlgebraicGeometry.thetaPresheaf M`: the theta group as a presheaf of groups.

## Main results

* `TauCeti.AlgebraicGeometry.thetaPresheafPoint_thetaGroupMk` and
  `TauCeti.AlgebraicGeometry.mem_range_thetaPresheafPoint_iff`: the `T`-point of a pair `(x, ψ)`,
  and the image of the point map.
* `TauCeti.AlgebraicGeometry.eq_thetaRestrict_iff`: the characterization of the restriction of an
  element.
* `TauCeti.AlgebraicGeometry.thetaPresheafPoint_thetaRestrict` and
  `TauCeti.AlgebraicGeometry.thetaRestrict_unitsToThetaGroup`: restriction is compatible with
  restriction of points and of units.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck CategoryTheory.Obj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Over S} (M : G.left.Modules)

/-- The pullback of `M` to `G ×_S T`, for an `S`-scheme `T`. -/
noncomputable abbrev thetaModule (T : Over S) :
    ((Over.pullback T.hom).obj G).left.Modules :=
  (Scheme.Modules.pullback (pullback.fst G.hom T.hom)).obj M

/-- The pair `(G ×_S T, M_T)`, as an object of the Grothendieck construction of `X ↦ X.Modules`. -/
noncomputable abbrev thetaPair (T : Over S) : ∫ᶜ Descent.modulesPseudofunctor.{u} :=
  ⟨((Over.pullback T.hom).obj G).left, thetaModule M T⟩

/-- The projection `(G ×_S T, M_T) ⟶ (G, M)`. -/
noncomputable def thetaPairFst (T : Over S) :
    thetaPair M T ⟶ ⟨G.left, M⟩ :=
  CoGrothendieck.cartesianLift (F := Descent.modulesPseudofunctor.{u}) M (pullback.fst G.hom T.hom)

/-- The definition of the projection to `(G, M)` as the cartesian lift of the first projection. -/
theorem thetaPairFst_def (T : Over S) :
    thetaPairFst M T = CoGrothendieck.cartesianLift (F := Descent.modulesPseudofunctor.{u}) M
      (pullback.fst G.hom T.hom) :=
  (rfl)

/-- The projection to `(G, M)` lies over the first projection. -/
@[simp]
theorem thetaPairFst_base (T : Over S) :
    (thetaPairFst M T).base = pullback.fst G.hom T.hom :=
  (rfl)

instance (T : Over S) : IsIso (thetaPairFst M T).fiber :=
  -- The fibre component of `cartesianLift` is an identity by definition. Instance search does not
  -- unfold `Descent.modulesPseudofunctor` to see it.
  IsIso.id (CoGrothendieck.domainCartesianLift (F := Descent.modulesPseudofunctor.{u}) M
    (pullback.fst G.hom T.hom)).fiber

variable {T T' T'' : Over S}

/-- The projection exhibits `G ×_S T` as the fibre product of `G` and `T`. Together with
`CategoryTheory.Pseudofunctor.CoGrothendieck.liftOfIsPullback` and
`CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_of_isPullback` this describes the morphisms to
`(G ×_S T, M_T)`. -/
theorem isPullback_thetaPairFst_base (T : Over S) :
    IsPullback (thetaPairFst M T).base (pullback.snd G.hom T.hom) G.hom T.hom := by
  rw [thetaPairFst_base]
  exact .of_hasPullback G.hom T.hom

/-- The transition morphism `(G ×_S T', M_{T'}) ⟶ (G ×_S T, M_T)` of a morphism `T' ⟶ T`. -/
noncomputable def thetaPairMap (f : T' ⟶ T) :
    thetaPair M T' ⟶ thetaPair M T :=
  CoGrothendieck.liftOfIsPullback (isPullback_thetaPairFst_base M T) (thetaPairFst M T')
    (pullback.snd _ _ ≫ f.left) (by simpa using pullback.condition)

/-- The transition morphism lies over `G ×_S T' ⟶ G ×_S T`. -/
@[simp]
theorem thetaPairMap_base (f : T' ⟶ T) :
    (thetaPairMap M f).base = pullback.mapSnd G.hom T.hom T'.hom f.left (Over.w f) := by
  rw [thetaPairMap, CoGrothendieck.liftOfIsPullback_base]
  refine (isPullback_thetaPairFst_base M T).hom_ext ?_ ?_ <;> simp

/-- The transition morphisms are compatible with the projections to `(G, M)`. -/
@[reassoc (attr := simp)]
theorem thetaPairMap_comp_fst (f : T' ⟶ T) :
    thetaPairMap M f ≫ thetaPairFst M T = thetaPairFst M T' :=
  CoGrothendieck.liftOfIsPullback_comp _ _ _ _

/-- The transition morphism of an identity. -/
@[simp]
theorem thetaPairMap_id (T : Over S) : thetaPairMap M (𝟙 T) = 𝟙 _ :=
  CoGrothendieck.hom_ext_of_isPullback (isPullback_thetaPairFst_base M T) (by simp) (by simp)

/-- The transition morphism of a composite. -/
@[reassoc]
theorem thetaPairMap_comp (f : T' ⟶ T) (g : T'' ⟶ T') :
    thetaPairMap M (g ≫ f) = thetaPairMap M g ≫ thetaPairMap M f :=
  CoGrothendieck.hom_ext_of_isPullback (isPullback_thetaPairFst_base M T) (by simp) (by simp)

instance (f : T' ⟶ T) : IsIso (thetaPairMap M f).fiber := by
  have : IsIso (thetaPairMap M f ≫ thetaPairFst M T).fiber := by
    rw [thetaPairMap_comp_fst]
    infer_instance
  exact CoGrothendieck.isIso_fiber_of_isIso_comp_fiber _ (thetaPairFst M T)

/-- The transition morphism exhibits `G ×_S T'` as the base change of `G ×_S T` along `T' ⟶ T`. -/
theorem isPullback_thetaPairMap_base (f : T' ⟶ T) :
    IsPullback (thetaPairMap M f).base ((Over.pullback T'.hom).obj G).hom
      ((Over.pullback T.hom).obj G).hom f.left := by
  rw [thetaPairMap_base]
  exact isPullback_mapSnd_snd f.left T.hom (Over.w f) G.hom

variable [GrpObj G]

/-- The transition morphism is compatible with the multiplications of `G ×_S T'` and `G ×_S T`. -/
theorem mul_left_comp_thetaPairMap_base (f : T' ⟶ T) :
    μ[(Over.pullback T'.hom).obj G].left ≫ (thetaPairMap M f).base =
      pullback.map _ _ _ _ (thetaPairMap M f).base (thetaPairMap M f).base f.left
        (isPullback_thetaPairMap_base M f).w.symm (isPullback_thetaPairMap_base M f).w.symm ≫
        μ[(Over.pullback T.hom).obj G].left := by
  simpa only [thetaPairMap_base] using Over.mul_left_comp_mapSnd f

/-! ### Points -/

section Point

variable {M}

/-- The `T`-point of `G` underlying an element of the theta group of `M_T`. -/
noncomputable def thetaPresheafPoint (a : thetaGroup (thetaModule M T)) : T ⟶ G :=
  Over.sectionsMulEquivPoints G T (thetaGroupPoint a)

/-- The definition of `thetaPresheafPoint` from the point of an element of a theta group. -/
theorem thetaPresheafPoint_def (a : thetaGroup (thetaModule M T)) :
    thetaPresheafPoint a = Over.sectionsMulEquivPoints G T (thetaGroupPoint a) :=
  (rfl)

/-- The `T`-point of `(x, ψ)` is the point of `G` corresponding to the section `x`. -/
@[simp]
theorem thetaPresheafPoint_thetaGroupMk (x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj (thetaModule M T) ≅
      thetaModule M T) :
    thetaPresheafPoint (thetaGroupMk x ψ) = Over.sectionsMulEquivPoints G T x := by
  rw [thetaPresheafPoint_def, thetaGroupPoint_thetaGroupMk]

/-- A `T`-point `p` of `G` is the point of an element of the theta group of `M_T` exactly when
`t_x^* M_T ≅ M_T` for the section `x` of `G ×_S T` corresponding to `p`. -/
theorem mem_range_thetaPresheafPoint_iff {p : T ⟶ G} :
    p ∈ Set.range (thetaPresheafPoint (M := M)) ↔
      Nonempty ((Scheme.Modules.pullback (leftTranslation
        ((Over.sectionsMulEquivPoints G T).symm p)).hom.left).obj (thetaModule M T) ≅
          thetaModule M T) := by
  rw [← mem_range_thetaGroupPoint_iff]
  simp only [Set.mem_range, thetaPresheafPoint_def, MulEquiv.eq_symm_apply]

/-- The point of a product is the product of the points in the reverse order. -/
@[simp]
theorem thetaPresheafPoint_mul (a b : thetaGroup (thetaModule M T)) :
    thetaPresheafPoint (a * b) = thetaPresheafPoint b * thetaPresheafPoint a := by
  simp [thetaPresheafPoint_def]

/-- The point of the unit is the unit point. -/
@[simp]
theorem thetaPresheafPoint_one : thetaPresheafPoint (1 : thetaGroup (thetaModule M T)) = 1 := by
  simp [thetaPresheafPoint_def]

/-- The point of an inverse is the inverse of the point. -/
@[simp]
theorem thetaPresheafPoint_inv (a : thetaGroup (thetaModule M T)) :
    thetaPresheafPoint a⁻¹ = (thetaPresheafPoint a)⁻¹ := by
  simp [thetaPresheafPoint_def]

/-- The point of a scalar is the unit point. -/
@[simp]
theorem thetaPresheafPoint_unitsToThetaGroup (u : Γ(T.left, ⊤)ˣ) :
    thetaPresheafPoint (unitsToThetaGroup (thetaModule M T) u) = 1 := by
  simp [thetaPresheafPoint_def]

end Point

/-! ### The presheaf -/

/-- Base change of theta groups along a morphism `f : T' ⟶ T` of `S`-schemes, from the theta group
of `M_T` to that of `M_{T'}`. -/
noncomputable def thetaRestrict (f : T' ⟶ T) :
    thetaGroup (thetaModule M T) →* thetaGroup (thetaModule M T') :=
  thetaGroupPullback (thetaPairMap M f) (isPullback_thetaPairMap_base M f)
    (mul_left_comp_thetaPairMap_base M f)

/-- The definition of `thetaRestrict` as a base change of theta groups. -/
theorem thetaRestrict_def (f : T' ⟶ T) :
    thetaRestrict M f = thetaGroupPullback (thetaPairMap M f) (isPullback_thetaPairMap_base M f)
      (mul_left_comp_thetaPairMap_base M f) :=
  (rfl)

/-- The restriction of `a` lies over `a` for the transition morphism. -/
@[reassoc (attr := simp)]
theorem thetaGroupHom_thetaRestrict_comp (f : T' ⟶ T) (a : thetaGroup (thetaModule M T)) :
    thetaGroupHom (thetaRestrict M f a) ≫ thetaPairMap M f =
      thetaPairMap M f ≫ thetaGroupHom a :=
  thetaGroupHom_thetaGroupPullback_comp _ _ _ a

/-- The restriction of `a` is the only element lying over `a` for the transition morphism. -/
theorem eq_thetaRestrict_iff {f : T' ⟶ T} {a : thetaGroup (thetaModule M T)}
    {a' : thetaGroup (thetaModule M T')} :
    a' = thetaRestrict M f a ↔
      thetaGroupHom a' ≫ thetaPairMap M f = thetaPairMap M f ≫ thetaGroupHom a :=
  eq_thetaGroupPullback_iff _ _ _

/-- The point of a restriction is the restriction of the point. -/
@[simp]
theorem thetaPresheafPoint_thetaRestrict (f : T' ⟶ T) (a : thetaGroup (thetaModule M T)) :
    thetaPresheafPoint (thetaRestrict M f a) = f ≫ thetaPresheafPoint a := by
  rw [thetaPresheafPoint_def, thetaPresheafPoint_def, thetaRestrict_def,
    thetaGroupPoint_thetaGroupPullback]
  simpa only [thetaPairMap_base] using
    Over.sectionsMulEquivPoints_sectionsPullback f (thetaGroupPoint a)

/-- Restriction along an identity. -/
@[simp]
theorem thetaRestrict_id (a : thetaGroup (thetaModule M T)) : thetaRestrict M (𝟙 T) a = a := by
  refine ((eq_thetaRestrict_iff M).2 ?_).symm
  rw [thetaPairMap_id, Category.comp_id, Category.id_comp]

/-- Restriction along a composite. -/
theorem thetaRestrict_comp (f : T' ⟶ T) (g : T'' ⟶ T') (a : thetaGroup (thetaModule M T)) :
    thetaRestrict M (g ≫ f) a = thetaRestrict M g (thetaRestrict M f a) :=
  ((eq_thetaRestrict_iff M).2 (by simp [thetaPairMap_comp])).symm

/-- The restriction of the scalar `u` is the scalar given by the restriction of `u`. -/
@[simp]
theorem thetaRestrict_unitsToThetaGroup (f : T' ⟶ T) (u : Γ(T.left, ⊤)ˣ) :
    thetaRestrict M f (unitsToThetaGroup (thetaModule M T) u) =
      unitsToThetaGroup (thetaModule M T') (Units.map f.left.appTop.hom.toMonoidHom u) :=
  thetaGroupPullback_unitsToThetaGroup _ _ _ u

/-- **The theta group as a presheaf of groups** on `S`-schemes: its value at `T` is the theta group
of the pullback `M_T` of `M` to `G ×_S T`, and its restriction maps are base change. -/
-- Exposed so that its sections over `T` can be used as elements of the theta group of `M_T`.
@[expose] noncomputable def thetaPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := .of (thetaGroup (thetaModule M T.unop))
  map f := GrpCat.ofHom (thetaRestrict M f.unop)
  map_id T := by
    ext a
    simp
  map_comp f g := by
    ext a
    simp [thetaRestrict_comp]

/-- The restriction maps of the theta group presheaf are base change. -/
@[simp]
theorem thetaPresheaf_map_apply {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (a : thetaGroup (thetaModule M T.unop)) :
    ((thetaPresheaf M).map f).hom a = thetaRestrict M f.unop a :=
  (rfl)

end TauCeti.AlgebraicGeometry
