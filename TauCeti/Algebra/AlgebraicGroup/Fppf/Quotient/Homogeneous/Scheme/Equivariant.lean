/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Action
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.RightMul
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic

/-!
# Equivariant morphisms of schemes representing homogeneous quotients

Let `G = Spec H` be an affine group scheme over a commutative ring `R` and let `P` and `Q` be
closed subgroups cut out by Hopf ideals `I` and `J`. Suppose the fppf homogeneous quotients
`G/P` and `G/Q` are represented by schemes `X` and `Y` over `Spec R`, through isomorphisms
`eI` and `eJ` with their sheaves of points. This file studies `G` acting on `X` and `Y` as
group-scheme actions (Mathlib's `ModObj` in the cartesian monoidal category of schemes over
`Spec R`) and classifies the `G`-equivariant morphisms `X ⟶ Y` (Mathlib's `IsModHom`).

**The action.** Transporting the action `G × G/P ⟶ G/P` of
`CommHopfAlgCat.fppfHomogeneousQuotientAction` along `eI` and using full faithfulness of the
functor of points gives an action of `G` on `X` (`CommHopfAlgCat.representedQuotientModObj`).
It is characterised by equivariance of the projection `Spec H ⟶ X`, `x ↦ xP`, for the action of
`G` on itself by left multiplication: this action has that property, and every action with
that property equals it (`CommHopfAlgCat.eq_representedQuotientModObj`). The results below hold
for any actions on `X` and `Y` making the projections equivariant.

**Equivariant morphisms.** Equivariance can be tested on the images of points of `G`
(`CommHopfAlgCat.isModHom_of_mapMulEquiv_mul_comp`), because every point of `X` is fppf locally
such an image. An equivariant morphism is determined by its value at the base point `eP`
(`CommHopfAlgCat.eq_of_isModHom_of_mapMulEquiv_one_comp_eq`). For a ground-ring point `g` with
`g⁻¹Pg ⊆ Q`, the morphism `xP ↦ xgQ` of sheaves, `CommHopfAlgCat.fppfHomogeneousQuotientRightMul`,
is induced by an equivariant morphism of schemes
(`CommHopfAlgCat.representedQuotientRightMul`), which depends only on the coset `gQ(R)`. For
`g = 1` it is the projection `X ⟶ Y` induced by `P ⊆ Q`, which is therefore equivariant. Over an
algebraically closed field every rational point of `Y` is a coset `gQ`, so evaluation at `eP`
shows that these are all the equivariant morphisms
(`CommHopfAlgCat.isModHom_iff_exists_eq_representedQuotientRightMul`).

No finiteness, smoothness or reducedness hypothesis is imposed on `G`, `P` or `Q`.

## Main declarations

* `CommHopfAlgCat.representedQuotientModObj`: the action of `G` on a scheme representing `G/P`.
* `CommHopfAlgCat.isModHom_representedQuotientProjection`,
  `CommHopfAlgCat.eq_representedQuotientModObj`: it is the unique action for which
  `Spec H ⟶ X` is equivariant.
* `CommHopfAlgCat.mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection`: the action on
  cosets, `x • gP = xgP`.
* `CommHopfAlgCat.isModHom_of_mapMulEquiv_mul_comp`: equivariance from cosets.
* `CommHopfAlgCat.eq_of_isModHom_of_mapMulEquiv_one_comp_eq`: equivariant morphisms are
  determined by the base point.
* `CommHopfAlgCat.representedQuotientRightMul`: the morphism `xP ↦ xgQ` of representing schemes,
  with `CommHopfAlgCat.isModHom_representedQuotientRightMul` and
  `CommHopfAlgCat.representedQuotientRightMul_eq_representedQuotientRightMul_iff`.
* `CommHopfAlgCat.isModHom_fppfHomogeneousQuotientSchemeMap`: the projections are equivariant.
* `CommHopfAlgCat.isModHom_iff_exists_eq_representedQuotientRightMul`: over an algebraically
  closed field, the equivariant morphisms `X ⟶ Y` are the morphisms `xP ↦ xgQ` with
  `g⁻¹Pg ⊆ Q`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22 (the quotient universal property).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R)

section Action

variable (I : HopfIdeal R H) {X : Over (Spec (CommRingCat.of R))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- The action of `G` on the presheaf of points of `X`, transported along `e` from the action of
`G` on `G/N`. -/
private def representedQuotientSMulPoints :
    (CommAlgCat.pointsSheaf
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⊗ X)).obj ⟶
      (CommAlgCat.pointsSheaf X).obj :=
  lift (((CommAlgCat.pointsSheafFunctor R).map (fst _ X)).hom ≫
      (pointsPresheafUliftIsoPointsSheaf H).inv)
    (((CommAlgCat.pointsSheafFunctor R).map (snd _ X)).hom ≫ e.inv.hom) ≫
  fppfHomogeneousQuotientAction H I ≫ e.hom.hom

/-- The action morphism `G ⊗ X ⟶ X` of schemes over `Spec R`. -/
private def representedQuotientSMul :
    (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⊗ X ⟶ X :=
  (CommAlgCat.fullyFaithfulPointsSheafFunctor R).preimage
    (ObjectProperty.homMk (representedQuotientSMulPoints H I e))

/-- The transported action of an `A`-point of `G` on an `A`-point of `X`. -/
private def pointSMul {A : CommAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) A)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X) :
    (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X :=
  (e.hom.hom.app (op (op A)) ((fppfHomogeneousQuotientAction H I).app (op (op A))
    (ULift.up x, e.inv.hom.app (op (op A)) (ULift.up z)))).down

private theorem representedQuotientSMulPoints_app {A : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) A)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X) :
    (representedQuotientSMulPoints H I e).app (op (op A))
        (ULift.up (lift (Spec.mapMulEquiv x) z)) =
      ULift.up (pointSMul H I e x z) := by
  have hl {P Q₁ Q₂ : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)} (f : P ⟶ Q₁) (g : P ⟶ Q₂)
      (p : P.obj (op (op A))) :
      (lift f g).app (op (op A)) p = (f.app (op (op A)) p, g.app (op (op A)) p) :=
    Prod.ext (congrArg (fun φ ↦ φ.app (op (op A)) p) (lift_fst f g))
      (congrArg (fun φ ↦ φ.app (op (op A)) p) (lift_snd f g))
  refine (congrArg (fun q ↦ e.hom.hom.app (op (op A))
    ((fppfHomogeneousQuotientAction H I).app (op (op A)) q)) (hl _ _ _)).trans ?_
  have h₁ : (((CommAlgCat.pointsSheafFunctor R).map (fst _ X)).hom ≫
      (pointsPresheafUliftIsoPointsSheaf H).inv).app (op (op A))
        (ULift.up (lift (Spec.mapMulEquiv x) z)) = ULift.up x :=
    (congrArg (fun q ↦ (pointsPresheafUliftIsoPointsSheaf H).inv.app (op (op A)) (ULift.up q))
      (lift_fst (Spec.mapMulEquiv x) z)).trans
      ((pointsPresheafUliftIsoPointsSheaf_inv_app_apply H (op (op A)) _).trans
        (congrArg ULift.up (Spec.mapMulEquiv.symm_apply_apply x)))
  have h₂ : (((CommAlgCat.pointsSheafFunctor R).map (snd _ X)).hom ≫ e.inv.hom).app (op (op A))
      (ULift.up (lift (Spec.mapMulEquiv x) z)) = e.inv.hom.app (op (op A)) (ULift.up z) :=
    congrArg (fun q ↦ e.inv.hom.app (op (op A)) (ULift.up q)) (lift_snd (Spec.mapMulEquiv x) z)
  rw [h₁, h₂]
  rfl

private theorem lift_representedQuotientSMul {A : CommAlgCat.{u} R}
    (x : HopfAlgebra.points (R := R) (H := H) A)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X) :
    lift (Spec.mapMulEquiv x) z ≫ representedQuotientSMul H I e = pointSMul H I e x z := by
  have h := congrArg
    (fun φ ↦ (φ.hom.app (op (op A)) (ULift.up (lift (Spec.mapMulEquiv x) z))).down)
    ((CommAlgCat.fullyFaithfulPointsSheafFunctor R).map_preimage
      (ObjectProperty.homMk (representedQuotientSMulPoints H I e)))
  exact h.trans (congrArg ULift.down (representedQuotientSMulPoints_app H I e x z))

private theorem inv_hom_app_hom_hom_app (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (w : (fppfHomogeneousQuotient H I).obj.obj A) : e.inv.hom.app A (e.hom.hom.app A w) = w :=
  congrArg (fun φ ↦ φ.hom.app A w) e.hom_inv_id

private theorem pointSMul_one {A : CommAlgCat.{u} R}
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X) :
    pointSMul H I e 1 z = z :=
  (congrArg (fun w ↦ (e.hom.hom.app (op (op A)) w).down)
    ((instMulActionPointsFppfHomogeneousQuotient H I (op (op A))).one_smul
      (e.inv.hom.app (op (op A)) (ULift.up z)))).trans
    (congrArg ULift.down (congrArg (fun φ ↦ φ.hom.app (op (op A)) (ULift.up z)) e.inv_hom_id))

private theorem pointSMul_mul {A : CommAlgCat.{u} R}
    (x y : HopfAlgebra.points (R := R) (H := H) A)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X) :
    pointSMul H I e (x * y) z = pointSMul H I e x (pointSMul H I e y z) :=
  congrArg (fun w ↦ (e.hom.hom.app (op (op A)) w).down)
    (((instMulActionPointsFppfHomogeneousQuotient H I (op (op A))).mul_smul x y
      (e.inv.hom.app (op (op A)) (ULift.up z))).trans
      (congrArg (fun w ↦ (fppfHomogeneousQuotientAction H I).app (op (op A)) (ULift.up x, w))
        (inv_hom_app_hom_hom_app H I e _ _).symm))

private theorem pointSMul_mapMulEquiv_comp_representedQuotientProjection {A : CommAlgCat.{u} R}
    (x g : HopfAlgebra.points (R := R) (H := H) A) :
    pointSMul H I e x (Spec.mapMulEquiv g ≫ representedQuotientProjection H I e) =
      Spec.mapMulEquiv (x * g) ≫ representedQuotientProjection H I e := by
  rw [mapMulEquiv_comp_representedQuotientProjection H I e (x * g), pointSMul,
    mapMulEquiv_comp_representedQuotientProjection H I e g]
  exact congrArg (fun w ↦ (e.hom.hom.app (op (op A)) w).down)
    ((congrArg (fun w ↦ (fppfHomogeneousQuotientAction H I).app (op (op A)) (ULift.up x, w))
      (inv_hom_app_hom_hom_app H I e _ _)).trans
      (smul_fppfHomogeneousQuotientProjection_app H I (op (op A)) x g))

private theorem representedQuotientSMul_one :
    η ▷ X ≫ representedQuotientSMul H I e = (λ_ X).hom := over_hom_ext_of_spec fun A p ↦ by
  have hp : p = lift (toUnit _) (p ≫ snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (lift_snd _ _).symm
  rw [hp, lift_whiskerRight_assoc, ← Hom.one_def,
    ← map_one (Spec.mapMulEquiv (R := R) (S := H) (T := A)), lift_representedQuotientSMul,
    pointSMul_one, leftUnitor_hom, lift_snd]

private theorem representedQuotientSMul_mul :
    μ ▷ X ≫ representedQuotientSMul H I e =
      (α_ _ _ X).hom ≫ _ ◁ representedQuotientSMul H I e ≫ representedQuotientSMul H I e :=
  over_hom_ext_of_spec fun A p ↦ by
    obtain ⟨x, hx⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _ ≫ fst _ _)
    obtain ⟨y, hy⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _ ≫ snd _ _)
    have hp : p = lift (lift (Spec.mapMulEquiv x) (Spec.mapMulEquiv y)) (p ≫ snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [lift_fst, hx, hy, ← comp_lift, lift_comp_fst_snd]) (lift_snd _ _).symm
    rw [hp, lift_whiskerRight_assoc, ← Hom.mul_def, ← map_mul, lift_representedQuotientSMul,
      lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, lift_representedQuotientSMul,
      lift_representedQuotientSMul, pointSMul_mul]

/-- **The left action of `G` on a scheme representing `G/N`.** If `e` identifies the fppf
homogeneous quotient `G/N` with the sheaf of points of `X`, the action `G × G/N ⟶ G/N` of
`CommHopfAlgCat.fppfHomogeneousQuotientAction` is induced by an action `G ⊗ X ⟶ X` of the
group scheme `G = Spec H` on `X`, in schemes over `Spec R`. It makes the projection
`Spec H ⟶ X` equivariant (`CommHopfAlgCat.isModHom_representedQuotientProjection`), and it is the
only action with this property (`CommHopfAlgCat.eq_representedQuotientModObj`). -/
@[instance_reducible]
def representedQuotientModObj :
    ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X where
  smul := representedQuotientSMul H I e
  one_smul := representedQuotientSMul_one H I e
  mul_smul := representedQuotientSMul_mul H I e

attribute [local instance] ModObj.regular

/-- With the action `representedQuotientModObj`, the projection `Spec H ⟶ X` is `G`-equivariant
for the action of `G` on itself by left multiplication. -/
theorem isModHom_representedQuotientProjection :
    letI := representedQuotientModObj H I e
    IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (representedQuotientProjection H I e) := by
  let := representedQuotientModObj H I e
  have key : μ ≫ representedQuotientProjection H I e =
      _ ◁ representedQuotientProjection H I e ≫ representedQuotientSMul H I e :=
    over_hom_ext_of_spec fun A p ↦ by
      obtain ⟨x, hx⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _)
      obtain ⟨g, hg⟩ := Spec.mapMulEquiv.surjective (p ≫ snd _ _)
      have hp : p = lift (Spec.mapMulEquiv x) (Spec.mapMulEquiv g) :=
        CartesianMonoidalCategory.hom_ext _ _ (by rw [hx, lift_fst]) (by rw [hg, lift_snd])
      rw [hp, ← Category.assoc, ← Hom.mul_def, ← map_mul, lift_whiskerLeft_assoc,
        lift_representedQuotientSMul, pointSMul_mapMulEquiv_comp_representedQuotientProjection]
  -- `IsModHom.smul_hom` unfolds to `key`: the regular action map is `μ`, and the action of the
  -- monoidal category on itself is whiskering.
  exact ⟨key⟩

end Action

section Equivariance

attribute [local instance] ModObj.regular

variable {I J : HopfIdeal R H} {X Y : Over (Spec (CommRingCat.of R))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)

/-- Restricting a ground-ring point `g` of `G` to `Spec A` gives its extension to `A`. -/
private theorem spec_map_comp_mapMulEquiv_extendPoint (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (Spec.map (CommRingCat.ofHom (CommAlgCat.ofHom (Algebra.ofId R A)).hom.toRingHom)).asOver
        (Spec (CommRingCat.of R)) ≫ Spec.mapMulEquiv g =
      Spec.mapMulEquiv (HopfAlgebra.extendPoint H A g) := by
  rw [← mapMulEquiv_mapValue]
  congr 1
  conv_lhs => rw [← HopfAlgebra.extendPoint_self H g]
  exact HopfAlgebra.mapPoints_extendPoint _ g

variable {H}

/-- An identity between `A`-points of a scheme `Y` holds as soon as it holds after every
restriction along which a given `A`-point `z` of `X` becomes the image of a point of `G`. Such
restrictions form an fppf covering, since `G ⟶ G/N` is fppf locally surjective. -/
private theorem eq_of_forall_spec_map_comp_eq_mapMulEquiv_comp {A : CommAlgCat.{u} R}
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ X)
    {t₁ t₂ : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ Y}
    (h : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B) (g : HopfAlgebra.points (R := R) (H := H) B),
      (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ z =
          Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI →
        (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ t₁ =
          (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ t₂) :
    t₁ = t₂ := by
  refine congrArg ULift.down (eq_of_forall_fppfHomogeneousQuotient_map_eq_projection H I
    (CommAlgCat.pointsSheaf Y) (eI.inv.hom.app (op (op A)) (ULift.up z))
    (t₁ := ULift.up t₁) (t₂ := ULift.up t₂) fun B f g hg ↦ ?_)
  have hzz : eI.hom.hom.app (op (op A)) (eI.inv.hom.app (op (op A)) (ULift.up z)) = ULift.up z :=
    congrArg (fun φ ↦ φ.hom.app (op (op A)) (ULift.up z)) eI.inv_hom_id
  have h₁ : (CommAlgCat.pointsSheaf X).obj.map f
      (eI.hom.hom.app (op (op A)) (eI.inv.hom.app (op (op A)) (ULift.up z))) =
        eI.hom.hom.app B ((fppfHomogeneousQuotientProjection H I).app B (ULift.up g)) := by
    rw [← hg]
    exact (NatTrans.naturality_apply eI.hom.hom f _).symm
  -- Restriction along `f` is precomposition with the spectrum of the algebra map `f.unop.unop`.
  have hf : (algSpec (CommRingCat.of R)).map f.unop =
      (Spec.map (CommRingCat.ofHom f.unop.unop.hom.toRingHom)).asOver
        (Spec (CommRingCat.of R)) :=
    Over.OverMorphism.ext (by rw [algSpec_map_left]; rfl)
  rw [hzz] at h₁
  have h₂ := (CommAlgCat.pointsSheaf_obj_map X f z).symm.trans h₁
  rw [hf] at h₂
  refine (CommAlgCat.pointsSheaf_obj_map Y f t₁).trans
    (Eq.trans ?_ (CommAlgCat.pointsSheaf_obj_map Y f t₂).symm)
  rw [hf]
  exact congrArg ULift.up (h B.unop.unop f.unop.unop g ((congrArg ULift.down h₂).trans
    (mapMulEquiv_comp_representedQuotientProjection H I eI g).symm))

variable (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (h : J.conjugate g ≤ I)

variable (H) in
/-- **The morphism `xP ↦ xgQ` of representing schemes.** For a ground-ring point `g` of `G` with
`g⁻¹Pg ⊆ Q`, the morphism `X ⟶ Y` over `Spec R` inducing `fppfHomogeneousQuotientRightMul` on
sheaves of points. -/
def representedQuotientRightMul : X ⟶ Y :=
  (CommAlgCat.fullyFaithfulPointsSheafFunctor R).preimage
    (eI.inv ≫ fppfHomogeneousQuotientRightMul H g h ≫ eJ.hom)

/-- On fppf sheaves of points, `representedQuotientRightMul` is `fppfHomogeneousQuotientRightMul`
conjugated by the representing isomorphisms. -/
@[simp]
theorem pointsSheafFunctor_map_representedQuotientRightMul :
    (CommAlgCat.pointsSheafFunctor R).map (representedQuotientRightMul H eI eJ g h) =
      eI.inv ≫ fppfHomogeneousQuotientRightMul H g h ≫ eJ.hom :=
  (CommAlgCat.fullyFaithfulPointsSheafFunctor R).map_preimage _

/-- **`representedQuotientRightMul` on cosets.** It sends the image in `X` of `x ∈ G(A)` to the
image in `Y` of `xg`, with `g` extended to `A`. -/
@[reassoc]
theorem mapMulEquiv_comp_representedQuotientProjection_comp_representedQuotientRightMul
    {A : CommAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) A) :
    Spec.mapMulEquiv x ≫ representedQuotientProjection H I eI ≫
        representedQuotientRightMul H eI eJ g h =
      Spec.mapMulEquiv (x * HopfAlgebra.extendPoint H A g) ≫
        representedQuotientProjection H J eJ := by
  have hcomp : specPointsHomEquiv H Y
      (representedQuotientProjection H I eI ≫ representedQuotientRightMul H eI eJ g h) =
      fppfHomogeneousQuotientProjection H I ≫ (fppfHomogeneousQuotientRightMul H g h).hom ≫
        eJ.hom.hom := by
    simp
  have happ := congrArg (fun α ↦ (α.app (op (op A)) (ULift.up x)).down) hcomp
  rw [specPointsHomEquiv_apply_app_apply] at happ
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at happ
  rw [fppfHomogeneousQuotientRightMul_app_projection] at happ
  exact happ.trans (mapMulEquiv_comp_representedQuotientProjection H J eJ _).symm

/-- **Evaluation at the base point.** `representedQuotientRightMul` sends the base point `eP` to
the image `gQ` of `g`. -/
theorem mapMulEquiv_one_comp_representedQuotientProjection_comp_representedQuotientRightMul :
    Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) ≫
        representedQuotientProjection H I eI ≫ representedQuotientRightMul H eI eJ g h =
      Spec.mapMulEquiv g ≫ representedQuotientProjection H J eJ := by
  rw [mapMulEquiv_comp_representedQuotientProjection_comp_representedQuotientRightMul, one_mul,
    HopfAlgebra.extendPoint_self]

/-- For the identity point, `xP ↦ xQ` is the morphism of representing schemes induced by the
inclusion `P ⊆ Q`. -/
@[simp]
theorem representedQuotientRightMul_one (h : J.conjugate 1 ≤ I) :
    representedQuotientRightMul H eI eJ 1 h =
      fppfHomogeneousQuotientSchemeMap H (by rwa [HopfIdeal.conjugate_one] at h) eI eJ :=
  (CommAlgCat.pointsSheafFunctor R).map_injective <| by
    rw [pointsSheafFunctor_map_representedQuotientRightMul, fppfHomogeneousQuotientRightMul_one,
      pointsSheafFunctor_map_fppfHomogeneousQuotientSchemeMap]

/-- **Independence of the representative.** The morphism `xP ↦ xgQ` depends only on the coset
`gQ(R)`. -/
theorem representedQuotientRightMul_eq_representedQuotientRightMul_iff
    {g₁ g₂ : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)}
    (h₁ : J.conjugate g₁ ≤ I) (h₂ : J.conjugate g₂ ≤ I) :
    representedQuotientRightMul H eI eJ g₁ h₁ = representedQuotientRightMul H eI eJ g₂ h₂ ↔
      g₁⁻¹ * g₂ ∈ quotientPointsSubgroup H J (CommAlgCat.of R R) := by
  rw [← fppfHomogeneousQuotientRightMul_eq_fppfHomogeneousQuotientRightMul_iff H h₁ h₂,
    ← (CommAlgCat.pointsSheafFunctor R).map_injective.eq_iff,
    pointsSheafFunctor_map_representedQuotientRightMul,
    pointsSheafFunctor_map_representedQuotientRightMul, cancel_epi, cancel_mono]

variable {g} {h}

variable [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X]
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) Y]

/-- **The action on cosets.** For an action of `G` on `X` making the projection
`Spec H ⟶ X` equivariant, an `A`-point `x` of `G` sends the image of `g ∈ G(A)` in `X` to the
image of `xg`. -/
@[simp]
theorem mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (representedQuotientProjection H I eI)]
    {A : CommAlgCat.{u} R} (x g : HopfAlgebra.points (R := R) (H := H) A) :
    Spec.mapMulEquiv x • (Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI) =
      Spec.mapMulEquiv (x * g) ≫ representedQuotientProjection H I eI := by
  rw [← IsModHom.map_smul, map_mul]
  rfl

/-- **Equivariance from cosets.** Let `G` act on `X` and `Y` so that the projection
`Spec H ⟶ X` is equivariant. A morphism `f : X ⟶ Y` is `G`-equivariant as soon as it commutes
with the action on the images in `X` of points of `G`. -/
theorem isModHom_of_mapMulEquiv_mul_comp
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (representedQuotientProjection H I eI)] (f : X ⟶ Y)
    (hf : ∀ (A : CommAlgCat.{u} R) (x g : HopfAlgebra.points (R := R) (H := H) A),
      Spec.mapMulEquiv (x * g) ≫ representedQuotientProjection H I eI ≫ f =
        Spec.mapMulEquiv (S := H) x •
          (Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI ≫ f)) :
    IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) f := by
  have key : γ[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)), X] ≫ f =
      _ ◁ f ≫ γ[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)), Y] :=
    over_hom_ext_of_spec fun A p ↦ by
      obtain ⟨x, hx⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _)
      have hp : p = lift (Spec.mapMulEquiv x) (p ≫ snd _ _) :=
        CartesianMonoidalCategory.hom_ext _ _ (by rw [hx, lift_fst]) (lift_snd _ _).symm
      rw [hp, ← Category.assoc, ← Hom.smul_def, lift_whiskerLeft_assoc, ← Hom.smul_def]
      refine eq_of_forall_spec_map_comp_eq_mapMulEquiv_comp eI (p ≫ snd _ _) fun B φ g hg ↦ ?_
      rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, hg, ← mapMulEquiv_mapValue,
        mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection, ← Category.assoc, hg,
        Category.assoc, hf, Category.assoc]
  exact ⟨key⟩

/-- **Uniqueness of the action.** An action of `G` on a scheme representing `G/N` for which the
projection `Spec H ⟶ X` is equivariant is the action `representedQuotientModObj`. -/
theorem eq_representedQuotientModObj
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (representedQuotientProjection H I eI)] :
    ‹ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X› =
      representedQuotientModObj H I eI := by
  have key : γ[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)), X] =
      representedQuotientSMul H I eI := over_hom_ext_of_spec fun A p ↦ by
    obtain ⟨x, hx⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _)
    have hp : p = lift (Spec.mapMulEquiv x) (p ≫ snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [hx, lift_fst]) (lift_snd _ _).symm
    rw [hp, ← Hom.smul_def]
    refine eq_of_forall_spec_map_comp_eq_mapMulEquiv_comp eI (p ≫ snd _ _) fun B φ g hg ↦ ?_
    rw [ModObj.comp_smul, hg, ← mapMulEquiv_mapValue,
      mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection, comp_lift_assoc, hg,
      ← mapMulEquiv_mapValue, lift_representedQuotientSMul,
      pointSMul_mapMulEquiv_comp_representedQuotientProjection]
  have hext (i₁ i₂ : ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X)
      (h : i₁.smul = i₂.smul) : i₁ = i₂ := by
    obtain ⟨s₁, _, _⟩ := i₁
    obtain ⟨s₂, _, _⟩ := i₂
    obtain rfl : s₁ = s₂ := h
    rfl
  exact hext _ _ key

variable [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
    (representedQuotientProjection H I eI)]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
    (representedQuotientProjection H J eJ)]

/-- **The projections are equivariant.** For closed subgroups `P ⊆ Q`, the morphism `G/P ⟶ G/Q`
of representing schemes induced by the inclusion commutes with the action of `G`. -/
theorem isModHom_fppfHomogeneousQuotientSchemeMap (hJI : J ≤ I) :
    IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (fppfHomogeneousQuotientSchemeMap H hJI eI eJ) :=
  isModHom_of_mapMulEquiv_mul_comp eI _ fun A x g ↦ by
    rw [representedQuotientProjection_comp_fppfHomogeneousQuotientSchemeMap,
      mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection]

/-- For an equivariant morphism `f`, the value of `f` at the image of `x ∈ G(A)` is `x` acting on
the value of `f` at the base point `eP`, restricted to `Spec A`. -/
private theorem mapMulEquiv_comp_representedQuotientProjection_comp_eq_smul (f : X ⟶ Y)
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) f]
    {A : CommAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) A) :
    Spec.mapMulEquiv x ≫ representedQuotientProjection H I eI ≫ f =
      Spec.mapMulEquiv x •
        ((Spec.map (CommRingCat.ofHom (CommAlgCat.ofHom (Algebra.ofId R A)).hom.toRingHom)).asOver
            (Spec (CommRingCat.of R)) ≫
          Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) ≫
            representedQuotientProjection H I eI ≫ f) := by
  have h₁ :
      (Spec.map (CommRingCat.ofHom (CommAlgCat.ofHom (Algebra.ofId R A)).hom.toRingHom)).asOver
          (Spec (CommRingCat.of R)) ≫
        Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) =
      Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) A) := by
    rw [spec_map_comp_mapMulEquiv_extendPoint, map_one]
  calc Spec.mapMulEquiv x ≫ representedQuotientProjection H I eI ≫ f
      = (Spec.mapMulEquiv (x * 1) ≫ representedQuotientProjection H I eI) ≫ f := by
        rw [mul_one, Category.assoc]
    _ = (Spec.mapMulEquiv x •
          (Spec.mapMulEquiv 1 ≫ representedQuotientProjection H I eI)) ≫ f := by
        rw [mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection]
    _ = Spec.mapMulEquiv x • ((Spec.mapMulEquiv 1 ≫ representedQuotientProjection H I eI) ≫ f) :=
        IsModHom.map_smul _ _ _
    _ = _ := by rw [Category.assoc, reassoc_of% h₁]

/-- **Equivariant morphisms are determined by the base point.** Two `G`-equivariant morphisms
`X ⟶ Y` that agree at the base point `eP`, the image of `1 ∈ G(R)`, are equal. -/
theorem eq_of_isModHom_of_mapMulEquiv_one_comp_eq {f₁ f₂ : X ⟶ Y}
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) f₁]
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) f₂]
    (h : Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) ≫
        representedQuotientProjection H I eI ≫ f₁ =
      Spec.mapMulEquiv (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) ≫
        representedQuotientProjection H I eI ≫ f₂) :
    f₁ = f₂ :=
  representedQuotient_hom_ext H I eI <| over_hom_ext_of_mapMulEquiv fun A x ↦ by
    rw [mapMulEquiv_comp_representedQuotientProjection_comp_eq_smul eI f₁,
      mapMulEquiv_comp_representedQuotientProjection_comp_eq_smul eI f₂, h]

variable (g h) in
/-- **`xP ↦ xgQ` is equivariant.** -/
theorem isModHom_representedQuotientRightMul :
    IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
      (representedQuotientRightMul H eI eJ g h) :=
  isModHom_of_mapMulEquiv_mul_comp eI _ fun A x g' ↦ by
    rw [mapMulEquiv_comp_representedQuotientProjection_comp_representedQuotientRightMul,
      mapMulEquiv_comp_representedQuotientProjection_comp_representedQuotientRightMul,
      mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection, mul_assoc]

end Equivariance

section AlgClosed

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  {I J : HopfIdeal k H} {X Y : Over (Spec (CommRingCat.of k))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection H I eI)]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection H J eJ)]

/-- **Equivariant morphisms over an algebraically closed field.** Over an algebraically closed
field `k`, the `G`-equivariant morphisms `G/P ⟶ G/Q` of representing schemes are exactly the
morphisms `xP ↦ xgQ` for the `k`-points `g` of `G` with `g⁻¹Pg ⊆ Q`. By
`CommHopfAlgCat.representedQuotientRightMul_eq_representedQuotientRightMul_iff` the coset
`gQ(k)` is determined by the morphism. -/
theorem isModHom_iff_exists_eq_representedQuotientRightMul {f : X ⟶ Y} :
    IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) f ↔
      ∃ (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
        (h : J.conjugate g ≤ I), f = representedQuotientRightMul H eI eJ g h := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, h, hfg⟩ ↦ hfg ▸ isModHom_representedQuotientRightMul eI eJ g h⟩
  -- The base point of `f` is a rational point of `Y`, hence the image `gQ` of some `g ∈ G(k)`.
  obtain ⟨g, hg⟩ := exists_mapMulEquiv_comp_representedQuotientProjection_eq H J eJ
    (Spec.mapMulEquiv (1 : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) ≫
      representedQuotientProjection H I eI ≫ f)
  -- Equivariance then gives `f(xP) = xgQ` on points of `G` with values in every algebra.
  have hfx {A : CommAlgCat.{u} k} (x : HopfAlgebra.points (R := k) (H := H) A) :
      Spec.mapMulEquiv x ≫ representedQuotientProjection H I eI ≫ f =
        Spec.mapMulEquiv (x * HopfAlgebra.extendPoint H A g) ≫
          representedQuotientProjection H J eJ := by
    rw [mapMulEquiv_comp_representedQuotientProjection_comp_eq_smul eI f, ← hg, ← Category.assoc,
      spec_map_comp_mapMulEquiv_extendPoint,
      mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection]
  -- Since `pP = P` for `p ∈ P(A)`, the coset `gQ` is fixed by `P`, that is, `g⁻¹Pg ⊆ Q`.
  have h : J.conjugate g ≤ I := by
    refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun A p hp ↦ ?_
    refine (extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate J g A p).mp ?_
    have hpg : Spec.mapMulEquiv (HopfAlgebra.extendPoint H A g) ≫
        representedQuotientProjection H J eJ =
        Spec.mapMulEquiv (p * HopfAlgebra.extendPoint H A g) ≫
          representedQuotientProjection H J eJ := by
      rw [← hfx, ← one_mul (HopfAlgebra.extendPoint H A g), ← hfx, ← Category.assoc,
        ← Category.assoc, ← mapMulEquiv_mul_comp_representedQuotientProjection H I eI 1 ⟨p, hp⟩,
        one_mul]
    simpa only [mul_assoc] using
      (mapMulEquiv_comp_representedQuotientProjection_eq_iff H J eJ _ _).mp hpg
  have := isModHom_representedQuotientRightMul eI eJ g h
  exact ⟨g, h, eq_of_isModHom_of_mapMulEquiv_one_comp_eq eI (hg.symm.trans
    (mapMulEquiv_one_comp_representedQuotientProjection_comp_representedQuotientRightMul
      eI eJ g h).symm)⟩

end AlgClosed


end

end CommHopfAlgCat
