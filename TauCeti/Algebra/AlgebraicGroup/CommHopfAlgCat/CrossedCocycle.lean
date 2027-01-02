/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.GroupTheory.CrossedCocycle.CoefficientExtension
public import TauCeti.GroupTheory.CrossedCocycle.Twist
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.Category.CommAlgCat.HasColimits
import TauCeti.GroupTheory.CrossedCocycle.Corepresentable
import TauCeti.GroupTheory.CrossedCocycle.Lift

/-!
# Twisting actions on affine group schemes by crossed cocycles

On the coordinate ring, compose the given automorphism with the inner automorphism
associated to the cocycle value. On points the resulting action is
`θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`. Its fixed points represent the stabilizer of `c` under the
gauge action.

If an algebra `A` corepresents the functor of crossed cocycles with values in the points of `G`,
then `Spec A` is the scheme of crossed cocycles. The identity of `A` classifies the
universal crossed cocycle, and every other crossed cocycle is an image of it. This holds for each
corepresentable subfunctor of the crossed cocycles.

The orbit map `g ↦ g • c` of a crossed cocycle `c` with values in `G(R)` is a morphism from `G` to
the scheme of crossed cocycles. The file defines it on coordinate rings.

## Main declarations

* `cocycleTwist` defines the action on the coordinate ring.
* `mapCocycle` extends the values of the cocycle from `R` to an `R`-algebra.
* `pointsAction_cocycleTwist` computes the twisted action on points.
* `map_mapCocycle` states that this extension is natural in the `R`-algebra.
* `TauCeti.crossedCocycleFunctor.mapCocycle_pointsFunctor` states that it is the extension of the
  coefficients for the functor of points.
* `cocycleTwist_eq_cocycleTwist_iff` states that two twists agree exactly when the quotients of the
  values of the cocycles are central.
* `cocycleTwist_smul` identifies gauge transformations with conjugation of the twist.
* `cocycleFunctor` is the functor of crossed cocycles with values in the points of `G`. It is
  corepresentable (`isCorepresentable_cocycleFunctor`). This holds for each action on the functor of
  points of `G` (`isCorepresentable_crossedCocycleFunctor_pointsFunctor`).
* `cocycleFunctor_map_eq_map` states that this functor acts on homomorphisms by the change of
  coefficients.
* `CategoryTheory.Functor.CorepresentableBy.universalCrossedCocycle` is the universal crossed
  cocycle of a corepresentable subfunctor.
* `CategoryTheory.Functor.CorepresentableBy.coe_homEquiv_eq_map_universalCrossedCocycle`
  states that the crossed cocycle classified by `g` is the image of the universal one under `g`.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_eq_map_of_homEquiv_id_eq` is the same
  statement for the functor of all crossed cocycles.
* `CategoryTheory.Functor.CorepresentableBy.crossedCocycleOrbitHom` is the homomorphism of
  coordinate rings of the orbit map of a crossed cocycle.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_ofHom_crossedCocycleOrbitHom` states that the
  orbit map sends the universal point `x` of `G` to `x • c`.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_ofHom_crossedCocycleOrbitHom_comp` computes the
  orbit map on points.
* `CategoryTheory.Functor.CorepresentableBy.crossedCocycleOrbitHom_smul` compares the orbit maps of
  gauge equivalent crossed cocycles. They have the same image, the orbit, by
  `CategoryTheory.Functor.CorepresentableBy.range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit`.
* `CategoryTheory.Functor.CorepresentableBy.finiteType_of_crossedCocycle` states that the scheme of
  crossed cocycles of a finitely generated monoid with values in a group of finite type is of finite
  type.
-/

public section

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe u v w w' w''

variable {R : Type u} [CommRing R] {Θ : Type w} [Monoid Θ]

section Twist

variable {H : _root_.CommHopfAlgCat.{u} R}

/-- The twist of an action `ρ` of `Θ` on `G` by a crossed cocycle `c` with values in `G(R)`. On
points, it is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, see
`TauCeti.CommHopfAlgCat.pointsAction_cocycleTwist`. -/
noncomputable def cocycleTwist (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) :
    Θ →* Aut H where
  toFun θ := H.innerAut (c θ) * ρ θ
  map_one' := by simp
  map_mul' s t := by
    rw [c.apply_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ (ρ s), innerAut_pointsAction]
    simp only [mul_assoc]

/-- The twisted action on the coordinate ring is the product of an inner automorphism and the given
action. -/
@[simp]
theorem cocycleTwist_apply (ρ : Θ →* Aut H) (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ c θ = H.innerAut (c θ) * ρ θ :=
  (rfl)

/-- The twist by the trivial cocycle is the given action. -/
@[simp]
theorem cocycleTwist_one (ρ : Θ →* Aut H) : cocycleTwist ρ 1 = ρ :=
  MonoidHom.ext fun θ ↦ by simp

/-- The twists by two crossed cocycles agree exactly when the quotients of their values are central
points. -/
theorem cocycleTwist_eq_cocycleTwist_iff {ρ : Θ →* Aut H}
    {c c' : CrossedCocycle (pointsAction ρ R)} :
    cocycleTwist ρ c = cocycleTwist ρ c' ↔ ∀ θ, HopfAlgebra.IsCentralPoint (c θ / c' θ) :=
  MonoidHom.ext_iff.trans <| forall_congr' fun θ ↦ by
    rw [cocycleTwist_apply, cocycleTwist_apply, mul_left_inj,
      ← _root_.CommHopfAlgCat.innerAut_eq_one_iff, map_div, div_eq_one]

/-- Gauge-equivalent cocycles give conjugate twisted actions. -/
theorem cocycleTwist_smul (ρ : Θ →* Aut H) (g : WithConv (H →ₐ[R] R))
    (c : CrossedCocycle (pointsAction ρ R)) (θ : Θ) :
    cocycleTwist ρ (g • c) θ = H.innerAut g * cocycleTwist ρ c θ * (H.innerAut g)⁻¹ := by
  rw [cocycleTwist_apply, cocycleTwist_apply, CrossedCocycle.smul_apply,
    map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc]
  rw [← innerAut_pointsAction ρ θ g, inv_mul_cancel_left]

end Twist

section MapCocycle

variable {H : _root_.CommHopfAlgCat.{v} R}

/-- The crossed cocycle with values in `G(A)` of a crossed cocycle with values in `G(R)`. -/
noncomputable def mapCocycle {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] : CrossedCocycle (pointsAction ρ A) :=
  c.map (AlgHom.mapValue (Algebra.ofId R A)) (mapValue_pointsAction ρ (Algebra.ofId R A))

/-- The values of the crossed cocycle with values in `G(A)`. -/
@[simp]
theorem mapCocycle_apply {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) (A : Type w')
    [CommRing A] [Algebra R A] (θ : Θ) :
    mapCocycle c A θ = AlgHom.mapValue (Algebra.ofId R A) (c θ) :=
  CrossedCocycle.map_apply _ _ c θ

/-- Extending a cocycle to the base ring leaves it unchanged. -/
@[simp]
theorem mapCocycle_self {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) :
    mapCocycle c R = c := by
  ext θ x
  simp

/-- Extending the trivial cocycle gives the trivial cocycle. -/
@[simp]
theorem mapCocycle_one {ρ : Θ →* Aut H} (A : Type w') [CommRing A] [Algebra R A] :
    mapCocycle (1 : CrossedCocycle (pointsAction ρ R)) A = 1 := by
  rw [mapCocycle, CrossedCocycle.map_one]

/-- Extending the coefficients commutes with the gauge action. -/
@[simp]
theorem mapCocycle_smul {ρ : Θ →* Aut H} (g : WithConv (H →ₐ[R] R))
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    mapCocycle (g • c) A = AlgHom.mapValue (Algebra.ofId R A) g • mapCocycle c A := by
  rw [mapCocycle, CrossedCocycle.map_smul, mapCocycle]

/-- Extending the coefficients of a crossed cocycle is natural in the algebra of values. -/
@[simp]
theorem map_mapCocycle {ρ : Θ →* Aut H} (c : CrossedCocycle (pointsAction ρ R)) {A : Type w'}
    [CommRing A] [Algebra R A] {B : Type w''} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    (mapCocycle c A).map (AlgHom.mapValue f) (mapValue_pointsAction ρ f) = mapCocycle c B := by
  ext1 θ
  simp only [CrossedCocycle.map_apply, mapCocycle_apply, AlgHom.mapValue_mapValue_ofId]

/-- For the functor of points of an affine group with an action `ρ` on its coordinate ring, the
extension of the coefficients `TauCeti.crossedCocycleFunctor.mapCocycle` is
`TauCeti.CommHopfAlgCat.mapCocycle`. -/
@[simp]
theorem _root_.TauCeti.crossedCocycleFunctor.mapCocycle_pointsFunctor (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (T : CommAlgCat.{u} R) :
    crossedCocycleFunctor.mapCocycle (HopfAlgebra.pointsFunctor (R := R) (H := H))
        (fun S ↦ pointsAction ρ S) (fun _ _ f θ x ↦ mapValue_pointsAction ρ f.hom θ x) c T =
      mapCocycle c T :=
  CrossedCocycle.ext fun θ ↦
    (crossedCocycleFunctor.mapCocycle_apply (HopfAlgebra.pointsFunctor (R := R) (H := H))
      (fun S ↦ pointsAction ρ S) _ c T θ).trans <|
      (HopfAlgebra.pointsFunctor_map_eq_mapValue _ _).trans (mapCocycle_apply c T θ).symm

end MapCocycle

section CocycleFunctor

variable {H : _root_.CommHopfAlgCat.{v} R} (ρ : Θ →* Aut H)

/-- The functor of crossed cocycles of `Θ` with values in the points of the affine group `Spec H`,
on commutative `R`-algebras, for an action `ρ` of `Θ` on `H`. -/
noncomputable abbrev cocycleFunctor : CommAlgCat.{w'} R ⥤ Type (max v w w') :=
  crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := R) (H := H)) (fun S ↦ pointsAction ρ S)
    fun _ _ f θ x ↦ mapValue_pointsAction ρ f.hom θ x

/-- A homomorphism `g` of `R`-algebras acts on crossed cocycles by the change of coefficients
`AlgHom.mapValue g.hom`. The priority is high, so that `simp` uses this form and not the general
`TauCeti.crossedCocycleFunctor_map_eq_map`. -/
@[simp high]
theorem cocycleFunctor_map_eq_map {A B : CommAlgCat.{w'} R} (g : A ⟶ B)
    (c : CrossedCocycle (pointsAction ρ A)) :
    (cocycleFunctor ρ).map g c =
      c.map (AlgHom.mapValue g.hom) (mapValue_pointsAction ρ g.hom) :=
  -- By definition, `pointsFunctor` sends `g` to `AlgHom.mapValue g.hom`.
  crossedCocycleFunctor_map_eq_map (HopfAlgebra.pointsFunctor (R := R) (H := H))
    (fun S ↦ pointsAction ρ S) (fun _ _ f θ x ↦ mapValue_pointsAction ρ f.hom θ x) g c

/-- **The crossed cocycles with values in an affine group form an affine scheme**: the functor of
crossed cocycles is corepresentable, for each monoid `Θ` that is small relative to the universe of
the coordinate ring. Here `Θ` acts on the functor of points of the affine group. -/
instance isCorepresentable_crossedCocycleFunctor_pointsFunctor [Small.{v} Θ] {H : Type v}
    [CommRing H] [HopfAlgebra R H]
    (φ : ∀ S, Θ →* MulAut ((HopfAlgebra.pointsFunctor (R := R) (H := H)).obj S))
    (hφ : ∀ ⦃S T : CommAlgCat.{v} R⦄ (b : S ⟶ T) (θ : Θ)
      (g : (HopfAlgebra.pointsFunctor (R := R) (H := H)).obj S),
      (HopfAlgebra.pointsFunctor (R := R) (H := H)).map b (φ S θ g) =
        φ T θ ((HopfAlgebra.pointsFunctor (R := R) (H := H)).map b g)) :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := R) (H := H)) φ hφ).IsCorepresentable :=
  have : Small.{v} R := small_of_injective (Bialgebra.algebraMap_injective (R := R) H)
  have := Limits.hasCoproductsOfShape_of_small.{v} (CommAlgCat.{v} R) Θ
  have := Limits.hasCoproductsOfShape_of_small.{v} (CommAlgCat.{v} R) (Θ × Θ)
  (crossedCocycleFunctor.corepresentableByCoequalizer _ _ _
    (HopfAlgebra.pointsCorepresentableBy (R := R) H)).isCorepresentable

/-- The functor of crossed cocycles is corepresentable for the action on the points that an action
on the coordinate ring induces. This is a case of the previous instance, which instance search does
not find for `TauCeti.CommHopfAlgCat.cocycleFunctor`. -/
instance isCorepresentable_cocycleFunctor [Small.{v} Θ] :
    (cocycleFunctor.{u, v, w, v} ρ).IsCorepresentable :=
  isCorepresentable_crossedCocycleFunctor_pointsFunctor _ _

end CocycleFunctor

/-- The twisted action on points is the action `θ ⋆ x = c(θ) θ(x) c(θ)⁻¹`, which is the twist of the
action on points by the cocycle with values in `G(A)`. -/
@[simp]
theorem pointsAction_cocycleTwist {H : _root_.CommHopfAlgCat.{u} R} (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction (cocycleTwist ρ c) A = (mapCocycle c A).twistAction := by
  refine MonoidHom.ext fun θ ↦ MulEquiv.ext fun x ↦ ?_
  rw [CrossedCocycle.twistAction_apply, mapCocycle_apply, ← pointsAction_innerAut]
  ext h
  rw [pointsAction_apply_apply, pointsAction_apply_apply, pointsAction_apply_apply,
    cocycleTwist_apply, mul_inv_rev]
  simp

end TauCeti.CommHopfAlgCat

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat

universe u v w w'

section UniversalCrossedCocycle

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {Θ : Type w} [Monoid Θ]
  {ρ : Θ →* Aut H} {T : Subfunctor (cocycleFunctor ρ)} {A : CommAlgCat.{w'} R}
  (e : T.toFunctor.CorepresentableBy A)

/-- The universal crossed cocycle of a corepresentable subfunctor of the crossed cocycles. -/
def universalCrossedCocycle : CrossedCocycle (pointsAction ρ A) :=
  (e.homEquiv (𝟙 A)).val

/-- The universal cocycle is the cocycle classified by the identity. Not a `simp` lemma: `simp`
rewrites the type of the point through `CategoryTheory.Subfunctor.toFunctor_obj`. -/
theorem coe_homEquiv_id_eq_universalCrossedCocycle :
    (e.homEquiv (𝟙 A)).val = e.universalCrossedCocycle :=
  (rfl)

/-- The universal cocycle lies in the subfunctor. -/
theorem universalCrossedCocycle_mem : e.universalCrossedCocycle ∈ T.obj A :=
  (e.homEquiv (𝟙 A)).property

/-- The cocycle classified by `g` is the image of the universal cocycle under `g`. -/
theorem coe_homEquiv_eq_map_universalCrossedCocycle {B : CommAlgCat.{w'} R} (g : A ⟶ B) :
    (e.homEquiv g).val = e.universalCrossedCocycle.map (AlgHom.mapValue g.hom)
      (mapValue_pointsAction ρ g.hom) := by
  rw [e.homEquiv_eq g]
  -- The subfunctor `T` acts on morphisms as the functor of crossed cocycles does.
  exact cocycleFunctor_map_eq_map ρ g e.universalCrossedCocycle

/-- If `A` corepresents the crossed cocycles and `c` is the crossed cocycle that corresponds to the
identity of `A`, then a homomorphism `g` corresponds to the image of `c` under `g`. -/
theorem homEquiv_eq_map_of_homEquiv_id_eq (e : (cocycleFunctor ρ).CorepresentableBy A)
    {c : CrossedCocycle (pointsAction ρ A)} (hc : e.homEquiv (𝟙 A) = c) {B : CommAlgCat.{w'} R}
    (g : A ⟶ B) :
    e.homEquiv g = c.map (AlgHom.mapValue g.hom) (mapValue_pointsAction ρ g.hom) := by
  rw [e.homEquiv_eq g, hc, cocycleFunctor_map_eq_map]

end UniversalCrossedCocycle

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {Θ : Type w} [Monoid Θ]
  {ρ : Θ →* Aut H} {A : CommAlgCat.{v} R}
  (e : (cocycleFunctor ρ).CorepresentableBy A)

/-- The coordinate ring of the orbit map `g ↦ g • c` of a crossed cocycle `c` with values in `G(R)`.
It is the homomorphism from the coordinate ring `A` of the scheme of crossed cocycles to `H` that
classifies the gauge transform of `c` by the universal point of `G`. -/
noncomputable def crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ R)) : A →ₐ[R] H :=
  ((e.homEquiv (Y := .of R H)).symm (toConv (AlgHom.id R H) • mapCocycle c H)).hom

/-- The orbit map sends the universal point `x` of `G`, the identity of `H`, to the crossed cocycle
`x • c`. -/
@[simp]
theorem homEquiv_ofHom_crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ R)) :
    e.homEquiv (CommAlgCat.ofHom (e.crossedCocycleOrbitHom c)) =
      toConv (AlgHom.id R H) • mapCocycle c H :=
  (e.homEquiv (Y := .of R H)).apply_symm_apply _

/-- The orbit map sends a point `g` of `G(S)` to the crossed cocycle `g • c`. -/
@[simp]
theorem homEquiv_ofHom_crossedCocycleOrbitHom_comp (c : CrossedCocycle (pointsAction ρ R))
    {S : CommAlgCat.{v} R} (g : CommAlgCat.of R H ⟶ S) :
    e.homEquiv (CommAlgCat.ofHom (e.crossedCocycleOrbitHom c) ≫ g) =
      toConv g.hom • mapCocycle c S := by
  have hg : AlgHom.mapValue g.hom (toConv (AlgHom.id R H)) = toConv g.hom := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id]
  -- The value of the functor at `g` is `CrossedCocycle.map`, by definition of the functor.
  have hm : e.homEquiv (CommAlgCat.ofHom (e.crossedCocycleOrbitHom c) ≫ g) =
      CrossedCocycle.map (AlgHom.mapValue g.hom) (mapValue_pointsAction ρ g.hom)
        (e.homEquiv (CommAlgCat.ofHom (e.crossedCocycleOrbitHom c))) :=
    e.homEquiv_comp g _
  -- The types are written with `pointsAction`, not with the functor, so that `rw` finds the terms.
  have hs : CrossedCocycle.map (α := pointsAction ρ H) (α' := pointsAction ρ S)
      (AlgHom.mapValue g.hom) (mapValue_pointsAction ρ g.hom)
        (toConv (AlgHom.id R H) • mapCocycle c H) = toConv g.hom • mapCocycle c S := by
    rw [CrossedCocycle.map_smul, hg, map_mapCocycle]
  exact hm.trans ((congrArg (CrossedCocycle.map (AlgHom.mapValue g.hom)
    (mapValue_pointsAction ρ g.hom)) (e.homEquiv_ofHom_crossedCocycleOrbitHom c)).trans hs)

/-- The composite of the orbit map of `c` with a point `g` of `G(S)` classifies the crossed cocycle
`g • c`. -/
theorem comp_crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ R)) {S : Type v}
    [CommRing S] [Algebra R S] (g : H →ₐ[R] S) :
    g.comp (e.crossedCocycleOrbitHom c) =
      ((e.homEquiv (Y := .of R S)).symm (toConv g • mapCocycle c S)).hom :=
  congrArg CommAlgCat.Hom.hom ((Equiv.eq_symm_apply _).2
    (e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c (S := .of R S) (CommAlgCat.ofHom g)))

/-- The orbit map of a gauge transform `g • c` is the orbit map of `c` after the right translation
of `G` by `g`. -/
theorem crossedCocycleOrbitHom_smul (g : WithConv (H →ₐ[R] R))
    (c : CrossedCocycle (pointsAction ρ R)) :
    e.crossedCocycleOrbitHom (g • c) =
      (HopfAlgebra.rightTranslationAlgHom g).comp (e.crossedCocycleOrbitHom c) := by
  have h₁ := e.homEquiv_ofHom_crossedCocycleOrbitHom_comp (g • c)
    (S := .of R H) (CommAlgCat.ofHom (AlgHom.id R H))
  have h₂ := e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c (S := .of R H)
    (CommAlgCat.ofHom (HopfAlgebra.rightTranslationAlgHom g))
  have h₃ : toConv (AlgHom.id R H) • mapCocycle (g • c) H =
      toConv (HopfAlgebra.rightTranslationAlgHom g) • mapCocycle c H := by
    rw [mapCocycle_smul, smul_smul, HopfAlgebra.toConv_rightTranslationAlgHom]
  exact congrArg CommAlgCat.Hom.hom (e.homEquiv.injective (h₁.trans (h₃.trans h₂.symm)))

/-- The orbits of two gauge equivalent crossed cocycles are the same subset of the scheme of
crossed cocycles. -/
theorem range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit
    {c c' : CrossedCocycle (pointsAction ρ R)}
    (h : c' ∈ MulAction.orbit (WithConv (H →ₐ[R] R)) c) :
    Set.range (PrimeSpectrum.comap (e.crossedCocycleOrbitHom c' : A →+* H)) =
      Set.range (PrimeSpectrum.comap (e.crossedCocycleOrbitHom c : A →+* H)) := by
  obtain ⟨g, hg⟩ := h
  obtain rfl : g • c = c' := hg
  -- Right translation is an automorphism, so that it is surjective on the prime spectrum.
  have hs : Function.Surjective
      (PrimeSpectrum.comap (HopfAlgebra.rightTranslationAlgHom g : H →+* H)) := by
    intro x
    obtain ⟨y, hy⟩ := (HopfAlgebra.rightTranslationHomeomorph g).surjective x
    refine ⟨y, ?_⟩
    rw [← HopfAlgebra.rightTranslationAlgAut_toAlgHom]
    exact (HopfAlgebra.rightTranslationHomeomorph_apply g y).symm.trans hy
  rw [crossedCocycleOrbitHom_smul]
  refine Eq.trans (congrArg Set.range (funext fun x ↦ ?_)) (hs.range_comp _)
  exact PrimeSpectrum.comap_comp_apply (e.crossedCocycleOrbitHom c : A →+* H)
    (HopfAlgebra.rightTranslationAlgHom g : H →+* H) x

/-- **The scheme of crossed cocycles of a finitely generated monoid is of finite type.** If `H`
is of finite type over `R` and `A` represents the crossed cocycles of a finitely generated monoid
`Θ` with values in `Spec H`, then `A` is of finite type over `R`. The values of the universal
crossed cocycle at generators of `Θ` and of `H` generate `A`. -/
theorem finiteType_of_crossedCocycle {A : CommAlgCat.{w'} R}
    (e : (cocycleFunctor ρ).CorepresentableBy A) [Monoid.FG Θ] [Algebra.FiniteType R H] :
    Algebra.FiniteType R A := by
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := R) (A := H)
  obtain ⟨S, hS, hSfin⟩ := Monoid.fg_iff.1 ‹Monoid.FG Θ›
  let c : CrossedCocycle (pointsAction ρ A) := e.homEquiv (𝟙 A)
  let U : Set A := ⋃ θ ∈ S, (c θ).ofConv '' T
  let B := Algebra.adjoin R U
  have hB (θ : Θ) (hθ : θ ∈ S) (h : H) : (c θ).ofConv h ∈ B := by
    have h₁ : (⊤ : Subalgebra R H).map (c θ).ofConv ≤ B := by
      rw [← hT, AlgHom.map_adjoin]
      exact Algebra.adjoin_mono
        (Set.subset_biUnion_of_mem (u := fun θ ↦ (c θ).ofConv '' (T : Set H)) hθ)
    exact h₁ ⟨h, trivial, rfl⟩
  -- The elements of `Θ` at which `c` has values in `B` are closed under products by the cocycle
  -- condition.
  have hx (θ : Θ) : ∃ x : WithConv (H →ₐ[R] B), AlgHom.mapValue B.val x = c θ := by
    have hθ : θ ∈ Submonoid.closure S := hS ▸ Submonoid.mem_top θ
    induction hθ using Submonoid.closure_induction with
    | mem θ hθ =>
      refine ⟨toConv ((c θ).ofConv.codRestrict B (hB θ hθ)), ?_⟩
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.val_comp_codRestrict, toConv_ofConv]
    | one => exact ⟨1, (map_one _).trans c.apply_one.symm⟩
    | mul θ η _ _ hθ hη =>
      obtain ⟨x, hx⟩ := hθ
      obtain ⟨y, hy⟩ := hη
      exact ⟨x * pointsAction ρ B θ y, by
        rw [map_mul, mapValue_pointsAction, hx, hy, c.apply_mul]⟩
  -- The universal crossed cocycle has values in `B`.
  obtain ⟨c', hc'⟩ := (CrossedCocycle.exists_map_eq_iff_forall_mem_range
    (mapValue_pointsAction ρ B.val) (AlgHom.mapValue_injective Subtype.val_injective)).2 hx
  let f : A ⟶ .of R B := (e.homEquiv (Y := .of R B)).symm c'
  have hf : f ≫ CommAlgCat.ofHom B.val = 𝟙 A := by
    let m : CrossedCocycle (pointsAction ρ B) → CrossedCocycle (pointsAction ρ A) :=
      CrossedCocycle.map (AlgHom.mapValue B.val) (mapValue_pointsAction ρ B.val)
    -- The value of the functor at `B.val` is `CrossedCocycle.map`, by definition of the functor.
    have h₁ : e.homEquiv (f ≫ CommAlgCat.ofHom B.val) = m (e.homEquiv f) := e.homEquiv_comp _ f
    have h₂ : e.homEquiv f = c' := (e.homEquiv (Y := .of R B)).apply_symm_apply c'
    exact e.homEquiv.injective (h₁.trans ((congrArg m h₂).trans hc'))
  refine ⟨Subalgebra.fg_def.2 ⟨U, hSfin.biUnion fun θ _ ↦ T.finite_toSet.image _,
    top_unique fun a _ ↦ ?_⟩⟩
  have ha : (f.hom a : A) = a := congrArg (fun g : A ⟶ A ↦ g.hom a) hf
  exact ha ▸ (f.hom a).property

end CategoryTheory.Functor.CorepresentableBy
