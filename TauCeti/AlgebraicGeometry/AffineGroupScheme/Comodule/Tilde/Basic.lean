/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullbackTilde
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
import TauCeti.CategoryTheory.Aut.Basic

/-!
# The action of an affine group scheme on the quasi-coherent module of a comodule

Let `H` be a commutative Hopf algebra over a commutative ring `R`, so that `G = Spec H` is an
affine group scheme over `Spec R`, and let `V` be a right `H`-comodule. A point `g` of `G` with
values in a scheme `h : T ⟶ Spec R` is an algebra homomorphism `H → Γ(T, ⊤)`, so it acts on
`Γ(T, ⊤) ⊗[R] V` (`TauCeti.Comodule.endOfPoint`). The induced endomorphism of `h^* V~`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeMap`) is an automorphism, multiplicative in `g` and
compatible with restriction in `T`. So the presheaf of groups of points of `G` acts on the
quasi-coherent module `V~` (`TauCeti.Comodule.tildeAction`), functorially in the comodule
(`TauCeti.Comodule.tildeEnd_naturality`).

The action is a left action: if `v ↦ ∑ vᵢ ⊗ hᵢ` is the coaction, then `g` sends `v`
to `∑ g(hᵢ) • vᵢ`, and `g * h` acts by `h` followed by `g`. `TauCeti.Comodule.endOfPoint` is this
action on modules, for points with values in an algebra. Here it is carried to sheaves.

The test scheme `T` is arbitrary, and neither `V` nor `H` has to be finite, projective or flat
over `R`.

The endomorphisms `TauCeti.Comodule.tildeEnd` and their laws need only a commutative bialgebra `H`,
so that `Spec H` is an affine monoid scheme. The antipode makes them automorphisms, in
`TauCeti.Comodule.tildeAction`.

## Main definitions

* `TauCeti.Comodule.tildeEnd V g`: the endomorphism of `h^* V~` given by a point `g`.
* `TauCeti.Comodule.tildeAction H V`: the homomorphism from the presheaf of points of `Spec H` to
  the presheaf of automorphisms of the pullbacks of `V~`.

## Main results

* `TauCeti.Comodule.tildeEnd_app_pullbackTildeToSections`: on the global section given by an element
  of `Γ(T, ⊤) ⊗[R] V`, a point acts through `TauCeti.Comodule.endOfPoint`.
* `TauCeti.Comodule.tildeEnd_app_pullbackTildeSections`: on the global section given by `v : V`, a
  point acts through the coaction.
* `TauCeti.Comodule.tildeEnd_trivial`: every point acts by the identity on a trivial comodule.
* `TauCeti.Comodule.tildeEnd_one`, `TauCeti.Comodule.tildeEnd_mul`: the action laws.
* `TauCeti.Comodule.modulesPullHom_tildeEnd`: compatibility with restriction of the test scheme.
* `TauCeti.Comodule.tildeEnd_corestrict`: a point acts on a corestricted comodule through its image
  under the homomorphism of affine monoid schemes.
* `TauCeti.Comodule.tildeEnd_naturality`: a morphism of comodules commutes with the actions.
* `TauCeti.Comodule.tildeAction_app_hom_hom`, `TauCeti.Comodule.tildeAction_app_inv_hom`: the
  automorphism of a point `g`, and its inverse, are the endomorphisms given by `g` and `g⁻¹`.

## References

* M. Demazure and A. Grothendieck, *SGA 3*, Exposé I, Proposition 4.7.2.
* J. S. Milne, *Algebraic Groups*, corrected 2022 printing, Remark 4.1, for the convention.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct WithConv AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.MonObj

namespace TauCeti

namespace Comodule

open TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H]

section Bialgebra

variable [Bialgebra R H] (V : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]
  {T : Over (Spec (.of R))}

/-- The endomorphism of `h^* V~`, for `h : T ⟶ Spec R`, by which a point `g : T ⟶ Spec H` acts: it
is induced by the action of the corresponding algebra homomorphism on `Γ(T, ⊤) ⊗[R] V`. -/
def tildeEnd (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (Scheme.Modules.pullback T.hom).obj (tilde (ModuleCat.of R V)) ⟶
      (Scheme.Modules.pullback T.hom).obj (tilde (ModuleCat.of R V)) :=
  letI := T.hom.sectionsAlgebra ⊤
  T.hom.pullbackTildeMap (M := .of R V) (N := .of R V)
    (endOfPoint V (schemePointsSectionsMulEquiv H T g).ofConv)

/-- The endomorphism `tildeEnd V g` is induced by the action of the algebra homomorphism of `g`. -/
theorem tildeEnd_eq_pullbackTildeMap (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    tildeEnd V g = T.hom.pullbackTildeMap (M := .of R V) (N := .of R V)
      (endOfPoint V (schemePointsSectionsMulEquiv H T g).ofConv) := by
  rw [tildeEnd]

/-- A point `g` acts on the global section given by `x` in `Γ(T, ⊤) ⊗[R] V` through the action
`TauCeti.Comodule.endOfPoint` of its algebra homomorphism. -/
@[simp↓]
theorem tildeEnd_app_pullbackTildeToSections (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : letI := T.hom.sectionsAlgebra ⊤; Γ(T.left, ⊤) ⊗[R] V) :
    letI := T.hom.sectionsAlgebra ⊤
    (tildeEnd V g).app ⊤ (T.hom.pullbackTildeToSections (.of R V) ⊤ x) =
      T.hom.pullbackTildeToSections (.of R V) ⊤
        (endOfPoint V (schemePointsSectionsMulEquiv H T g).ofConv x) := by
  rw [tildeEnd_eq_pullbackTildeMap, pullbackTildeMap_app_pullbackTildeToSections]

/-- A point `g` acts on the pullback of the global section given by `v` through the coaction: if
`v ↦ ∑ vᵢ ⊗ hᵢ`, then the result is `∑ g^♯(hᵢ) • vᵢ`. -/
@[simp↓]
theorem tildeEnd_app_pullbackTildeSections (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) (v : V) :
    letI := T.hom.sectionsAlgebra ⊤
    (tildeEnd V g).app ⊤ (T.hom.pullbackTildeSections (.of R V) ⊤ v) =
      T.hom.pullbackTildeToSections (.of R V) ⊤
        (pointCochain V (schemePointsSectionsMulEquiv H T g).ofConv
          (coact (R := R) (C := H) v)) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [tildeEnd_eq_pullbackTildeMap, pullbackTildeMap_app_pullbackTildeSections, endOfPoint_one_tmul]

/-- On a trivial comodule every point acts by the identity. The statement is adapted from
Richard Eager's unpublished Lean formalization of Grassmannians. -/
@[simp]
theorem tildeEnd_trivial (V : Type u) [AddCommGroup V] [Module R V]
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (letI : Comodule R H V := trivial
     tildeEnd V g) = 𝟙 _ := by
  let := T.hom.sectionsAlgebra ⊤
  let : Comodule R H V := trivial
  rw [tildeEnd_eq_pullbackTildeMap, endOfPoint_trivial, pullbackTildeMap_id]

/-- The unit of the monoid of points acts as the identity. -/
@[simp]
theorem tildeEnd_one : tildeEnd V (1 : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) = 𝟙 _ := by
  let := T.hom.sectionsAlgebra ⊤
  rw [tildeEnd_eq_pullbackTildeMap, map_one, endOfPoint_convOne, pullbackTildeMap_id]

/-- The action is a left action: `g * h` acts by `h` followed by `g`. -/
@[simp]
theorem tildeEnd_mul (g h : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    tildeEnd V (g * h) = tildeEnd V h ≫ tildeEnd V g := by
  let := T.hom.sectionsAlgebra ⊤
  rw [tildeEnd_eq_pullbackTildeMap, map_mul, endOfPoint_convMul, tildeEnd_eq_pullbackTildeMap,
    tildeEnd_eq_pullbackTildeMap, ← pullbackTildeMap_comp]

/-- The action of points is compatible with restriction along a morphism of test schemes. -/
theorem modulesPullHom_tildeEnd {T' : Over (Spec (.of R))} (f : T' ⟶ T)
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    modulesPullHom (tildeEnd V g) f.left T'.hom T'.hom (Over.w f) (Over.w f) =
      tildeEnd V (f ≫ g) := by
  let := T.hom.sectionsAlgebra ⊤
  let := T'.hom.sectionsAlgebra ⊤
  rw [tildeEnd_eq_pullbackTildeMap, tildeEnd_eq_pullbackTildeMap]
  refine modulesPullHom_pullbackTildeMap f.left (Over.w f) fun v ↦ ?_
  rw [schemePointsSectionsMulEquiv_precomp, endOfPoint_one_tmul, endOfPoint_one_tmul,
    rTensor_pointCochain]

/-- **Corestriction.** For a comodule `V` over `A` and a homomorphism `π : A ⟶ H`, a point `g` of
`Spec H` acts on the corestricted comodule as its image under `Spec π` acts on `V`. -/
@[simp]
theorem tildeEnd_corestrict {A : Type u} [CommRing A] [Bialgebra R A] (V : Type u) [AddCommGroup V]
    [Module R V] [Comodule R A V] (π : A →ₐc[R] H)
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (letI : Comodule R H V := Corestrict π.toCoalgHom
     tildeEnd V g) =
      tildeEnd V (g ≫ (Spec.map (CommRingCat.ofHom (π : A →ₐ[R] H).toRingHom)).asOver
        (Spec (.of R))) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [tildeEnd_eq_pullbackTildeMap, tildeEnd_eq_pullbackTildeMap,
    schemePointsSectionsMulEquiv_mapDomain, BialgHom.mapDomain_apply, ofConv_toConv]
  exact congrArg T.hom.pullbackTildeMap (endOfPoint_corestrict π _)

variable {V} in
/-- The action of points is functorial in the comodule. -/
@[reassoc]
theorem tildeEnd_naturality {W : Type u} [AddCommGroup W] [Module R W] [Comodule R H W]
    (φ : Comodule.Hom R H V W) (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    tildeEnd V g ≫
        (Scheme.Modules.pullback T.hom).map (tilde.map (ModuleCat.ofHom φ.toLinearMap)) =
      (Scheme.Modules.pullback T.hom).map (tilde.map (ModuleCat.ofHom φ.toLinearMap)) ≫
        tildeEnd W g := by
  let := T.hom.sectionsAlgebra ⊤
  rw [← pullbackTildeMap_baseChange, tildeEnd_eq_pullbackTildeMap, tildeEnd_eq_pullbackTildeMap,
    ← pullbackTildeMap_comp, ← pullbackTildeMap_comp, ModuleCat.hom_ofHom,
    baseChange_comp_endOfPoint]

end Bialgebra

variable (H) [HopfAlgebra R H] (V : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]

/-- The group of points of `Spec H` with values in a scheme `h : T ⟶ Spec R` acts on `h^* V~` by
automorphisms of quasi-coherent modules. -/
private def tildeAut (T : Over (Spec (.of R))) :
    (T ⟶ (Spec (.of H)).asOver (Spec (.of R))) →*
      Aut ((qcohPseudofunctor.map T.hom.op.toLoc).toFunctor.obj
        ((tildeEquiv (R := .of R)).functor.obj (.of R V))) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun g := .of (ObjectProperty.homMk (tildeEnd V g))
      -- In the endomorphism monoid of a quasi-coherent module, `1` is the identity and `a * b` is
      -- `b ≫ a`, with the composition of modules, by definition.
      map_one' := congrArg End.of (ObjectProperty.hom_ext _ (tildeEnd_one V))
      map_mul' g h := congrArg End.of (ObjectProperty.hom_ext _ (tildeEnd_mul V g h)) }

/-- The underlying morphism of the automorphism `tildeAut H V T g` is `tildeEnd V g`. -/
private theorem tildeAut_hom_hom {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (tildeAut H V T g).asIso.hom.hom = tildeEnd V g :=
  -- `tildeAut` is the automorphism of a unit of the endomorphism monoid with value `tildeEnd V g`.
  rfl

/-- The inverse of the automorphism `tildeAut H V T g` is `tildeEnd V g⁻¹`. -/
private theorem tildeAut_inv_hom {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (tildeAut H V T g).asIso.inv.hom = tildeEnd V g⁻¹ := by
  rw [← tildeAut_hom_hom, map_inv, Aut.inv_asIso, Iso.symm_hom]

/-- The automorphism of `f ≫ g` is the restriction along `f` of the automorphism of `g`. -/
private theorem tildeAut_comp {T T' : Over (Spec (.of R))} (f : T' ⟶ T)
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    tildeAut H V T' (f ≫ g) = (qcohPseudofunctor.automorphismPresheaf
      ((tildeEquiv (R := .of R)).functor.obj (.of R V))).map f.op (tildeAut H V T g) := by
  have h := qcohPseudofunctor.automorphismPresheaf_map_hom
    ((tildeEquiv (R := .of R)).functor.obj (.of R V)) f.op (tildeAut H V T g)
  refine Aut.ext_asIso_hom (ObjectProperty.hom_ext _ (.trans ?_ congr(($h).hom).symm))
  -- Restriction in `presheafHom` is `pullHom` by definition (`Pseudofunctor.presheafHom_map`). `rw`
  -- can't use that lemma here, because the values of `qcohPseudofunctor` are categories of
  -- quasi-coherent sheaves only by definition.
  refine .trans ?_ (qcohPseudofunctor_pullHom_hom (tildeAut H V T g).asIso.hom f.left T'.hom T'.hom
    (Over.w f) (Over.w f)).symm
  rw [tildeAut_hom_hom, tildeAut_hom_hom, ← modulesPullHom_tildeEnd]
  -- The module underlying `tildeEquiv.functor.obj V` is `V~` by definition.
  exact modulesPullHom_eq_pullHom _ _ _ _ _ _

/-- **The action of `Spec H` on the quasi-coherent module of a comodule.** For a comodule `V` over a
commutative Hopf algebra `H` over `R`, the homomorphism from the presheaf of points of the group
scheme `Spec H` to the automorphisms of the pullbacks of `V~` to schemes over `Spec R`. -/
def tildeAction : yonedaGrp.obj ((hopfSpec (.of R)).obj (op (.of R H))) ⟶
    qcohPseudofunctor.automorphismPresheaf
      ((tildeEquiv (R := .of R)).functor.obj (.of R V)) where
  -- The sections over `T` of the presheaf represented by `Spec H` are the morphisms `T ⟶ Spec H`,
  -- and those of `automorphismPresheaf` are automorphisms of the pullback to `T`, by definition.
  app T := GrpCat.ofHom (tildeAut H V T.unop)
  naturality _ _ f := GrpCat.hom_ext <| MonoidHom.ext fun g ↦
    -- The restriction of a point `g` along `f` is `f.unop ≫ g` by definition.
    (ConcreteCategory.comp_apply _ _ _).trans <|
      (tildeAut_comp H V f.unop g).trans (ConcreteCategory.comp_apply _ _ _).symm

/-- The automorphism of `h^* V~` by which a point `g` acts has underlying morphism
`TauCeti.Comodule.tildeEnd V g`. -/
@[simp↓]
theorem tildeAction_app_hom_hom {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (Aut.asIso ((tildeAction H V).app (op T) g)).hom.hom = tildeEnd V g :=
  -- The component of `tildeAction H V` at `T` is `tildeAut H V T` by definition.
  tildeAut_hom_hom H V g

/-- The inverse of the automorphism of `h^* V~` by which a point `g` acts is the action of `g⁻¹`. -/
@[simp↓]
theorem tildeAction_app_inv_hom {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    (Aut.asIso ((tildeAction H V).app (op T) g)).inv.hom = tildeEnd V g⁻¹ :=
  -- The component of `tildeAction H V` at `T` is `tildeAut H V T` by definition.
  tildeAut_inv_hom H V g

end Comodule

end TauCeti
