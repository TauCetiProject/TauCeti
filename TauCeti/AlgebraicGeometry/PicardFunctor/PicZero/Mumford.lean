/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme

/-!
# The Mumford map into `Pic⁰`

Let `G` be a monoid scheme over `S` and `L` a line bundle on `G`. The Mumford family
`TauCeti.GroupScheme.mumfordPicardMap L` sends a point `a : T ⟶ G` to the rigidified class
`φ_L(a)` of `t_a^*L_T ⊗ L_T⁻¹`, corrected by classes from `T`, on `G_T = T ×_S G`. This file shows
that when the cube class of `L` is trivial, every `φ_L(a)` lies in the translation-invariant
subfunctor `Pic⁰` of the rigidified Picard functor
(`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`). So `φ_L` is a homomorphism from the points
of `G` to `Pic⁰`, natural in the test scheme, with kernel `K(L)`. For an abelian scheme `A`, the
dual abelian scheme `A^∨` (not constructed here) represents `Pic⁰`, and through it this is the
Mumford homomorphism `φ_L : A ⟶ A^∨` on points.

Membership in `Pic⁰` only asks for conditions on the geometric fibres of `T`. The class `φ_L(a)`
satisfies the stronger condition over the whole of `T`: its Mumford class on `G_T ×_T G_T` is
trivial
(`TauCeti.GroupScheme.mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one`).
Restricted to a point `x` of `G_T`, `φ_L(a)` is the pairing `⟨a, x⟩` of `L`, so its Mumford class
at two points `x`, `y` is `⟨a, x y⟩ ⟨a, x⟩⁻¹ ⟨a, y⟩⁻¹`. A trivial cube class makes the pairing
multiplicative in its second argument (`LineBundleClass.pairing_mul_right_of_cubeClass_eq_one`).

On an abelian scheme the cube class of every line bundle is trivial by the theorem of the cube,
which is not proved here; the results below are stated for an arbitrary monoid scheme under this
hypothesis, as for `TauCeti.GroupScheme.mumfordPicardHom`.

## Main results

* `TauCeti.GroupScheme.mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup`: `φ_L(a)` lies in
  `Pic⁰(T)`.
* `TauCeti.GroupScheme.mumfordPicardZeroMap`: the Mumford family as a natural transformation from
  the points of `G` to `Pic⁰`, lifting `mumfordPicardMap L` through the inclusion of `Pic⁰`.
* `TauCeti.GroupScheme.mumfordPicardZeroHom`: on `T`-points, the homomorphism `φ_L` to `Pic⁰(T)`,
  natural in `T` (`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom`).
* `TauCeti.GroupScheme.ker_mumfordPicardZeroHom`: on a group scheme its kernel is the kernel
  `K(L)` of the pairing of `L`.

## References

* D. Mumford, *Abelian Varieties*, §8: by the theorem of the square, `t_x^*L ⊗ L⁻¹` lies in
  `Pic⁰`, so `φ_L` maps `A` to `A^∨`.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* B. Conrad, *Polarizations*, Example 2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- The point `TauCeti.AlgebraicGeometry.baseChangePointToBase` of `G` underlying a point `x` of
the base change `G_T`, with codomain `G` rather than `Over.mk G.hom` so that the monoid structure
of `G` applies. -/
private abbrev basePoint {T : Over S} {U : Over T.left}
    (x : U ⟶ Over.mk (pullback.fst T.hom G.hom)) : (Over.map T.hom).obj U ⟶ G :=
  baseChangePointToBase G.hom T.hom x

/-- Restricting `φ_L(a)` along a point `x` of `G_T` gives the pairing of `L` at `a` and the
point of `G` underlying `x`. -/
private theorem pullback_left_toLineBundleClass_mumfordPicardMap_app (L : InvertibleSheaf G.left)
    {T : Over S} (a : T ⟶ G) {U : Over T.left} (x : U ⟶ Over.mk (pullback.fst T.hom G.hom)) :
    LineBundleClass.pullback x.left (RigidifiedLineBundleClass.toLineBundleClass
      ((mumfordPicardMap L).app (op T) ⟨a⟩)) =
      LineBundleClass.pairing (LineBundleClass.mk L)
        ((Over.homMk U.hom : (Over.map T.hom).obj U ⟶ T) ≫ a) (basePoint x) := by
  let X : (Over.map T.hom).obj U ⟶ T ⊗ G := Over.homMk x.left (by
    rw [Over.tensorObj_hom, Over.map_obj_hom, ← Category.assoc]
    exact congrArg (· ≫ T.hom) x.w)
  have hX : X ≫ fst T G = Over.homMk U.hom := by
    ext
    exact x.w
  have hX' : X ≫ snd T G = basePoint x := by
    ext
    simp only [Over.comp_left, Over.homMk_left, Over.snd_left, baseChangePointToBase_left, X]
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing]
  refine (LineBundleClass.pullback_pairing _ X _ _).trans ?_
  rw [← Category.assoc, hX, hX']

/-- The point of `G` underlying a product of points of `G_T` is the product of the underlying
points. -/
private theorem basePoint_mul {T : Over S} {U : Over T.left}
    (x y : U ⟶ Over.mk (pullback.fst T.hom G.hom)) :
    basePoint (x * y) = basePoint x * basePoint y := by
  ext
  simp only [basePoint, baseChangePointToBase_left, Hom.mul_def, Over.comp_left, Category.assoc,
    baseChangeMonObj_mul_left_snd, Over.lift_left]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- The point of `G` underlying the unit point of `G_T` is the unit point. -/
private theorem basePoint_one {T : Over S} {U : Over T.left} :
    basePoint (1 : U ⟶ Over.mk (pullback.fst T.hom G.hom)) = 1 := by
  ext
  simp only [basePoint, baseChangePointToBase_left, Hom.one_def, Over.comp_left, Category.assoc,
    baseChangeMonObj_one_left_snd, Over.toUnit_left, Over.map_obj_hom]

/-- **`φ_L(a)` is translation invariant over `T`.** If the cube class of `L` is trivial, then for
every point `a : T ⟶ G` the underlying class of `φ_L(a)` on `G_T` has trivial Mumford class on
`G_T ×_T G_T`. -/
theorem mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one
    {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordClass (Over.mk (pullback.fst T.hom G.hom))
      (RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩)) = 1 := by
  refine mem_ker_mumfordClass_iff_forall_pairing_eq_one.mpr fun U x y ↦ ?_
  rw [LineBundleClass.pairing_def]
  simp only [pullback_left_toLineBundleClass_mumfordPicardMap_app, basePoint_mul, basePoint_one,
    LineBundleClass.pairing_mul_right_of_cubeClass_eq_one hc, LineBundleClass.pairing_one_right,
    mul_inv_cancel_comm, mul_inv_cancel]
  exact mul_one _

/-- **The Mumford family lands in `Pic⁰`.** If the cube class of `L` is trivial, then `φ_L(a)` is
a section of `Pic⁰` for every point `a : T ⟶ G`. -/
theorem mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) ∈
      rigidifiedPicardZeroSubgroup G T :=
  mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G
    (mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc a)

/-- **The Mumford map to `Pic⁰`.** For a line bundle `L` with trivial cube class, the Mumford
family as a natural transformation from the points of `G` to the translation-invariant rigidified
Picard functor. For an abelian scheme this is `φ_L : A ⟶ A^∨` on points. -/
def mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat :=
  uliftYonedaEquiv.symm <| rigidifiedPicardZeroFunctor.mk G
    (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L)) <|
      mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G <| by
        have h := mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc (𝟙 G)
        rwa [← uliftYonedaEquiv_apply, uliftYonedaEquiv_mumfordPicardMap] at h

/-- The Mumford map to `Pic⁰` followed by the inclusion of `Pic⁰` is the Mumford family. -/
@[reassoc (attr := simp)]
theorem mumfordPicardZeroMap_comp_ι {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    mumfordPicardZeroMap hc ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G)
      (forget CommGrpCat) = mumfordPicardMap L := by
  apply uliftYonedaEquiv.injective
  rw [uliftYonedaEquiv_comp, mumfordPicardZeroMap, Equiv.apply_symm_apply,
    uliftYonedaEquiv_mumfordPicardMap]
  exact rigidifiedPicardZeroFunctorι_app_mk G _ _

/-- The Mumford map to `Pic⁰` at a point `a`, included into the rigidified Picard functor, is
`φ_L(a)`. -/
theorem rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctorι G).app (op T) ((mumfordPicardZeroMap hc).app (op T) ⟨a⟩) =
      (mumfordPicardMap L).app (op T) ⟨a⟩ :=
  types_congr_hom (NatTrans.congr_app (mumfordPicardZeroMap_comp_ι hc) (op T)) ⟨a⟩

/-- **The Mumford homomorphism to `Pic⁰`.** For a line bundle `L` with trivial cube class, the
Mumford map to `Pic⁰` on `T`-points as a monoid homomorphism. -/
def mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (T ⟶ G) →* (rigidifiedPicardZeroFunctor G).obj (op T) where
  toFun a := (mumfordPicardZeroMap hc).app (op T) ⟨a⟩
  map_one' := rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_one]
    exact mumfordPicardMap_app_one L T
  map_mul' a b := rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_mul,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
    exact mumfordPicardMap_app_mul_of_cubeClass_eq_one hc a b

/-- The Mumford homomorphism to `Pic⁰` evaluates the Mumford map to `Pic⁰`. -/
@[simp]
theorem mumfordPicardZeroHom_apply {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroHom hc T a = (mumfordPicardZeroMap hc).app (op T) ⟨a⟩ :=
  (rfl)

/-- The Mumford homomorphism to `Pic⁰` is natural in the test scheme: pulling `φ_L(a)` back
along `g : T' ⟶ T` gives `φ_L(g ≫ a)`. -/
theorem rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T T' : Over S} (g : T' ⟶ T)
    (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctor G).map g.op (mumfordPicardZeroHom hc T a) =
      mumfordPicardZeroHom hc T' (g ≫ a) :=
  (types_congr_hom ((mumfordPicardZeroMap hc).naturality g.op) ⟨a⟩).symm

/-- **The kernel of `φ_L : G ⟶ Pic⁰` is `K(L)`.** On a group scheme, for a line bundle `L` with
trivial cube class, the kernel of the Mumford homomorphism to `Pic⁰(T)` is the kernel of the
pairing of `L` on `T`-points. -/
theorem ker_mumfordPicardZeroHom {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (mumfordPicardZeroHom hc T).ker = LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  ext a
  rw [MonoidHom.mem_ker, ← mumfordPicardMap_app_eq_one_iff L a,
    ← (rigidifiedPicardZeroFunctorι_app_injective G (op T)).eq_iff, map_one,
    mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]

end

end TauCeti.GroupScheme
