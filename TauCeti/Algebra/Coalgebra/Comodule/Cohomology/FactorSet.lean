/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Points
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
public import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# The twisted products of points of a regular two-cocycle

Let `H` be a commutative Hopf algebra over a commutative ring `R`, the coordinate algebra of an
affine group `G`, and let `V` be an `H`-comodule, a representation of `G`. A regular two-cochain
`c` in `(V ⊗[R] H) ⊗[R] H` is a regular function `G × G → V`: for every commutative `R`-algebra
`A` it evaluates to a function `G(A) × G(A) → A ⊗[R] V` (`TauCeti.Comodule.pointTwoCochain`).

Suppose that `c` is closed for the Hochschild differential and normalized, `c(1, 1) = 0`. Then
its values on `A`-points form a factor set, in the sense of `TauCeti.FactorSet`, of the group
`G(A)` acting on `A ⊗[R] V` (`TauCeti.Comodule.pointFactorSet`). The associated twisted product
is the set `(A ⊗[R] V) × G(A)` with the multiplication
`(v, g) (w, h) = (v + g • w + c(g, h), g h)`
(`TauCeti.Comodule.toAdd_pointFactorSet_mul_left`). These groups are functorial in `A`
(`TauCeti.Comodule.pointExtensionFunctor`): they are the points of the extension of `G` by the
vector group of `V` with factor set `c`, before any representability question is asked.

The vector group is written multiplicatively, as `Multiplicative (A ⊗[R] V)`, because
`TauCeti.FactorSet` is multiplicative. The action of `G(A)` on it is the scoped instance
`TauCeti.Comodule.pointsMulDistribMulAction`.

## Main declarations

* `TauCeti.Comodule.pointsMulDistribMulAction`: the action of `G(A)` on `A ⊗[R] V`, written
  multiplicatively.
* `TauCeti.Comodule.pointFactorSet`: the factor set of `A`-points of a normalized regular
  two-cocycle.
* `TauCeti.Comodule.toAdd_pointFactorSet_mul_left`: the multiplication of the twisted product,
  in additive notation.
* `TauCeti.Comodule.pointExtensionMap`: the homomorphism of twisted products induced by a
  homomorphism of value algebras.
* `TauCeti.Comodule.pointExtensionFunctor`: the twisted products as a functor from commutative
  `R`-algebras to groups.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
-/

public section

open scoped TensorProduct
open WithConv CategoryTheory

namespace TauCeti.Comodule

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  (V : Type v) [AddCommGroup V] [Module R V] [Comodule R H V]

section Action

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The points of an affine group act on the points of the vector group of a comodule `V`,
written multiplicatively: a point `g` sends `x` in `A ⊗[R] V` to `g • x`
(`TauCeti.Comodule.endOfPoint`). -/
noncomputable scoped instance pointsMulDistribMulAction :
    MulDistribMulAction (WithConv (H →ₐ[R] A)) (Multiplicative (A ⊗[R] V)) :=
  MulDistribMulAction.compHom _ (pointsRepresentation (R := R) (H := H) (A := A) V).toMulAut

variable {V} in
/-- The action of a point on the vector group is the points action of the comodule. -/
theorem points_smul_def (g : WithConv (H →ₐ[R] A)) (x : Multiplicative (A ⊗[R] V)) :
    g • x = Multiplicative.ofAdd (endOfPoint V g.ofConv x.toAdd) :=
  (Representation.toMulAut_apply _ g x).trans
    (congrArg (fun f ↦ Multiplicative.ofAdd (f x.toAdd)) (pointsRepresentation_apply V g))

end Action

variable (c : (V ⊗[R] H) ⊗[R] H) (hc : hochschildDifferential R H V 2 c = 0)
  (hc₁ : pointTwoCochain V (1 : WithConv (H →ₐ[R] R)).ofConv
    (1 : WithConv (H →ₐ[R] R)).ofConv c = 0)

omit [Comodule R H V] in
include hc₁ in
variable {V c} in
/-- A two-cochain vanishing at the identity point of the base ring vanishes at the identity
point of every algebra. -/
theorem pointTwoCochain_one_one_eq_zero (A : Type*) [CommRing A] [Algebra R A] :
    pointTwoCochain V (1 : WithConv (H →ₐ[R] A)).ofConv
      (1 : WithConv (H →ₐ[R] A)).ofConv c = 0 := by
  have h := rTensor_pointTwoCochain V (Algebra.ofId R A) (1 : WithConv (H →ₐ[R] R)).ofConv
    (1 : WithConv (H →ₐ[R] R)).ofConv c
  rw [hc₁, map_zero] at h
  rw [h, ← map_one (AlgHom.mapValue (H := H) (Algebra.ofId R A)), AlgHom.mapValue_apply,
    ofConv_toConv]

/-- The values on `A`-points of a normalized regular two-cocycle `c`, as a factor set of the
group of `A`-points acting on the vector group `A ⊗[R] V`: the pair `(g, h)` goes to `c(g, h)`,
written multiplicatively. The hypothesis `hc` says that `c` is closed, and `hc₁` that
`c(1, 1) = 0`. -/
noncomputable def pointFactorSet (A : Type v) [CommRing A] [Algebra R A] :
    FactorSet (WithConv (H →ₐ[R] A)) (Multiplicative (A ⊗[R] V)) where
  toFun p := Multiplicative.ofAdd (pointTwoCochain V p.1.ofConv p.2.ofConv c)
  isMulCocycle₂' g h j := by
    apply Multiplicative.toAdd.injective
    have hz := (hochschildDifferential_two_eq_zero_iff V c).mp hc A g h j
    simp only [toAdd_mul, toAdd_ofAdd, points_smul_def]
    linear_combination (norm := module) -hz
  map_one_one' := congrArg Multiplicative.ofAdd (pointTwoCochain_one_one_eq_zero hc₁ A)

/-- The factor set of `A`-points takes the value `c(g, h)` on `(g, h)`. -/
@[simp]
theorem toAdd_pointFactorSet_apply (A : Type v) [CommRing A] [Algebra R A]
    (p : WithConv (H →ₐ[R] A) × WithConv (H →ₐ[R] A)) :
    (pointFactorSet V c hc hc₁ A p).toAdd = pointTwoCochain V p.1.ofConv p.2.ofConv c :=
  (rfl)

/-- **The multiplication of the twisted product of points**, in additive notation on the vector
group: `(v, g) (w, h) = (v + g • w + c(g, h), g h)`. The second component is
`TauCeti.FactorSet.Extension.mul_right`. -/
theorem toAdd_pointFactorSet_mul_left (A : Type v) [CommRing A] [Algebra R A]
    (x y : (pointFactorSet V c hc hc₁ A).Extension) :
    (x * y).left.toAdd = x.left.toAdd + endOfPoint V x.right.ofConv y.left.toAdd +
      pointTwoCochain V x.right.ofConv y.right.ofConv c := by
  rw [FactorSet.Extension.mul_left, toAdd_mul, toAdd_mul, points_smul_def, toAdd_ofAdd,
    toAdd_pointFactorSet_apply]

section Functoriality

variable {A B C : Type v} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C]

/-- A homomorphism `φ : A →ₐ[R] B` of value algebras induces a homomorphism of the twisted
products of points: it sends `(v, g)` to `(φ ⊗ V) v` and the image of the point `g` under `φ`. -/
noncomputable def pointExtensionMap (φ : A →ₐ[R] B) :
    (pointFactorSet V c hc hc₁ A).Extension →* (pointFactorSet V c hc hc₁ B).Extension where
  toFun x := ⟨Multiplicative.ofAdd (LinearMap.rTensor V φ.toLinearMap x.left.toAdd),
    AlgHom.mapValue φ x.right⟩
  map_one' := by
    ext
    · simp
    · simp
  map_mul' x y := by
    ext
    · apply Multiplicative.toAdd.injective
      have hact := LinearMap.congr_fun (rTensor_comp_endOfPoint V φ x.right.ofConv) y.left.toAdd
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hact
      simp only [FactorSet.Extension.mul_left, toAdd_mul, toAdd_ofAdd, points_smul_def,
        toAdd_pointFactorSet_apply, map_add, hact, rTensor_pointTwoCochain,
        AlgHom.mapValue_apply]
    · simp only [FactorSet.Extension.mul_right, map_mul]

/-- The induced map of twisted products applies `φ ⊗ V` to the vector component. -/
@[simp]
theorem toAdd_pointExtensionMap_left (φ : A →ₐ[R] B)
    (x : (pointFactorSet V c hc hc₁ A).Extension) :
    (pointExtensionMap V c hc hc₁ φ x).left.toAdd =
      LinearMap.rTensor V φ.toLinearMap x.left.toAdd :=
  (rfl)

/-- The induced map of twisted products applies `φ` to the point of the affine group. -/
@[simp]
theorem pointExtensionMap_right (φ : A →ₐ[R] B) (x : (pointFactorSet V c hc hc₁ A).Extension) :
    (pointExtensionMap V c hc hc₁ φ x).right = AlgHom.mapValue φ x.right :=
  (rfl)

/-- The maps of twisted products commute with the inclusions of the vector groups. -/
@[simp]
theorem pointExtensionMap_inl (φ : A →ₐ[R] B) (x : Multiplicative (A ⊗[R] V)) :
    pointExtensionMap V c hc hc₁ φ (FactorSet.inl _ x) =
      FactorSet.inl _ (Multiplicative.ofAdd (LinearMap.rTensor V φ.toLinearMap x.toAdd)) := by
  ext
  · rw [toAdd_pointExtensionMap_left, FactorSet.inl_left, FactorSet.inl_left, toAdd_ofAdd]
  · rw [pointExtensionMap_right, FactorSet.inl_right, FactorSet.inl_right, map_one]

/-- The identity of the value algebra induces the identity of the twisted product. -/
@[simp]
theorem pointExtensionMap_id :
    pointExtensionMap V c hc hc₁ (AlgHom.id R A) = MonoidHom.id _ := by
  ext x
  · apply Multiplicative.toAdd.injective
    simp
  · simp

/-- The induced maps of twisted products are compatible with composition. -/
theorem pointExtensionMap_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) :
    pointExtensionMap V c hc hc₁ (ψ.comp φ) =
      (pointExtensionMap V c hc hc₁ ψ).comp (pointExtensionMap V c hc hc₁ φ) := by
  ext x
  · apply Multiplicative.toAdd.injective
    simp [← LinearMap.rTensor_comp_apply]
  · simp [AlgHom.mapValue_comp]

end Functoriality

/-- The twisted products of points of a normalized regular two-cocycle `c`, as a functor from
commutative `R`-algebras to groups: the functor of points of the extension of the affine group of
`H` by the vector group of `V` with factor set `c`. -/
-- Exposed so that the value at `A` reduces to the twisted product group of `A`-points.
@[expose] noncomputable def pointExtensionFunctor : CommAlgCat.{v} R ⥤ GrpCat.{v} where
  obj A := GrpCat.of (pointFactorSet V c hc hc₁ A).Extension
  map φ := GrpCat.ofHom (pointExtensionMap V c hc hc₁ φ.hom)
  map_id A := by
    rw [CommAlgCat.hom_id, pointExtensionMap_id, GrpCat.ofHom_id]
  map_comp φ ψ := by
    rw [CommAlgCat.hom_comp, pointExtensionMap_comp, GrpCat.ofHom_comp]

/-- The functor of twisted products acts on a homomorphism of value algebras by
`TauCeti.Comodule.pointExtensionMap`. -/
@[simp]
theorem pointExtensionFunctor_map_apply {A B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (x : (pointFactorSet V c hc hc₁ A).Extension) :
    (pointExtensionFunctor V c hc hc₁).map φ x = pointExtensionMap V c hc hc₁ φ.hom x :=
  (rfl)

end TauCeti.Comodule
