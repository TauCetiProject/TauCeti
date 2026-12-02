/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Stalk

/-!
# The Galois action on stalks at a field-valued point, and the stalk Frobenius

Let `X` be a scheme, `K` a field, `a : Spec K ⟶ X` a `K`-valued point and `Ω` a separably closed
field with an algebra map `K → Ω`. Then `Spec Ω ⟶ Spec K ⟶ X` is a geometric point of `X`, and
every `σ ∈ Gal(Ω/K)` gives an automorphism `Spec σ` of it, since `Spec σ ≫ Spec(K → Ω) =
Spec(K → Ω)`. Automorphisms of a geometric point act on its stalks
(`TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.stalkAction`), and since `Spec` reverses
composition this is a left action of `Gal(Ω/K)` on the stalk at `Spec Ω ⟶ X` of every étale sheaf
on `X`, natural in the sheaf (`TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt`). On germs,
`σ` sends the germ at a lift `t` of the geometric point to the germ at the lift `Spec σ ≫ t`.
For the point `X.fromSpecResidueField x` and the separable closure of `κ(x)` this is the Galois
action on the stalks at `ofPoint x`
(`TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_fromSpecResidueField`).

When `k` is a finite field with `q` elements and `Ω` is algebraic over `k`, the arithmetic
Frobenius is the automorphism `FiniteField.frobeniusAlgEquivOfAlgebraic k Ω`, `x ↦ x ^ q`, of `Ω`
over `k`, and the geometric Frobenius is its inverse. The **stalk Frobenius** at a `k`-rational
point `a` is the action of the geometric Frobenius on the stalks at `Spec Ω ⟶ Spec k ⟶ X`
(`TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius`), following Stacks, Definition 64.3.10: the
Frobenius at a rational point acts on stalks through the inverse of the arithmetic Frobenius. The
arithmetic Frobenius therefore acts by the inverse of the stalk Frobenius
(`TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_frobeniusAlgEquivOfAlgebraic`), and the
action of `Spec Φ` on germs, for `Φ` the geometric Frobenius, is
`TauCeti.AlgebraicGeometry.Scheme.toPresheafFiber_stalkFrobenius`.

The rational point `a` is any morphism `Spec k ⟶ X`; no structure morphism `X ⟶ Spec k` is
needed to define the action, so a point with finite residue field also has a stalk Frobenius,
through `X.fromSpecResidueField x`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt Ω a A`: the action of `Gal(Ω/K)` on the
  stalks at the geometric point `Spec Ω ⟶ Spec K ⟶ X` over a `K`-valued point `a`.
* `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius Ω a A`: for `k` finite, the action of the
  geometric Frobenius on the stalks at `Spec Ω ⟶ Spec k ⟶ X`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.toPresheafFiber_galoisStalkActionAt`: `σ` sends the germ at a
  lift `t` to the germ at the lift `Spec σ ≫ t`.
* `TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_fromSpecResidueField`: at the point
  `X.fromSpecResidueField x` with the separable closure of `κ(x)`, the action is the Galois action
  `TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.galoisStalkAction` on stalks at `ofPoint x`.
* `TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_frobeniusAlgEquivOfAlgebraic`: the
  arithmetic Frobenius acts by the inverse of the stalk Frobenius.
* `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius_zpow`: the `n`-th power of the stalk Frobenius
  is the action of the `(-n)`-th power of the arithmetic Frobenius.

## References

* The Stacks Project, Definition 64.3.10, Tag 03SW (the Frobenius at a rational point acting on
  stalks).
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VIII, §2.
* P. Deligne, *Cohomologie étale (SGA 4½)*, Rapport, §1.
-/

public section

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (pointSmallEtale smallEtaleTopology)

namespace TauCeti.AlgebraicGeometry.Scheme

section FieldPoint

variable {K : Type u} [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  {X : Scheme.{u}} (a : Spec (.of K) ⟶ X)
  (A : Type v) [Category.{w} A] [HasColimitsOfSize.{u, u} A]

/-- **The Galois action on stalks at a field-valued point.** For a `K`-valued point
`a : Spec K ⟶ X` and a separably closed field `Ω` over `K`, an element `σ` of `Gal(Ω/K)` acts on
the stalks at the geometric point `Spec Ω ⟶ Spec K ⟶ X`, naturally in the sheaf, through the
automorphism `Spec σ` of this geometric point. Since `Spec` reverses composition this is a left
action. -/
noncomputable def galoisStalkActionAt :
    Gal(Ω/K) →*
      Aut ((pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ a)).sheafFiber
        (A := A)) :=
  (GeometricPoint.stalkAction A ((GeometricPoint.map a).obj (galoisGeometricPoint K Ω))).comp
    ((MonoidHom.op ((GeometricPoint.map a).mapAut _)).comp (galoisGeometricPointAut K Ω))

/-- `σ ∈ Gal(Ω/K)` acts on stalks through the isomorphism of points of the small étale site
induced by the automorphism `Spec σ` of the geometric point `Spec Ω ⟶ Spec K ⟶ X`. -/
theorem galoisStalkActionAt_apply (σ : Gal(Ω/K)) :
    (galoisStalkActionAt Ω a A σ).asIso.hom =
      ((GeometricPoint.toPointFunctor X).map
        ((GeometricPoint.map a).map (galoisGeometricPointIso K Ω σ).hom)).sheafFiber :=
  (GeometricPoint.stalkAction_apply A _ _).trans (by simp)

/-- `σ ∈ Gal(Ω/K)` sends the germ at a lift `t` of the geometric point `Spec Ω ⟶ Spec K ⟶ X` of a
section of an étale sheaf on `X` to its germ at the lift `Spec σ ≫ t`. -/
@[simp]
theorem toPresheafFiber_galoisStalkActionAt (σ : Gal(Ω/K)) (F : Sheaf (smallEtaleTopology X) A)
    (U : X.Etale)
    (t : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ a)).fiber.obj U) :
    (pointSmallEtale _).toPresheafFiber U t F.obj ≫ (galoisStalkActionAt Ω a A σ).asIso.hom.app F =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ a)).toPresheafFiber U
        (((GeometricPoint.toPointFunctor X).map
          ((GeometricPoint.map a).map (galoisGeometricPointIso K Ω σ).hom)).hom.app U t) F.obj := by
  simp only [galoisStalkActionAt_apply, Functor.whiskerLeft_app,
    GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- Elementwise version of `toPresheafFiber_galoisStalkActionAt`, on germs of sections, for
concrete coefficients. -/
@[simp]
theorem toPresheafFiber_galoisStalkActionAt_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] (σ : Gal(Ω/K))
    (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (t : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ a)).fiber.obj U)
    (z : ToType (F.obj.obj (op U))) :
    (galoisStalkActionAt Ω a A σ).asIso.hom.app F
        ((pointSmallEtale _).toPresheafFiber U t F.obj z) =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ a)).toPresheafFiber U
        (((GeometricPoint.toPointFunctor X).map
          ((GeometricPoint.map a).map (galoisGeometricPointIso K Ω σ).hom)).hom.app U t) F.obj z :=
  (ConcreteCategory.comp_apply _ _ z).symm.trans
    congr($(toPresheafFiber_galoisStalkActionAt Ω a A σ F U t) z)

/-- **The Galois action at the separable closure of a residue field.** For the point
`X.fromSpecResidueField x` and the separable closure of `κ(x)`, the geometric point
`Spec κ(x)ˢᵉᵖ ⟶ Spec κ(x) ⟶ X` is `GeometricPoint.ofPoint x`, and the Galois action on its stalks
is `GeometricPoint.galoisStalkAction`. -/
theorem galoisStalkActionAt_fromSpecResidueField (x : X) :
    galoisStalkActionAt (K := X.residueField x) (SeparableClosure (X.residueField x))
      (X.fromSpecResidueField x) A = GeometricPoint.galoisStalkAction A x := by
  -- The geometric point `(GeometricPoint.map (X.fromSpecResidueField x)).obj` of
  -- `galoisGeometricPoint` is `GeometricPoint.ofPoint x` by definition, and on both sides `σ` acts
  -- through the automorphism `Spec σ` of this geometric point.
  refine MonoidHom.ext fun σ ↦ Aut.ext (Iso.ext ((galoisStalkActionAt_apply _ _ A σ).trans
    (Eq.trans ?_ (GeometricPoint.galoisStalkAction_apply A x σ).symm)))
  exact congrArg (fun φ ↦ ((GeometricPoint.toPointFunctor X).map φ).sheafFiber)
    (GeometricPoint.hom_ext ((galoisGeometricPointIso_hom_hom _ _ σ).trans
      (GeometricPoint.ofPointIsoOfAlgEquiv_hom_hom x σ).symm))

end FieldPoint

section Frobenius

variable {k : Type u} [Field k] [Fintype k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsSepClosed Ω] {X : Scheme.{u}} (a : Spec (.of k) ⟶ X)
  (A : Type v) [Category.{w} A] [HasColimitsOfSize.{u, u} A]

/-- **The stalk Frobenius at a rational point.** For a finite field `k`, a `k`-rational point
`a : Spec k ⟶ X` and a separably closed algebraic extension `Ω` of `k`, the automorphism of the
stalks at the geometric point `Spec Ω ⟶ Spec k ⟶ X`, natural in the sheaf, given by the geometric
Frobenius: the inverse of the arithmetic Frobenius `x ↦ x ^ q` of `Ω` over `k` (Stacks,
Definition 64.3.10). -/
noncomputable def stalkFrobenius :
    Aut ((pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).sheafFiber
      (A := A)) :=
  galoisStalkActionAt Ω a A (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹

/-- The stalk Frobenius is the Galois action of the geometric Frobenius, the inverse of the
arithmetic Frobenius. -/
theorem stalkFrobenius_def :
    stalkFrobenius Ω a A =
      galoisStalkActionAt Ω a A (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹ :=
  (rfl)

/-- **The arithmetic Frobenius acts by the inverse of the stalk Frobenius.** -/
theorem galoisStalkActionAt_frobeniusAlgEquivOfAlgebraic :
    galoisStalkActionAt Ω a A (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) =
      (stalkFrobenius Ω a A)⁻¹ := by
  rw [stalkFrobenius_def, map_inv, inv_inv]

/-- The `n`-th power of the stalk Frobenius is the Galois action of the `(-n)`-th power of the
arithmetic Frobenius, that is of the `n`-th power of the geometric Frobenius. -/
theorem stalkFrobenius_zpow (n : ℤ) :
    stalkFrobenius Ω a A ^ n =
      galoisStalkActionAt Ω a A (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ (-n)) := by
  rw [stalkFrobenius_def, ← map_zpow, ← zpow_neg_one, ← zpow_mul, neg_one_mul]

/-- The stalk Frobenius sends the germ at a lift `t` of the geometric point
`Spec Ω ⟶ Spec k ⟶ X` of a section of an étale sheaf on `X` to its germ at the lift `Spec Φ ≫ t`,
where `Φ` is the geometric Frobenius. -/
@[simp]
theorem toPresheafFiber_stalkFrobenius (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (t : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).fiber.obj U) :
    (pointSmallEtale _).toPresheafFiber U t F.obj ≫ (stalkFrobenius Ω a A).asIso.hom.app F =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).toPresheafFiber U
        (((GeometricPoint.toPointFunctor X).map ((GeometricPoint.map a).map
          (galoisGeometricPointIso k Ω
            (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹).hom)).hom.app U t) F.obj :=
  toPresheafFiber_galoisStalkActionAt Ω a A _ F U t

/-- Elementwise version of `toPresheafFiber_stalkFrobenius`, on germs of sections, for concrete
coefficients. -/
@[simp]
theorem toPresheafFiber_stalkFrobenius_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (t : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).fiber.obj U)
    (z : ToType (F.obj.obj (op U))) :
    (stalkFrobenius Ω a A).asIso.hom.app F ((pointSmallEtale _).toPresheafFiber U t F.obj z) =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).toPresheafFiber U
        (((GeometricPoint.toPointFunctor X).map ((GeometricPoint.map a).map
          (galoisGeometricPointIso k Ω
            (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹).hom)).hom.app U t) F.obj z :=
  toPresheafFiber_galoisStalkActionAt_apply Ω a A _ F U t z

end Frobenius

end TauCeti.AlgebraicGeometry.Scheme
