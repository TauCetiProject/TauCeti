/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Stalk

/-!
# The stalk Frobenius

Let `X` be a scheme, `k` a finite field with `q` elements, `a : Spec k ⟶ X` a `k`-valued point and
`Ω` a separably closed field algebraic over `k`. The arithmetic Frobenius is the automorphism
`FiniteField.frobeniusAlgEquivOfAlgebraic k Ω`, `x ↦ x ^ q`, of `Ω` over `k`, and the geometric
Frobenius is its inverse. The **stalk Frobenius** at `a` is the action of the geometric Frobenius
on the stalks at the geometric point `Spec Ω ⟶ Spec k ⟶ X`
(`TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius`), through the Galois action on stalks at a
field-valued point (`TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt`). The arithmetic
Frobenius therefore acts by the inverse of the stalk Frobenius
(`TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_frobeniusAlgEquivOfAlgebraic`), and the
stalk Frobenius sends the germ at a lift `t` of the geometric point to the germ at `Spec Φ ≫ t`,
for `Φ` the geometric Frobenius
(`TauCeti.AlgebraicGeometry.Scheme.toSheafFiber_stalkFrobenius_hom_app`).

The point `a` is any finite-field-valued point `Spec k ⟶ X`: no structure morphism `X ⟶ Spec k`
is needed to define the action, so a point with finite residue field also has a stalk Frobenius,
through `X.fromSpecResidueField x`. When `X` is a `k`-scheme and `a` is a `k`-rational point, that
is a section of the structure morphism `X ⟶ Spec k`, this is the Frobenius at a rational point of
Stacks, Definition 64.3.10, which acts on stalks through the inverse of the arithmetic Frobenius.

## Main definitions

* `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius Ω a A`: for `k` finite, the action of the
  geometric Frobenius on the stalks at `Spec Ω ⟶ Spec k ⟶ X`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.galoisStalkActionAt_frobeniusAlgEquivOfAlgebraic`: the
  arithmetic Frobenius acts by the inverse of the stalk Frobenius.
* `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius_zpow`: the `n`-th power of the stalk Frobenius
  is the action of the `(-n)`-th power of the arithmetic Frobenius.
* `TauCeti.AlgebraicGeometry.Scheme.toSheafFiber_stalkFrobenius_hom_app`: the stalk Frobenius
  sends the germ at a lift `t` to the germ at `Spec Φ ≫ t`.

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

variable {k : Type u} [Field k] [Fintype k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsSepClosed Ω] {X : Scheme.{u}} (a : Spec (.of k) ⟶ X)
  (A : Type v) [Category.{w} A] [HasColimitsOfSize.{u, u} A]

/-- **The stalk Frobenius at a finite-field-valued point.** For a finite field `k`, a `k`-valued
point `a : Spec k ⟶ X` and a separably closed algebraic extension `Ω` of `k`, the automorphism of
the stalks at the geometric point `Spec Ω ⟶ Spec k ⟶ X`, natural in the sheaf, given by the
geometric Frobenius: the inverse of the arithmetic Frobenius `x ↦ x ^ q` of `Ω` over `k`. When `a`
is a `k`-rational point of a `k`-scheme, this is the Frobenius of Stacks, Definition 64.3.10. -/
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
  rw [stalkFrobenius_def, ← map_zpow, inv_zpow']

/-- The stalk Frobenius sends the germ at a lift `t` of the geometric point
`Spec Ω ⟶ Spec k ⟶ X` of a section of an étale sheaf on `X` to its germ at the lift `Spec Φ ≫ t`,
where `Φ` is the geometric Frobenius. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toSheafFiber_stalkFrobenius_hom_app (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (t : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).fiber.obj U) :
    (pointSmallEtale _).toSheafFiber U t F ≫ (stalkFrobenius Ω a A).asIso.hom.app F =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ a)).toSheafFiber U
        (((GeometricPoint.toPointFunctor X).map (a.mapGeometricPoints.map
          (galoisGeometricPointIso k Ω
            (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹).hom)).hom.app U t) F :=
  toSheafFiber_galoisStalkActionAt_hom_app Ω a A _ F U t

end TauCeti.AlgebraicGeometry.Scheme
