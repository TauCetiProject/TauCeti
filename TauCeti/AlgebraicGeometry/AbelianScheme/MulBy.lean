/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Multiplication by an integer on an abelian scheme

For a commutative abelian scheme `A` over an arbitrary base scheme `S` and an integer `n`,
multiplication by `n` is the homomorphism `[n] : A ⟶ A` whose underlying morphism over `S` is the
`n`-th power `𝟙 ^ n` of the identity for the group law on points. Commutativity is what makes this
power map a homomorphism; it is taken as an explicit `IsCommMonObj` hypothesis, as for the base
change of endomorphism rings `TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange`. Over a field
the hypothesis is discharged by the instance
`TauCeti.AlgebraicGeometry.AbelianScheme.isCommMonObj_of_field`. Over a general base, commutativity
of every abelian scheme is roadmap item A1.2(2), to be registered as the instance
`AbelianScheme.isCommMonObj`, which is not yet available. Until it is, the declarations here are
conditional on commutativity of `A`, and the binder is to be dropped once that instance lands.

This file records the basic identities of `[n]` (`[0]` is the zero homomorphism, `[1]` the identity,
`[-1]` the inversion, `[-n]` and `[m - n]` the pointwise inverse and quotient, `[m + n]` the
pointwise product and `[m * n]` the composite), that homomorphisms commute with `[n]`, and its two
comparisons: arbitrary base change carries `[n]` to `[n]`, and over a field `[n]` is the
multiplication map of the corresponding abelian variety.
On an abelian scheme of relative dimension zero, `[n]` is the identity for every `n`, including
`0`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy`: multiplication by `n`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.baseChangeFunctor_map_mulBy`: base change of `[n]`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.toAbelianVarietyFunctor_map_mulBy`: the comparison
  with `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy` over a field.
* `TauCeti.AlgebraicGeometry.AbelianScheme.mulBy_eq_id_of_relativeDimension_eq_zero`: `[n]` is the
  identity in relative dimension zero.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* J. S. Milne, *Abelian Varieties* (2022), §20.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S T : Scheme.{u}}

noncomputable section

/-- **Multiplication by `n`** on a commutative abelian scheme `A` over `S`: the image of the
integer `n` of the endomorphism ring of the commutative group scheme of `A`. Its underlying
morphism over `S` is the `n`-th power of the identity for the group law on points
(`toOverHom_mulBy`), so that it sends a point `x` to `x ^ n`. -/
def mulBy (A : AbelianScheme S) [IsCommMonObj A.toOver] (n : ℤ) : A ⟶ A :=
  InducedCategory.homMk ((CommGrp.forget₂Grp (Over S)).map (n : End (CommGrp.mk A.toOver)).asHom)

variable (A : AbelianScheme S) [IsCommMonObj A.toOver]

/-- The underlying homomorphism of group schemes of `[n]` is multiplication by the integer `n` of
the endomorphism ring of the commutative group scheme of `A`. Its kernel is therefore the
`n`-torsion `TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n`. -/
lemma toGrpFunctor_map_mulBy (n : ℤ) :
    toGrpFunctor.map (A.mulBy n) =
      (CommGrp.forget₂Grp (Over S)).map (n : End (CommGrp.mk A.toOver)).asHom :=
  (rfl)

/-- `[n]` is the integer `n` of the endomorphism ring of the commutative group object of `A`. -/
lemma toOverHom_mulBy_eq_intCast (n : ℤ) :
    toOverHom (A.mulBy n) = (n : End (CommGrp.mk A.toOver)).asHom.hom.hom.hom :=
  (rfl)

/-- The underlying morphism of `[n]` over `S` is the `n`-th power of the identity. -/
lemma toOverHom_mulBy (n : ℤ) : toOverHom (A.mulBy n) = 𝟙 A.toOver ^ n := by
  rw [toOverHom_mulBy_eq_intCast, CommGrp.intCast_hom_hom_hom]

/-- Multiplication by `n` sends a point `x` of `A`, with values in any `X` over `S`, to `x ^ n`. -/
@[reassoc (attr := simp)]
lemma comp_toOverHom_mulBy {X : Over S} (x : X ⟶ A.toOver) (n : ℤ) :
    x ≫ toOverHom (A.mulBy n) = x ^ n := by
  rw [toOverHom_mulBy, GrpObj.comp_zpow, Category.comp_id]

/-- `[1]` is the identity. -/
@[simp]
lemma mulBy_one : A.mulBy 1 = 𝟙 A :=
  toOverHom_injective <| by rw [toOverHom_mulBy, zpow_one, toOverHom_id]

/-- `[0]` is the zero homomorphism: its underlying morphism is the unit of the group law on
points, the structure morphism followed by the zero section. -/
@[simp]
lemma toOverHom_mulBy_zero : toOverHom (A.mulBy 0) = 1 := by
  rw [toOverHom_mulBy, zpow_zero]

/-- `[-1]` is the inversion of the group law of `A`. -/
-- Higher priority than `toOverHom_mulBy_neg`, which would otherwise rewrite `[-1]` to `[1]⁻¹`.
@[simp high]
lemma toOverHom_mulBy_neg_one : toOverHom (A.mulBy (-1)) = ι[A.toOver] := by
  rw [toOverHom_mulBy, zpow_neg_one, Hom.inv_def, Category.id_comp]

/-- `[m + n]` is the pointwise product of `[m]` and `[n]` for the group law on points. -/
@[simp]
lemma toOverHom_mulBy_add (m n : ℤ) :
    toOverHom (A.mulBy (m + n)) = toOverHom (A.mulBy m) * toOverHom (A.mulBy n) := by
  simp only [toOverHom_mulBy, zpow_add]

/-- `[-n]` is the pointwise inverse of `[n]` for the group law on points. -/
@[simp]
lemma toOverHom_mulBy_neg (n : ℤ) : toOverHom (A.mulBy (-n)) = (toOverHom (A.mulBy n))⁻¹ := by
  simp only [toOverHom_mulBy, zpow_neg]

/-- `[m - n]` is the pointwise quotient of `[m]` by `[n]` for the group law on points. -/
@[simp]
lemma toOverHom_mulBy_sub (m n : ℤ) :
    toOverHom (A.mulBy (m - n)) = toOverHom (A.mulBy m) / toOverHom (A.mulBy n) := by
  simp only [toOverHom_mulBy, zpow_sub, div_eq_mul_inv]

/-- `[m * n]` is `[n]` followed by `[m]`. -/
@[simp]
lemma mulBy_mul (m n : ℤ) : A.mulBy (m * n) = A.mulBy n ≫ A.mulBy m :=
  toOverHom_injective <| by
    rw [toOverHom_comp, comp_toOverHom_mulBy, toOverHom_mulBy, toOverHom_mulBy, zpow_mul']

variable {A} in
/-- **Homomorphisms commute with multiplication by `n`.** -/
@[reassoc]
lemma mulBy_comp {B : AbelianScheme S} [IsCommMonObj B.toOver] (f : A ⟶ B) (n : ℤ) :
    A.mulBy n ≫ f = f ≫ B.mulBy n :=
  toOverHom_injective <| by
    rw [toOverHom_comp, toOverHom_comp, comp_toOverHom_mulBy, toOverHom_mulBy, GrpObj.zpow_comp,
      Category.id_comp]

/-- **Base change of multiplication by `n`.** Pulling back `[n]` on `A` along `p : T ⟶ S` gives
`[n]` on `A.baseChange p`. -/
@[simp]
lemma baseChangeFunctor_map_mulBy (p : T ⟶ S) (n : ℤ) :
    (baseChangeFunctor p).map (A.mulBy n) = (A.baseChange p).mulBy n :=
  toOverHom_injective <| by
    -- Both sides are images of the integer `n` of an endomorphism ring, and `endBaseChange` is a
    -- ring homomorphism.
    rw [toOverHom_baseChangeFunctor_map, toOverHom_mulBy_eq_intCast,
      ← endBaseChange_apply_asHom_hom_hom_hom, map_intCast]
    exact ((A.baseChange p).toOverHom_mulBy_eq_intCast n).symm

/-- **Multiplication by `n` over a field.** Over `Spec K`, the functor to abelian varieties carries
`[n]` to multiplication by `n` on the corresponding abelian variety. -/
@[simp]
lemma toAbelianVarietyFunctor_map_mulBy {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
    (n : ℤ) :
    toAbelianVarietyFunctor.map (A.mulBy n) = AbelianVariety.mulBy A.toAbelianVariety n :=
  AbelianVariety.Hom.toOverHom_injective <| by
    rw [toOverHom_toAbelianVarietyFunctor_map, toOverHom_mulBy_eq_intCast]
    -- Both sides are now `(n : End (CommGrp.mk A.toOver)).asHom.hom.hom.hom`, but the right one
    -- is typed over `A.toAbelianVariety.toOver`, which is `A.toOver` only by unfolding
    -- (`toAbelianVariety_toOver`, proved by `rfl`); this blocks `rw`, so the step is a term.
    -- `AbelianVariety.Hom.toOverHom f` is the projection `f.hom.hom.hom.hom` (its `abbrev`).
    exact congrArg (fun f ↦ f.hom.hom.hom)
      (AbelianVariety.intCast_asHom_eq_mulBy_hom A.toAbelianVariety n)

/-- **Multiplication by `n` in relative dimension zero.** On an abelian scheme of relative dimension
zero at every point of the base, `[n]` is the identity for every integer `n`, including `0`. -/
lemma mulBy_eq_id_of_relativeDimension_eq_zero (h : ∀ s, A.relativeDimension s = 0) (n : ℤ) :
    A.mulBy n = 𝟙 A :=
  have := A.subsingleton_hom_of_relativeDimension_eq_zero h A
  Subsingleton.elim _ _

end

end TauCeti.AlgebraicGeometry.AbelianScheme
