/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The central pushout as an extension of a diagonalizable group

Let `G` be an affine group over a field with a central homomorphism `D(X) → G`, and let `p : Y → X`
be a surjective homomorphism of abelian groups with kernel `Z`. The group `(G × D(Y)) / D(X)` is an
extension

```text
1 → G → (G × D(Y)) / D(X) → D(Z) → 1.
```

So it is of finite type if `G` is and `Y` is finitely generated, and it is reductive if `G` is and
`D(Z)` is the multiplicative group. This applies to the quotient `(G × 𝔾ₘ) / μ₂` used by Buzzard and
Gee to define the C-group.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.isShortExact_toDiagonalizable_inl`: the extension.
* `TauCeti.DiagonalizableGroup.CentralPushout.finiteType`: the quotient is of finite type.
* `TauCeti.DiagonalizableGroup.CentralPushout.smooth`: in characteristic zero, it is smooth.
* `TauCeti.DiagonalizableGroup.CentralPushout.reductive`: the quotient is reductive.

## Implementation notes

The character groups live in `Type`, so that the three groups of the extension have coordinate rings
in the universe of the base field.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.DiagonalizableGroup.CentralPushout

universe u

variable {k : Type u} [Field k] {H : Type u} {Y X Z : Type} [CommRing H] [HopfAlgebra k H]
  [CommGroup X] [CommGroup Y] [CommGroup Z]
  {ε : H →ₐc[k] MonoidAlgebra k X} {p : Y →* X} {j : Z →* Y}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

/-- **The quotient `(G × D(Y)) / D(X)` is an extension of `D(Z)` by `G`**, if `Z → Y → X` is a short
exact sequence of abelian groups. -/
theorem isShortExact_toDiagonalizable_inl (hj : Function.Injective j) (hjp : j.range = p.ker) :
    CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom
        (toDiagonalizable hε hp (MonoidHom.ext fun z ↦ hjp.le ⟨z, rfl⟩ : p.comp j = 1)))
      (_root_.CommHopfAlgCat.ofHom (inl hε hp) : centralPushout hε hp ⟶ .of k H) where
  faithfullyFlat := _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective _ fun a b hab ↦ by
    rw [_root_.CommHopfAlgCat.hom_ofHom] at hab
    refine MonoidAlgebra.mapDomainBialgHom_injective_of_injective k hj ?_
    rw [← inr_comp_toDiagonalizable hε hp, BialgHom.comp_apply, BialgHom.comp_apply, hab]
  surjective := inl_surjective hε hp
  ker_eq := by
    have h : HopfIdeal.kerOfSurjective (inl hε hp) (inl_surjective hε hp) =
        CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
          (toDiagonalizable hε hp (MonoidHom.ext fun z ↦ hjp.le ⟨z, rfl⟩ : p.comp j = 1))) := by
      refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
      rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range,
        range_mapDomain_inl (j := j) hε hp (MonoidHom.ext fun z ↦ hjp.le ⟨z, rfl⟩) hjp.ge,
        CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
      rfl
    rw [← h]
    exact (HopfIdeal.kerOfSurjective_toIdeal _ _).symm

/-- If `G` is of finite type and `Y` is finitely generated, then `(G × D(Y)) / D(X)` is of finite
type. -/
instance finiteType [Algebra.FiniteType k H] [IsMulFG Y] :
    Algebra.FiniteType k (centralPushout hε hp) :=
  have : Algebra.FiniteType k (H ⊗[k] MonoidAlgebra k Y) :=
    .trans ‹_› (.baseChange H)
  CommHopfAlgCat.finiteType_of_injective (K := .of k (H ⊗[k] MonoidAlgebra k Y))
    (_root_.CommHopfAlgCat.ofHom (ι hε hp)) (ι_injective hε hp)

/-- In characteristic zero, `(G × D(Y)) / D(X)` is smooth if `G` is of finite type and `Y` is
finitely generated. -/
instance smooth [CharZero k] [Algebra.FiniteType k H] [IsMulFG Y] :
    Algebra.Smooth k (centralPushout hε hp) :=
  (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)

/-- **If `G` is reductive and `D(Y) / D(X)` is the multiplicative group, then `(G × D(Y)) / D(X)` is
reductive.** -/
theorem reductive [Algebra.FiniteType k H] [IsMulFG Y] {j : Multiplicative ℤ →* Y}
    (hj : Function.Injective j) (hjp : j.range = p.ker)
    (hH : reductiveCommHopfAlgProperty k (.of k H)) :
    reductiveCommHopfAlgProperty k (.of k (centralPushout hε hp)) :=
  .of_isShortExact (Q := .of k (MonoidAlgebra k (Multiplicative ℤ)))
    (isShortExact_toDiagonalizable_inl hε hp hj hjp)
    (splitTorusCommHopfAlgProperty.reductive <|
      (splitTorusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
        (_root_.CommHopfAlgCat.isoMk (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ)))
        (splitTorusCommHopfAlgProperty_laurentPolynomial k)) hH

end TauCeti.DiagonalizableGroup.CentralPushout
