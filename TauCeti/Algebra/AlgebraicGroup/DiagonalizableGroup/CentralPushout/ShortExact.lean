/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.FaithfullyFlat
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# The central pushout as an extension of a diagonalizable group

Let `G` be a flat affine group over a commutative ring with a central homomorphism `D(X) → G`, and
let `p : Y → X` be a surjective homomorphism of abelian groups with kernel `Z`. The group
`(G × D(Y)) / D(X)` is an extension

```text
1 → G → (G × D(Y)) / D(X) → D(Z) → 1.
```

So it is smooth if `G` and `D(Z)` are, and of finite type if `G` is and `Z` is finitely generated.
Over a field, it is reductive if `G` and `D(Z)` are. This applies to the quotient
`(G × 𝔾ₘ) / μ₂` used by Buzzard and Gee to define the C-group.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.isShortExact_toDiagonalizable_inl`: the extension.
* `TauCeti.DiagonalizableGroup.CentralPushout.finiteType`: the quotient is of finite type if `G` is
  and the kernel of `Y → X` is finitely generated.
* `TauCeti.DiagonalizableGroup.CentralPushout.smooth_of_range_eq_ker`: the quotient is smooth if `G`
  and `D(Z)` are.
* `TauCeti.DiagonalizableGroup.CentralPushout.smooth`: over a field of characteristic zero, the
  quotient is smooth if `G` is of finite type and the kernel of `Y → X` is finitely generated.
* `TauCeti.DiagonalizableGroup.CentralPushout.reductive`: over a field, the quotient is reductive if
  `G` and `D(Z)` are.
* `TauCeti.DiagonalizableGroup.CentralPushout.reductive_toMultiplicativeZMod`: the case
  `(G × 𝔾ₘ) / μₙ`.

## Implementation notes

The character groups live in `Type`, so that the three groups of the extension have coordinate rings
in the universe of the base ring.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.DiagonalizableGroup.CentralPushout

universe u

section CommRing

variable {k : Type u} [CommRing k] {H : Type u} {Y X Z : Type} [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H]
  [CommGroup X] [CommGroup Y] [CommGroup Z]
  {ε : H →ₐc[k] MonoidAlgebra k X} {p : Y →* X} {j : Z →* Y}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

private theorem kerOfSurjective_inl (hj : p.comp j = 1) (hjp : p.ker ≤ j.range) :
    HopfIdeal.kerOfSurjective (inl hε hp) (inl_surjective hε hp) =
      CommHopfAlgCat.kernelHopfIdeal
        (_root_.CommHopfAlgCat.ofHom (toDiagonalizable hε hp hj)) := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range,
    range_mapDomain_inl (j := j) hε hp hj hjp,
    CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
  -- Both sides are the kernel of `BialgHom.mapDomain (toDiagonalizable hε hp _)`. On the right
  -- its domain is the object of the functor of points, which is only definitionally equal to the
  -- type of points, so the kernels cannot be matched by rewriting.
  rfl

/-- **The quotient `(G × D(Y)) / D(X)` is an extension of `D(Z)` by `G`**, if `Z → Y → X` is a short
exact sequence of abelian groups. -/
theorem isShortExact_toDiagonalizable_inl (hj : Function.Injective j) (hjp : j.range = p.ker) :
    CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom
        (toDiagonalizable hε hp ((MonoidHom.range_le_ker_iff _ _).mp hjp.le)))
      (_root_.CommHopfAlgCat.ofHom (inl hε hp) : centralPushout hε hp ⟶ .of k H) where
  faithfullyFlat := by
    have hpj : p.comp j = 1 := (MonoidHom.range_le_ker_iff _ _).mp hjp.le
    have : Module.Flat k (centralPushout hε hp ⧸ (CommHopfAlgCat.kernelHopfIdeal
        (_root_.CommHopfAlgCat.ofHom (toDiagonalizable hε hp hpj))).toIdeal) :=
      .of_linearEquiv (HopfIdeal.kerLiftBialgEquivOfEq _ (inl_surjective hε hp)
        (kerOfSurjective_inl hε hp hpj hjp.ge)).toLinearEquiv
    -- The homomorphism to `D(Z)` lifts along the faithfully flat homomorphism `D(Y) → D(Z)`.
    have hY := MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective k j hj
    let := (MonoidAlgebra.mapDomainRingHom k j).toAlgebra
    refine _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_forall_isMaximal_exists_comp_eq_algebraMap _
      fun m hm ↦ ?_
    obtain ⟨q, hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hY).2 ⟨m, hm.isPrime⟩
    refine ⟨MonoidAlgebra k Y, inferInstance, inferInstance, q, congrArg PrimeSpectrum.asIdeal hq,
      hY.flat, (inr hε hp : _ →+* MonoidAlgebra k Y), ?_⟩
    refine RingHom.ext fun a ↦ ?_
    have ha : inr hε hp (toDiagonalizable hε hp hpj a) = MonoidAlgebra.mapDomain j a := by
      rw [← BialgHom.comp_apply, inr_comp_toDiagonalizable, MonoidAlgebra.coe_mapDomainBialgHom]
    rw [RingHom.algebraMap_toAlgebra]
    simpa using ha
  surjective := inl_surjective hε hp
  ker_eq := by
    rw [← kerOfSurjective_inl hε hp _ hjp.ge]
    exact (HopfIdeal.kerOfSurjective_toIdeal _ _).symm

/-- **If `G` and `D(Z) = D(Y) / D(X)` are smooth, then so is `(G × D(Y)) / D(X)`**, over every
commutative ring. -/
theorem smooth_of_range_eq_ker [Algebra.Smooth k H] [Algebra.Smooth k (MonoidAlgebra k Z)]
    (hj : Function.Injective j) (hjp : j.range = p.ker) :
    Algebra.Smooth k (centralPushout hε hp) :=
  (isShortExact_toDiagonalizable_inl hε hp hj hjp).algebraSmooth

/-- If `G` is of finite type and the kernel of `Y → X` is finitely generated, then
`(G × D(Y)) / D(X)` is of finite type. -/
instance finiteType [Algebra.FiniteType k H] [IsMulFG p.ker] :
    Algebra.FiniteType k (centralPushout hε hp) := by
  have h := isShortExact_toDiagonalizable_inl hε hp p.ker.subtype_injective p.ker.range_subtype
  have hj : p.comp p.ker.subtype = 1 := (MonoidHom.range_le_ker_iff _ _).mp p.ker.range_subtype.le
  let φ : _root_.CommHopfAlgCat.of k (MonoidAlgebra k p.ker) ⟶ centralPushout hε hp :=
    _root_.CommHopfAlgCat.ofHom (toDiagonalizable hε hp hj)
  have : Algebra.FiniteType k (centralPushout hε hp ⧸ (CommHopfAlgCat.kernelHopfIdeal φ).toIdeal) :=
    .equiv ‹_› (HopfIdeal.kerLiftBialgEquivOfEq _ (inl_surjective hε hp)
      (kerOfSurjective_inl hε hp hj p.ker.range_subtype.ge)).toAlgEquiv.symm
  let := φ.hom.toAlgHom.toAlgebra
  have : Module.FaithfullyFlat (MonoidAlgebra k p.ker) (centralPushout hε hp) := h.faithfullyFlat
  -- Over the quotient itself, the homomorphism to `D(Z)` becomes a projection with fibre `G`.
  have : Algebra.FiniteType (centralPushout hε hp)
      (centralPushout hε hp ⊗[MonoidAlgebra k p.ker] centralPushout hε hp) :=
    .equiv inferInstance (CommHopfAlgCat.kernelPairTensorEquiv φ).symm
  have : Algebra.FiniteType (MonoidAlgebra k p.ker) (centralPushout hε hp) :=
    .of_finiteType_tensorProduct_of_faithfullyFlat (centralPushout hε hp)
  have : IsScalarTower k (MonoidAlgebra k p.ker) (centralPushout hε hp) :=
    .of_algebraMap_eq fun a ↦ (φ.hom.toAlgHom.commutes a).symm
  exact .trans (inferInstance : Algebra.FiniteType k (MonoidAlgebra k p.ker)) ‹_›

end CommRing

variable {k : Type u} [Field k] {H : Type u} {Y X Z : Type} [CommRing H] [HopfAlgebra k H]
  [CommGroup X] [CommGroup Y] [CommGroup Z]
  {ε : H →ₐc[k] MonoidAlgebra k X} {p : Y →* X} {j : Z →* Y}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

/-- Over a field of characteristic zero, `(G × D(Y)) / D(X)` is smooth if `G` is of finite type and
the kernel of `Y → X` is finitely generated. -/
instance smooth [CharZero k] [Algebra.FiniteType k H] [IsMulFG p.ker] :
    Algebra.Smooth k (centralPushout hε hp) :=
  (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)

/-- **If `G` and `D(Z) = D(Y) / D(X)` are reductive, then so is `(G × D(Y)) / D(X)`.** -/
theorem reductive [Algebra.FiniteType k H] [IsMulFG p.ker] [IsMulFG Z]
    (hj : Function.Injective j) (hjp : j.range = p.ker)
    (hZ : reductiveCommHopfAlgProperty k (.of k (MonoidAlgebra k Z)))
    (hH : reductiveCommHopfAlgProperty k (.of k H)) :
    reductiveCommHopfAlgProperty k (.of k (centralPushout hε hp)) :=
  .of_isShortExact (Q := .of k (MonoidAlgebra k Z))
    (isShortExact_toDiagonalizable_inl hε hp hj hjp) hZ hH

open RootsOfUnityGroup in
private theorem range_one_eq_ker_toMultiplicativeZMod_zero :
    (1 : Unit →* Multiplicative ℤ).range = (toMultiplicativeZMod 0).ker := by
  rw [ker_toMultiplicativeZMod_eq_range,
    show (powMonoidHom 0 : Multiplicative ℤ →* _) = 1 from MonoidHom.ext fun x ↦ pow_zero x,
    MonoidHom.range_one, MonoidHom.range_one]

section RootsOfUnity

variable {n : ℕ} {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod n))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))

/-- If `G` is reductive, then so is `(G × 𝔾ₘ) / μₙ`, for a central homomorphism `μₙ → G`. -/
theorem reductive_toMultiplicativeZMod [Algebra.FiniteType k H]
    (hH : reductiveCommHopfAlgProperty k (.of k H)) :
    reductiveCommHopfAlgProperty k
      (.of k (centralPushout hε (RootsOfUnityGroup.toMultiplicativeZMod_surjective n))) := by
  obtain rfl | hn := eq_or_ne n 0
  · -- For `n = 0`, the group `μₙ` is `𝔾ₘ` and the quotient by `G` is trivial.
    exact reductive hε _ (Function.injective_of_subsingleton _)
      range_one_eq_ker_toMultiplicativeZMod_zero
      (splitTorusCommHopfAlgProperty.reductive <|
        (splitTorusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
          (_root_.CommHopfAlgCat.isoMk
            (MonoidAlgebra.bialgEquivOfSubsingleton (R := k) (M := Unit)).symm))
          (splitTorusCommHopfAlgProperty_trivial k)) hH
  · exact reductive hε _ (pow_left_injective hn)
      (RootsOfUnityGroup.ker_toMultiplicativeZMod_eq_range n).symm
      (splitTorusCommHopfAlgProperty.reductive <|
        (splitTorusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
          (_root_.CommHopfAlgCat.isoMk (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ)))
          (splitTorusCommHopfAlgProperty_laurentPolynomial k)) hH

end RootsOfUnity

end TauCeti.DiagonalizableGroup.CentralPushout
