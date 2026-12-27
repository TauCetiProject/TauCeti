/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-!
# A representation is faithful on its image

Let `H` be a commutative Hopf algebra over a field `k`, not assumed to be of finite type, and let
`M` be a finite-dimensional `H`-comodule. In a basis, `M` is a homomorphism from the affine group
represented by `H` to `GLₙ`. The coordinate ring `A` of its image is the quotient of `O(GLₙ)` by
the kernel of the coordinate morphism `O(GLₙ) → H`. So `A` is of finite type, it embeds in `H`, the
coaction on `M` comes from a coaction of `A`, and `M` is faithful over `A`.

This reduces a statement on finite-dimensional comodules of arbitrary commutative Hopf algebras to
faithful comodules of Hopf algebras of finite type.

## Main results

* `TauCeti.Comodule.IsFaithful.finiteType`: a commutative Hopf algebra with a faithful comodule is
  of finite type.
* `TauCeti.Comodule.IsFaithful.subsingleton_points`: a group with a faithful representation on the
  zero module has only one point.
* `TauCeti.Comodule.exists_isFaithful_corestrict_eq`: a finite-dimensional comodule is the
  corestriction of a faithful comodule of a finite-type Hopf algebra along an injective morphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 5.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§3.3 and 15.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v

/-- A commutative Hopf algebra with a faithful comodule is of finite type. -/
theorem IsFaithful.finiteType {k H M : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommMonoid M] [Module k M] [Comodule k H M]
    (hM : IsFaithful (k := k) (H := H) (V := M)) : Algebra.FiniteType k H := by
  obtain ⟨d, b, -⟩ := isFaithful_def.mp hM
  exact .of_surjective (coordinateBialgHom (H := H) b).toAlgHom
    ((coordinateBialgHom_surjective_iff_isFaithful b).mpr hM)

/-- An affine group with a faithful representation on the zero module has only one point. -/
theorem IsFaithful.subsingleton_points {k H M : Type u} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [AddCommMonoid M] [Module k M] [Comodule k H M] [Subsingleton M]
    (hM : IsFaithful (k := k) (H := H) (V := M)) (A : Type*) [CommSemiring A] [Algebra k A] :
    Subsingleton (WithConv (H →ₐ[k] A)) :=
  (pointsAction_injective_of_isFaithful (K := A) hM).subsingleton

/-- **A representation is faithful on its image.** Every finite-dimensional comodule `M` of a
commutative Hopf algebra `H` over a field is the corestriction, along an injective morphism of
bialgebras `f : A → H`, of a faithful comodule of a commutative Hopf algebra `A` of finite type. -/
theorem exists_isFaithful_corestrict_eq {k : Type u} [Field k] {H : Type v} [CommRing H]
    [HopfAlgebra k H] {M : Type u} [AddCommMonoid M] [Module k M] [ρ : Comodule k H M]
    [Module.Finite k M] :
    ∃ (A : FiniteTypeCommHopfAlgCat.{u, u} k) (f : A →ₐc[k] H) (σ : Comodule k A M),
      Function.Injective f ∧ IsFaithful (k := k) (H := A) (V := M) ∧
        Corestrict f.toCoalgHom = ρ := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let b := Module.finBasis k M
  let c := coordinateBialgHom (H := H) b
  let I := HopfIdeal.ker c
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let f := Bialgebra.Quotient.liftBialgHom I.toIdeal c (HopfIdeal.ker_toIdeal c).le
  have hfq : f.comp q = c := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal c _
  let σ := b.comoduleOfCoordinateBialgHom q
  have hσ : coordinateBialgHom b = q := b.coordinateBialgHom_comoduleOfCoordinateBialgHom q
  refine ⟨FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k _ ⧸ I.toIdeal),
    f, σ, Bialgebra.Quotient.liftBialgHom_injective I.toIdeal c _ (HopfIdeal.ker_toIdeal c).ge,
    ?_, ?_⟩
  · rw [← coordinateBialgHom_surjective_iff_isFaithful b, hσ]
    exact Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  · -- Both comodule structures over `H` have the coordinate morphism `c`.
    refine b.comoduleEquivCoordinateBialgHom.injective ?_
    rw [b.comoduleEquivCoordinateBialgHom_apply, b.comoduleEquivCoordinateBialgHom_apply,
      coordinateBialgHom_corestrict, hσ, hfq]

end TauCeti.Comodule
