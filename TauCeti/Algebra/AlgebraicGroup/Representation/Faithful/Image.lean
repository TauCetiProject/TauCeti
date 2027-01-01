/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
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

If `H` is of finite type and the differential of the representation is injective, then the
homomorphism to the image is an isogeny. This holds for example for the adjoint representation of a
group whose Lie algebra has trivial center.

## Main results

* `TauCeti.Comodule.exists_isFaithful_corestrict_eq`: a finite-dimensional comodule is the
  corestriction of a faithful comodule of a finite-type Hopf algebra along an injective morphism.
* `TauCeti.Comodule.exists_isIsogeny_isFaithful_corestrict_eq_of_differential_injective`: the
  morphism is an isogeny if the differential of the representation is injective.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 5.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§3.3 and 15.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v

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

/-- **A representation with injective differential is faithful up to isogeny.** Let `M` be a
finite-dimensional comodule of a commutative Hopf algebra `H` of finite type over a field, such that
`Lie(H)` acts faithfully on `M`. Then `M` is the corestriction of a faithful comodule along the
coordinate map of an isogeny. -/
theorem exists_isIsogeny_isFaithful_corestrict_eq_of_differential_injective {k H M : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup M] [Module k M]
    [ρ : Comodule k H M] [Module.Finite k M]
    (hM : Function.Injective (differential (R := k) (H := H) (M := M))) :
    ∃ (A : FiniteTypeCommHopfAlgCat.{u, u} k) (f : A →ₐc[k] H) (_ : Comodule k A M),
      CommHopfAlgCat.IsIsogeny (CommHopfAlgCat.ofHom f) ∧
        IsFaithful (k := k) (H := A) (V := M) ∧ Corestrict f.toCoalgHom = ρ := by
  obtain ⟨A, f, σ, hf, hA, rfl⟩ := exists_isFaithful_corestrict_eq (k := k) (H := H) (M := M)
  refine ⟨A, f, σ, CommHopfAlgCat.isIsogeny_of_injective_of_derivationCompLieHom_injective hf ?_,
    hA, rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun d hd ↦ (injective_iff_map_eq_zero _).1 hM d <|
    LinearMap.ext fun m ↦ ?_
  rw [differential_corestrict]
  rw [derivationCompLieHom_apply, CommHopfAlgCat.hom_ofHom] at hd
  rw [hd, map_zero]

end TauCeti.Comodule
