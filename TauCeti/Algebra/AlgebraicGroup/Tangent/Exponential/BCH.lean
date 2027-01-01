/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Nilpotent
public import TauCeti.Algebra.Lie.BCHGroup
import TauCeti.Algebra.Coalgebra.Convolution.BCH

/-!
# The Baker–Campbell–Hausdorff law for tangent vectors of nilpotent level

Let `H` be a commutative Hopf algebra over `k`, the coordinate ring of an affine group `G`, let `B`
be a commutative `k`-algebra which is a `ℚ`-algebra, and let `I` be a nilpotent ideal of `B`. The
tangent vectors at the identity of `G(B)` with values in `I` form a nilpotent Lie algebra
(`TauCeti.Bialgebra.isNilpotent_congruenceTangent`), because brackets multiply levels. So the
Baker–Campbell–Hausdorff product makes them a group `TauCeti.BCHGroup`, and the exponential
bijection `TauCeti.HopfAlgebra.congruenceExpEquiv` onto the congruence subgroup of level `I` is an
isomorphism of groups. The inclusion of the tangent vectors in the convolution algebra of linear
maps `H → B` is a homomorphism of Lie algebras, which reduces the claim to the formula
`exp (bch x y) = exp x * exp y` in an associative algebra.

## Main definitions

* `TauCeti.HopfAlgebra.congruenceExpMulEquiv`: the exponential as an isomorphism from the BCH group
  of the congruence tangent vectors of nilpotent level onto the congruence subgroup.

## Main results

* `TauCeti.HopfAlgebra.congruenceExpEquiv_bch`: the exponential takes the BCH product to the product
  of points.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, North-Holland (1970), Chapitre II,
  §6, no. 3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6.
-/

public section

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing B]
  [Algebra k B] [Algebra ℚ B] {I : Ideal B}

/-- **The Baker–Campbell–Hausdorff law for tangent vectors of nilpotent level.** The exponential
takes the BCH product of two congruence tangent vectors to the product of their exponentials. The
nilpotency of the Lie algebra, which the BCH product needs, is
`TauCeti.Bialgebra.isNilpotent_congruenceTangent hI`. -/
theorem congruenceExpEquiv_bch [LieRing.IsNilpotent (congruenceTangent k H I)] (hI : IsNilpotent I)
    (d e : congruenceTangent k H I) :
    (congruenceExpEquiv k H hI (bch d e) : WithConv (H →ₐ[k] B)) =
      congruenceExpEquiv k H hI d * congruenceExpEquiv k H hI e := by
  refine toConv_toLinearMap_injective ?_
  simp only [AlgHom.toLinearMap_convMul, toConv_congruenceExpEquiv_apply]
  simpa only [LieHom.toRatLieHom_apply, LieHom.comp_apply, LieIdeal.incl_apply,
    Derivation.toConvLieHom_apply] using
    (Derivation.toConvLieHom.comp (congruenceTangent k H I).incl).toRatLieHom
      |>.exp_map_bch_of_forall_mem hI (fun x h => by
        rw [LieHom.toRatLieHom_apply, LieHom.comp_apply, LieIdeal.incl_apply,
          Derivation.ofConv_toConvLieHom_apply]
        exact mem_congruenceTangent_iff.1 x.property h) d e

variable (k H) in
/-- **The exponential isomorphism of nilpotent level.** For a nilpotent ideal `I` of a commutative
`ℚ`-algebra `B`, the exponential is an isomorphism from the congruence tangent vectors of level `I`,
with the Baker–Campbell–Hausdorff law, onto the congruence subgroup of level `I`. -/
noncomputable def congruenceExpMulEquiv [LieRing.IsNilpotent (congruenceTangent k H I)]
    (hI : IsNilpotent I) : BCHGroup (congruenceTangent k H I) ≃* congruenceSubgroup k H I where
  toEquiv := BCHGroup.log.trans (congruenceExpEquiv k H hI)
  map_mul' a b := Subtype.ext <| by
    simpa only [Equiv.toFun_as_coe, Equiv.trans_apply, BCHGroup.log_mul, Subgroup.coe_mul] using
      congruenceExpEquiv_bch hI (BCHGroup.log a) (BCHGroup.log b)

/-- The underlying map of `congruenceExpMulEquiv` is the exponential of tangent vectors. -/
@[simp]
theorem congruenceExpMulEquiv_apply [LieRing.IsNilpotent (congruenceTangent k H I)]
    (hI : IsNilpotent I) (a : BCHGroup (congruenceTangent k H I)) :
    congruenceExpMulEquiv k H hI a = congruenceExpEquiv k H hI (BCHGroup.log a) :=
  (rfl)

/-- The inverse of `congruenceExpMulEquiv` is the logarithm of points. -/
@[simp]
theorem congruenceExpMulEquiv_symm_apply [LieRing.IsNilpotent (congruenceTangent k H I)]
    (hI : IsNilpotent I) (g : congruenceSubgroup k H I) :
    (congruenceExpMulEquiv k H hI).symm g = BCHGroup.exp ((congruenceExpEquiv k H hI).symm g) :=
  (MulEquiv.symm_apply_eq _).2 (by simp)

end HopfAlgebra

end TauCeti
