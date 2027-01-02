/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Morphisms to the pinned simply connected root datum

Let `f` be a morphism from a root datum `P` to the pinned simply connected root datum of a Dynkin
type `t`. Since `f` is a bijection on roots, the numbered simple roots of `t` correspond to the
roots `f.indexEquiv.symm (t.simpleIndex ht k)` of `P`. This file describes the roots of `P` and the
map of `f` on weights in terms of them. The weight map need not be injective, so `P` may have a
central torus.

## Main results

* `RootPairing.Hom.root_eq_sum_simpleRootCoefficients`: a root of `P` is the combination of these
  roots with the coefficients of the corresponding root of type `t`.
* `RootPairing.Hom.weightMap_apply_eq_coroot'`: the coordinates of `f.weightMap x` are the values of
  `x` on the corresponding coroots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open TauCeti

namespace RootPairing.Hom

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  {t : DynkinType} {ht : t.Valid} (f : P.Hom (t.simplyConnectedRootDatum ht))

/-- **The coefficients of a root in the simple roots are those of its Dynkin type.** This is the
counterpart for roots of `RootPairing.Base.coroot_eq_sum_componentIndexEquiv`. -/
theorem root_eq_sum_simpleRootCoefficients (i : ι) :
    P.root i = ∑ k, t.simpleRootCoefficients ht (f.indexEquiv i) k •
      P.root (f.indexEquiv.symm (t.simpleIndex ht k)) := by
  have : Finite ι := .of_equiv _ f.indexEquiv.symm
  refine (P.root_eq_sum_zsmul_iff_of_pairingIn (P₂ := t.simplyConnectedRootDatum ht) f.indexEquiv
    (pairingIn_eq_of_pairing_eq fun _ _ ↦ f.pairing) _ _ i).mp ?_
  simp only [Equiv.apply_symm_apply, t.sum_smul_root_simpleIndex ht,
    t.vecMul_simpleRootCoefficients ht]

/-- The coordinates of `f.weightMap x` are the values of `x` on the simple coroots. -/
theorem weightMap_apply_eq_coroot' (x : X) (k : Fin t.rank) :
    f.weightMap x k = P.coroot' (f.indexEquiv.symm (t.simpleIndex ht k)) x := by
  rw [← f.coroot'_weightMap, Equiv.apply_symm_apply, t.coroot'_simpleIndex_apply ht]

end RootPairing.Hom
