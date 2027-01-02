/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The homomorphism of tori given by a homomorphism of root data

Let `f : P' → P` be a homomorphism of root data, in the sense of Mathlib's `RootPairing.Hom`. Its
map of weights `M' → M` is a homomorphism of split tori `D(M) → D(M')`, for instance the restriction
to maximal tori of a central isogeny `G → G'` with étale kernel. This file describes its kernel in
the case that the roots of `P'` span `M'`, as for an adjoint group `G'`.

## Main results

* `RootPairing.Hom.mem_ker_pointsMap_weightMap_iff`: if the roots of `P'` span `M'`, the kernel of
  `D(M) → D(M')` is the intersection of the kernels of the roots of `P`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.b and §23.a.
-/

public section

open TauCeti WithConv

/-- **The kernel of the homomorphism of tori given by a homomorphism of root data** `f : P' → P`,
if the roots of `P'` span its weights. A point of `D(M)` maps to `1` in `D(M')` exactly when every
root of `P` takes the value `1` at it. For an isogeny of split semisimple groups onto the adjoint
group, these points are the points of the centre. -/
theorem RootPairing.Hom.mem_ker_pointsMap_weightMap_iff {R ι ι' M M' N N' B : Type*}
    [CommSemiring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [CommSemiring B] [Algebra R B] {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} (f : P'.Hom P)
    (hspan : P'.rootSpan ℤ = ⊤) {t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)} :
    t ∈ (DiagonalizableGroup.pointsMap (R := R) (A := B)
        f.weightMap.toAddMonoidHom.toMultiplicative).ker ↔
      ∀ i, DiagonalizableGroup.pointsMulEquiv t (Multiplicative.ofAdd (P.root i)) = 1 := by
  rw [MonoidHom.mem_ker, ← f.monoidHom_comp_weightMap_eq_one_iff hspan,
    ← DiagonalizableGroup.pointsMulEquiv_pointsMap]
  exact (map_eq_one_iff _ (DiagonalizableGroup.pointsMulEquiv (R := R) (A := B)).injective).symm
