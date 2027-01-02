/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.GeometricallyReductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.OrbitClosure

/-!
# The coadjoint nilpotent cone of the general linear group and orbit closures

The group `GLₙ` over an algebraically closed field `K` of any characteristic is geometrically
reductive. So a covector on `𝔤𝔩ₙ` with values in `K` lies on the coadjoint nilpotent cone if and
only if the Zariski closure of its orbit under `GLₙ(K)` contains `0`. The cone can be defined over
any commutative ring `R` such that `K` is flat over `R`, for example over the integers if `K` has
characteristic zero.

## Main results

* `TauCeti.GeneralLinear.mem_coadjointNilpotentConePoints_iff_forall_algHom`: the description of
  the cone of `GLₙ` by orbit closures.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2 and Appendix 1.C.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

attribute [local instance] Derivation.adjointComodule

/-- **The coadjoint nilpotent cone of `GLₙ`.** Let `K` be an algebraically closed field that is flat
over the base ring `R`. A covector `ψ` on `𝔤𝔩ₙ` with values in `K` lies on the coadjoint nilpotent
cone if and only if `0` lies in the Zariski closure of its orbit: every polynomial function that
vanishes at `ψ ∘ Ad(g)` for all `g` in `GLₙ(K)` vanishes at `0`. -/
theorem mem_coadjointNilpotentConePoints_iff_forall_algHom {R : Type u} {K : Type v}
    [CommRing R] [Field K] [Algebra R K] [Module.Flat R K] [IsAlgClosed K] {n : ℕ}
    {ψ : Module.Dual K
      (K ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n)))} :
    ψ ∈ coadjointNilpotentConePoints R (coordinateHopfAlgebra R n) K ↔
      ∀ p : SymmetricAlgebra K
          (K ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))),
        (∀ g : coordinateHopfAlgebra R n →ₐ[R] K,
          SymmetricAlgebra.lift (ψ ∘ₗ Comodule.endOfPoint _ g) p = 0) →
          SymmetricAlgebra.algebraMapInv p = 0 :=
  TauCeti.mem_coadjointNilpotentConePoints_iff_forall_algHom
    (isGeometricallyReductive_tensorProduct_coordinateHopfAlgebra K)

end TauCeti.GeneralLinear
