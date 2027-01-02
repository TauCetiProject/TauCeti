/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Nilpotent.AdjointQuotient
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Normal

/-!
# The nilpotent cone is a normal scheme

Let `G` be a connected affine group of finite type over an algebraically closed field of
characteristic zero whose Lie algebra `𝔤` has nondegenerate Killing form. The nilpotent cone
`TauCeti.nilpotentCone`, the scheme-theoretic zero fibre of the adjoint quotient `𝔤 ⟶ 𝔤 // G`, is a
normal scheme (`TauCeti.isNormalScheme_nilpotentCone`): its coordinate ring is an integrally closed
domain.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. **85** (1963),
  327–404.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [ConnectedSpace (PrimeSpectrum G)]
  [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k G))]

/-- **Kostant: the nilpotent cone is a normal scheme.** For a connected affine group of finite type
over an algebraically closed field of characteristic zero whose Lie algebra has nondegenerate
Killing form, every local ring of the nilpotent cone is an integrally closed domain. -/
theorem isNormalScheme_nilpotentCone : AlgebraicGeometry.IsNormalScheme (nilpotentCone k G) := by
  have := isPrime_nilpotentConeIdeal (k := k) (H := G)
  exact (AlgebraicGeometry.isNormalScheme_Spec_iff _).mpr
    isIntegrallyClosed_quotient_nilpotentConeIdeal

end TauCeti
