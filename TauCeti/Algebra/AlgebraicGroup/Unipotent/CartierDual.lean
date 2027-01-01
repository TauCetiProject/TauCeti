/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Coconnected
import TauCeti.RingTheory.Idempotents.Connected.Artinian

/-!
# Finite commutative unipotent groups are the duals of connected groups

Let `G` be a finite commutative group scheme over a field, with coordinate algebra `H`. The Cartier
dual of `G` has coordinate algebra the convolution dual of `H`. This file proves that `G` is
unipotent exactly when its Cartier dual is connected.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty_iff_connectedSpace_convolutionDual`: the criterion.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5 and Section 11.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §8.5 and §9.5.
-/

public section

open _root_.CommHopfAlgCat

namespace TauCeti

universe u v

/-- **Unipotence and Cartier duality.** A finite commutative group scheme over a field is unipotent
exactly when its Cartier dual is connected. -/
theorem unipotentCommHopfAlgProperty_iff_connectedSpace_convolutionDual (k : Type u) (H : Type v)
    [Field k] [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H] [Module.Finite k H] :
    unipotentCommHopfAlgProperty k (.of k H) ↔
      ConnectedSpace (PrimeSpectrum (ConvolutionDual k H)) := by
  have : IsArtinianRing (ConvolutionDual k H) := .of_finite k _
  rw [unipotentCommHopfAlgProperty_iff_isCoconnected,
    Bialgebra.isCoconnected_iff_isNilpotent_ker_counit_convolutionDual,
    RingHom.isNilpotent_ker_iff_connectedSpace_primeSpectrum]

end TauCeti
