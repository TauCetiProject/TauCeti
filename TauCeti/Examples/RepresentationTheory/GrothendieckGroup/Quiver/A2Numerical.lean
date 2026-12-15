/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.Numerical
public import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Basic

/-!
# The numerical Grothendieck groups of `1 ⟶ 2`

For the quiver `1 ⟶ 2`, the Kronecker quiver with a single arrow, the left and right numerical
quotients of `G₀(mod kQ)` by the radicals of the Ext-Euler pairing are `G₀(mod kQ)` itself. This
specializes `TauCeti.extEulerLeftNumericalQuotientMk_bijective_pathAlgebra` and
`TauCeti.extEulerRightNumericalQuotientMk_bijective_pathAlgebra`, which hold for every finite
acyclic quiver, to `1 ⟶ 2`. Its Ringel Euler matrix `[1, -1; 0, 1]` is
`TauCeti.Quiver.Kronecker.eulerMatrixA2`, with determinant `1`
(`TauCeti.Quiver.Kronecker.det_eulerMatrixA2`).
-/

public section

namespace TauCeti.Examples.RepresentationTheory.A2Numerical

open TauCeti.Quiver

universe v

variable {A : Type v} [Unique A]

/-- Both numerical Grothendieck groups of `1 ⟶ 2` are `G₀(mod kQ)` itself: the general
bijectivity of the numerical quotient maps for finite acyclic quivers, specialized to
`1 ⟶ 2`. -/
example (k : Type v) [Field k] :
    Function.Bijective (extEulerLeftNumericalQuotientMk
        (isExtensionClosed_finiteModules (pathAlgebra k (Kronecker A)))
        (isExtensionClosed_finiteModules (pathAlgebra k (Kronecker A)))
        (isEulerAdmissibleOn_isFG_pathAlgebra k (Kronecker A))) ∧
      Function.Bijective (extEulerRightNumericalQuotientMk
        (isExtensionClosed_finiteModules (pathAlgebra k (Kronecker A)))
        (isExtensionClosed_finiteModules (pathAlgebra k (Kronecker A)))
        (isEulerAdmissibleOn_isFG_pathAlgebra k (Kronecker A))) :=
  ⟨extEulerLeftNumericalQuotientMk_bijective_pathAlgebra k (Kronecker A),
    extEulerRightNumericalQuotientMk_bijective_pathAlgebra k (Kronecker A)⟩

end TauCeti.Examples.RepresentationTheory.A2Numerical
