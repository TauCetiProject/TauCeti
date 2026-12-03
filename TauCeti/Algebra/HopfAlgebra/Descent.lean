/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Descent
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Pullback of Hopf subalgebras under scalar extension

Let `K` be a field and `L` a commutative `K`-algebra. If `D` is a Hopf subalgebra of
`L ⊗[K] H`, its inverse image under `h ↦ 1 ⊗ h` is a Hopf subalgebra of `H`. This does not
require that `D` descend to `K`.

If `L` is a field and `D` is finite-dimensional over `L`, its pullback is finite-dimensional over
`K`, by `Submodule.finite_comap_mk_one` in `TauCeti.LinearAlgebra.TensorProduct.Finiteness`. This
allows finite quotients and their coefficient functions to be found over `K` after first
constructing them over a larger field.
-/

public section

open TensorProduct
open scoped TensorProduct

namespace Subalgebra.IsHopfSubalgebra

variable {K L H : Type*} [Field K] [CommRing L] [Algebra K L] [Ring H] [HopfAlgebra K H]
  {D : Subalgebra L (L ⊗[K] H)}

/-- The inverse image of a Hopf subalgebra under scalar extension to a commutative algebra is a Hopf
subalgebra, even when the given subalgebra does not itself descend. -/
theorem comap_includeRight (hD : D.IsHopfSubalgebra) :
    ((D.restrictScalars K).comap
      (Algebra.TensorProduct.includeRight : H →ₐ[K] L ⊗[K] H)).IsHopfSubalgebra where
  comul_mem x hx := by
    rw [Subalgebra.toSubmodule_comap_includeRight]
    apply Submodule.tensor_mem_range_comap_of_baseChange D.toSubmodule D.toSubmodule
    rw [← TauCeti.Coalgebra.baseChange_comul_tmul]
    exact hD.comul_mem hx
  antipode_mem x hx := by
    have h := hD.antipode_mem (x := (1 : L) ⊗ₜ[K] x) hx
    simpa only [Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
      Algebra.TensorProduct.includeRight_apply, TensorProduct.antipode_def,
      TensorProduct.AlgebraTensorModule.map_tmul, HopfAlgebra.antipode_one] using h

end Subalgebra.IsHopfSubalgebra
