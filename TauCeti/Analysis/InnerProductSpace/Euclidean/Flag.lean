/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.Flag

/-!
# The standard flag of Euclidean space

The members of the flag of the standard basis `EuclideanSpace.basisFun (Fin n) 𝕜` are the spans of
the first coordinate vectors (`EuclideanSpace.basisFun_flag_eq_span_single_castLE`). This translates
between statements about spans of coordinate vectors and the general theory of basis flags.
-/

public section

namespace EuclideanSpace

/-- The `j`-th member of the standard flag of `EuclideanSpace 𝕜 (Fin n)` is the span of the first
`j` coordinate vectors. -/
theorem basisFun_flag_eq_span_single_castLE {𝕜 : Type*} [RCLike 𝕜] {n j : ℕ} (hj : j ≤ n) :
    (basisFun (Fin n) 𝕜).toBasis.flag ⟨j, Nat.lt_succ_of_le hj⟩ =
      Submodule.span 𝕜 (Set.range fun i : Fin j ↦ single (Fin.castLE hj i) (1 : 𝕜)) := by
  simp [Module.Basis.flag_eq_span_range_castLE _ hj]

end EuclideanSpace
