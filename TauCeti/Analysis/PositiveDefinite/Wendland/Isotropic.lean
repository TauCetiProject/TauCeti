/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
public import TauCeti.Analysis.PositiveDefinite.Wendland.Basic
import TauCeti.Analysis.PositiveDefinite.Isotropic.Triangular

/-!
# The truncated power of exponent one as an isotropic correlation

The truncated power `(1 - t)₊`, `TauCeti.wendlandTruncatedPower 1`, agrees on `[0, ∞)` with the
triangular function `t ↦ (1 - |t|)₊`. So it lies in the isotropic class
`Φ_d = TauCeti.isotropicClass d` exactly for `d ≤ 1`, by
`TauCeti.triangular_mem_isotropicClass_iff`.

## Main statements

* `TauCeti.wendlandTruncatedPower_one_mem_isotropicClass_iff`: `(1 - t)₊` lies in `Φ_d` if and only
  if `d ≤ 1`.
-/

public section

open Set

namespace TauCeti

/-- The truncated power `t ↦ (1 - t)₊` of exponent `1` lies in `Φ_d` if and only if `d ≤ 1`. -/
theorem wendlandTruncatedPower_one_mem_isotropicClass_iff {d : ℕ} :
    wendlandTruncatedPower 1 ∈ isotropicClass d ↔ d ≤ 1 := by
  rw [← triangular_mem_isotropicClass_iff one_pos]
  refine mem_isotropicClass_congr fun t ht ↦ ?_
  simp [wendlandTruncatedPower_def, abs_of_nonneg (mem_Ici.1 ht)]

end TauCeti
