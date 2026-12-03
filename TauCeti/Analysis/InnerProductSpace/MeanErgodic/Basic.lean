/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Twisted mean ergodic theorem for a contraction

For a continuous linear map `T` of norm at most `1` on a Hilbert space and a scalar `c` of modulus
`1`, the twisted averages `N⁻¹ ∑_{n < N} c⁻ⁿ Tⁿ x` converge to the orthogonal projection of `x`
onto the eigenspace `ker (T - c)`
(`ContinuousLinearMap.tendsto_twistedAverage_starProjection_eigenspace`). This is Mathlib's von
Neumann mean ergodic theorem `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`
applied to the contraction `c⁻¹ T`, whose fixed points are the eigenvectors of `T` for `c`.

## References

* J. von Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Natl. Acad. Sci. USA 18 (1932),
  70–82.
-/

public section

open Filter Finset Module.End
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Twisted mean ergodic theorem** for a contraction. For a continuous linear map `T` of norm at
most `1` on a Hilbert space and a scalar `c` of modulus `1`, the twisted averages
`N⁻¹ ∑_{n < N} c⁻ⁿ Tⁿ x` converge to the orthogonal projection of `x` onto the eigenspace of `T`
for `c`. -/
theorem tendsto_twistedAverage_starProjection_eigenspace (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) {c : 𝕜}
    (hc : ‖c‖ = 1) (x : E) :
    Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, c⁻¹ ^ n • (T ^ n) x) atTop
      (𝓝 ((eigenspace (T : E →ₗ[𝕜] E) c).starProjection x)) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  -- The fixed points of the contraction `c⁻¹ T` are the eigenvectors of `T` for `c`.
  have hS : ‖c⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul, norm_inv, hc, inv_one, one_mul]
    exact hT
  have hK : (c⁻¹ • T).eqLocus (1 : E →L[𝕜] E) = eigenspace (T : E →ₗ[𝕜] E) c := by
    ext y
    rw [LinearMap.mem_eqLocus, mem_eigenspace_iff]
    simp [inv_smul_eq_iff₀ hc0]
  have h := (c⁻¹ • T).tendsto_birkhoffAverage_orthogonalProjection hS x
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_congr hK] at h
  refine h.congr fun N ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, _root_.id, ← pow_apply_eq_iterate, smul_pow, smul_apply]

end ContinuousLinearMap
