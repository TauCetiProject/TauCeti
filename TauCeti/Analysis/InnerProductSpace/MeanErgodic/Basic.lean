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
# Mean ergodic theorems for a contraction

For a continuous linear map `T` of norm at most `1` on a Hilbert space and a scalar `c` of modulus
`1`, the twisted averages `N⁻¹ ∑_{n < N} c⁻ⁿ Tⁿ x` converge to the orthogonal projection of `x`
onto the eigenspace `ker (T - c)`
(`ContinuousLinearMap.tendsto_twistedAverage_starProjection_eigenspace`). This is Mathlib's von
Neumann mean ergodic theorem `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`
applied to the contraction `c⁻¹ T`, whose fixed points are the eigenvectors of `T` for `c`.

Subtracting the mean ergodic theorem from the identity, the Cesàro means
`N⁻¹ ∑_{k < N} (1 - T ^ k)` of a contraction `T` converge strongly to the orthogonal projection onto
the orthogonal complement of the fixed vectors of `T`
(`ContinuousLinearMap.tendsto_cesaro_one_sub_pow`), and they have norm at most `2`
(`ContinuousLinearMap.norm_cesaro_one_sub_pow_le`).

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

omit [InnerProductSpace 𝕜 E] [CompleteSpace E] in
/-- For a contraction `T`, the Cesàro means `N⁻¹ ∑_{k < N} (1 - T ^ k)` have norm at most `2`. -/
theorem norm_cesaro_one_sub_pow_le [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (N : ℕ) :
    ‖(N : 𝕜)⁻¹ • ∑ k ∈ range N, (1 - T ^ k)‖ ≤ 2 := by
  have hk : ∀ k, ‖1 - T ^ k‖ ≤ 2 := fun k ↦ by
    have h1 : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := norm_id_le
    have h2 : ‖T ^ k‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using h1
      · exact (norm_pow_le' T hk).trans (pow_le_one₀ (norm_nonneg _) hT)
    linarith [norm_sub_le (1 : E →L[𝕜] E) (T ^ k)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hN)]
  refine (norm_sum_le _ _).trans ?_
  simpa [mul_comm] using sum_le_sum fun k (_ : k ∈ range N) ↦ hk k

/-- For a contraction `T`, the Cesàro means `N⁻¹ ∑_{k < N} (1 - T ^ k)` converge strongly to the
orthogonal projection onto the orthogonal complement of the fixed vectors of `T`. This is the mean
ergodic theorem `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` subtracted
from the identity. -/
theorem tendsto_cesaro_one_sub_pow (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (x : E) :
    Tendsto (fun N : ℕ ↦ ((N : 𝕜)⁻¹ • ∑ k ∈ range N, (1 - T ^ k)) x) atTop
      (𝓝 ((T.eqLocus (1 : E →L[𝕜] E))ᗮ.starProjection x)) := by
  have hlim := tendsto_const_nhds (x := x) |>.sub
    (T.tendsto_birkhoffAverage_orthogonalProjection hT x)
  rw [Submodule.coe_orthogonalProjectionOnto_apply] at hlim
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : 𝕜) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsum : ∑ k ∈ range N, (1 - T ^ k) = (N : 𝕜) • 1 - ∑ k ∈ range N, T ^ k := by
    rw [sum_sub_distrib, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hN', one_smul]
  simp [birkhoffAverage, birkhoffSum, ← pow_apply_eq_iterate]

end ContinuousLinearMap
