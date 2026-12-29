/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Fredholm.ConstantNullity

/-!
# The nullity of a constrained Fredholm operator along a line

Let `D : E → F` be a Fredholm operator between Banach spaces and `L : E → G` a continuous linear map
to a finite-dimensional space, the constraints. The extended operator `(D, L) : E → F × G` of
`TauCeti.Analysis.Fredholm.Constraint` is Fredholm. If an operator `P` sends some `ξ` in its kernel
to a vector with `(P ξ, 0)` outside its range, then for all small `t ≠ 0` the kernel of
`(D + t P, L)` has smaller dimension than that of `(D, L)`
(`ContinuousLinearMap.IsFredholm.eventually_finrank_ker_prod_add_smul_lt`). This is
`ContinuousLinearMap.IsFredholm.eventually_finrank_ker_add_smul_lt` for perturbations that leave the
constraints fixed; `G` is only a topological vector space here, not a normed space.
-/

public section

open Filter Module Topology

namespace ContinuousLinearMap

/-- **The nullity of a constrained operator drops off the range.** Let `D` be Fredholm, `L` a
continuous linear map to a finite-dimensional space, and `ξ` a vector with `D ξ = 0` and `L ξ = 0`.
If `(P ξ, 0)` is not in the range of `(D, L)`, then for `t ≠ 0` close to `0` the kernel of
`(D + t P, L)` has smaller dimension than that of `(D, L)`. -/
theorem IsFredholm.eventually_finrank_ker_prod_add_smul_lt {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G] {D P : E →L[𝕜] F} {L : E →L[𝕜] G}
    (hD : D.IsFredholm) {ξ : E} (hξ : D ξ = 0) (hL : L ξ = 0)
    (hP : (P ξ, (0 : G)) ∉ (D.prod L).range) :
    ∀ᶠ t in 𝓝[≠] (0 : 𝕜), finrank 𝕜 ((D + t • P).prod L).ker < finrank 𝕜 (D.prod L).ker := by
  -- Read the constraint in coordinates, so that the target is a Banach space.
  let e : G ≃L[𝕜] (Fin (finrank 𝕜 G) → 𝕜) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L' : E →L[𝕜] (Fin (finrank 𝕜 G) → 𝕜) := (e : G →L[𝕜] (Fin (finrank 𝕜 G) → 𝕜)).comp L
  have hker (S : E →L[𝕜] F) : (S.prod L').ker = (S.prod L).ker := by
    ext u
    simp [L']
  have hF : (D.prod L').IsFredholm := isFredholm_prod_iff.2 hD
  have hdrop := hF.eventually_finrank_ker_add_smul_lt (ξ := ξ) (P := P.prod 0)
    (by simp [L', hξ, hL]) (by
      rintro ⟨u, hu⟩
      refine hP ⟨u, ?_⟩
      simpa [L', Prod.ext_iff] using hu)
  filter_upwards [hdrop] with t ht
  have hadd : (D + t • P).prod L' = D.prod L' + t • P.prod 0 := by
    ext u : 1
    simp
  rwa [← hker, ← hker, hadd]

end ContinuousLinearMap
