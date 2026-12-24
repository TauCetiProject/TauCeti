/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Uncurry
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap

/-!
# Joint smoothness from partial derivatives

On an open product, if the scalar and Fréchet partial derivatives of a family are jointly
`C^n`, then the family is jointly `C^(n+1)`. This applies over real or complex normed fields
and includes `n = ∞`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

/-- Two jointly `C^n` partial derivatives give one more order of joint regularity. -/
theorem IsOpen.contDiffOn_uncurry_succ_of_hasDerivAt_of_hasFDerivAt
    {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {J : Set 𝕜} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) {n : ℕ∞}
    {g g' : 𝕜 → E → G} {Dg : 𝕜 → E → E →L[𝕜] G}
    (htime : ∀ t ∈ J, ∀ x ∈ U, HasDerivAt (g · x) (g' t x) t)
    (hspace : ∀ t ∈ J, ∀ x ∈ U, HasFDerivAt (g t) (Dg t x) x)
    (hg' : ContDiffOn 𝕜 n (uncurry g') (J ×ˢ U))
    (hDg : ContDiffOn 𝕜 n (uncurry Dg) (J ×ˢ U)) :
    ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) (uncurry g) (J ×ˢ U) := by
  have hW := hJ.prod hU
  have hfull (p : 𝕜 × E) (hp : p ∈ J ×ˢ U) :
      HasFDerivAt (uncurry g)
        ((ContinuousLinearMap.toSpanSingleton 𝕜 (g' p.1 p.2)).coprod (Dg p.1 p.2)) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply TauCeti.hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt
      (U := g) (g := g') (DU := Dg)
    · filter_upwards [hW.mem_nhds hp] with z hz
      exact htime z.1 hz.1 z.2 hz.2
    · filter_upwards [hW.mem_nhds hp] with z hz
      exact hspace z.1 hz.1 z.2 hz.2
    · exact hg'.continuousOn.continuousAt (hW.mem_nhds hp)
    · exact hDg.continuousOn.continuousAt (hW.mem_nhds hp)
  have hspan : ContDiff 𝕜 n (ContinuousLinearMap.toSpanSingletonLIE 𝕜 G) :=
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 G).contDiff
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hW.uniqueDiffOn]
  exact ⟨by simp, _, (hspan.comp_contDiffOn hg').continuousLinearMapCoprod hDg,
    fun p hp ↦ (hfull p hp).hasFDerivWithinAt⟩
