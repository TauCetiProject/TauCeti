/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap

/-!
# Joint smoothness from partial derivatives

On an open product, if both partial derivatives of a function of two variables in normed spaces are
jointly `C^n`, then the function is jointly `C^(n+1)`
(`IsOpen.contDiffOn_uncurry_succ_of_hasFDerivAt`). When one variable is a scalar, its partial
derivative can be given as a vector
(`IsOpen.contDiffOn_uncurry_succ_of_hasDerivAt_of_hasFDerivAt`). This applies over real or complex
normed fields and includes `n = ∞`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

/-- **Joint regularity from two Fréchet partial derivatives.** If both partial derivatives of a
function of two variables in normed spaces are jointly `C^n` on an open product, then the function
is jointly `C^(n+1)` there. -/
theorem IsOpen.contDiffOn_uncurry_succ_of_hasFDerivAt
    {𝕜 E₁ E₂ G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : Set E₁} {U : Set E₂} (hS : IsOpen S) (hU : IsOpen U) {n : ℕ∞}
    {g : E₁ → E₂ → G} {D₁ : E₁ → E₂ → E₁ →L[𝕜] G} {D₂ : E₁ → E₂ → E₂ →L[𝕜] G}
    (h₁ : ∀ p ∈ S, ∀ x ∈ U, HasFDerivAt (g · x) (D₁ p x) p)
    (h₂ : ∀ p ∈ S, ∀ x ∈ U, HasFDerivAt (g p) (D₂ p x) x)
    (hD₁ : ContDiffOn 𝕜 n (uncurry D₁) (S ×ˢ U))
    (hD₂ : ContDiffOn 𝕜 n (uncurry D₂) (S ×ˢ U)) :
    ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) (uncurry g) (S ×ˢ U) := by
  have hW := hS.prod hU
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hW.uniqueDiffOn]
  refine ⟨by simp, _, hD₁.continuousLinearMapCoprod hD₂, fun p hp ↦ ?_⟩
  exact (hasStrictFDerivAt_uncurry_coprod (f₁ := D₁) (f₂ := D₂)
    ((hW.eventually_mem hp).mono fun z hz ↦ h₁ z.1 hz.1 z.2 hz.2)
    ((hW.eventually_mem hp).mono fun z hz ↦ h₂ z.1 hz.1 z.2 hz.2)
    (hD₁.continuousOn.continuousAt (hW.mem_nhds hp))
    (hD₂.continuousOn.continuousAt (hW.mem_nhds hp))).hasFDerivAt.hasFDerivWithinAt

/-- Two jointly `C^n` partial derivatives, one of them in a scalar variable, give one more order of
joint regularity. -/
theorem IsOpen.contDiffOn_uncurry_succ_of_hasDerivAt_of_hasFDerivAt
    {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {J : Set 𝕜} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) {n : ℕ∞}
    {g g' : 𝕜 → E → G} {Dg : 𝕜 → E → E →L[𝕜] G}
    (htime : ∀ t ∈ J, ∀ x ∈ U, HasDerivAt (g · x) (g' t x) t)
    (hspace : ∀ t ∈ J, ∀ x ∈ U, HasFDerivAt (g t) (Dg t x) x)
    (hg' : ContDiffOn 𝕜 n (uncurry g') (J ×ˢ U))
    (hDg : ContDiffOn 𝕜 n (uncurry Dg) (J ×ˢ U)) :
    ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) (uncurry g) (J ×ˢ U) :=
  hJ.contDiffOn_uncurry_succ_of_hasFDerivAt hU
    (D₁ := fun t x ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (g' t x))
    (fun t ht x hx ↦ (htime t ht x hx).hasFDerivAt) hspace
    ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 G).contDiff.comp_contDiffOn hg') hDg
