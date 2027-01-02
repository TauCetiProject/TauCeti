/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# `C¹` convergence of functions of one variable

For functions of a variable in the field `𝕜` itself, `C¹` convergence at a point, in the sense of
`TauCeti.TendstoContDiffAt`, is the continuous convergence of the values and of the derivatives
`deriv` (`TauCeti.tendstoContDiffAt_one_iff_deriv`).
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : ι → 𝕜 → F} {f₀ : 𝕜 → F} {l : Filter ι} {x₀ : 𝕜}

/-- For functions of one variable, `f i → f₀` in `C¹` at `x₀` if and only if `f i x → f₀ x₀` and
`deriv (f i) x → deriv f₀ x₀` as `i` runs along `l` and `x → x₀` jointly. -/
theorem tendstoContDiffAt_one_iff_deriv :
    TendstoContDiffAt 𝕜 1 f f₀ l x₀ ↔
      Tendsto (fun p : ι × 𝕜 => f p.1 p.2) (l ×ˢ 𝓝 x₀) (𝓝 (f₀ x₀)) ∧
        Tendsto (fun p : ι × 𝕜 => deriv (f p.1) p.2) (l ×ˢ 𝓝 x₀) (𝓝 (deriv f₀ x₀)) := by
  let L := ContinuousLinearMap.toSpanSingletonLIE 𝕜 F
  have hL (g : 𝕜 → F) (y : 𝕜) : L (deriv g y) = fderiv 𝕜 g y := toSpanSingleton_deriv
  refine ⟨fun h => ⟨h.tendsto, ?_⟩, fun ⟨h₀, h₁⟩ => tendstoContDiffAt_iff.2 fun k hk => ?_⟩
  · refine (L.toHomeomorph.isEmbedding.tendsto_nhds_iff).2 ?_
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_toHomeomorph, hL]
      using h.tendsto_fderiv le_rfl
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have : k ≤ 1 := by exact_mod_cast hk
      omega
    · exact (tendstoContDiffAt_zero_iff.2 h₀).tendsto_iteratedFDeriv le_rfl
    · refine ((continuousMultilinearCurryFin1 𝕜 𝕜 F).toHomeomorph.isEmbedding.tendsto_nhds_iff).2 ?_
      simpa only [Function.comp_def, LinearIsometryEquiv.coe_toHomeomorph,
        continuousMultilinearCurryFin1_iteratedFDeriv_one, hL] using
        (L.continuous.tendsto _).comp h₁

end TauCeti
