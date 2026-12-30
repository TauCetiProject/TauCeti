/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Limits of covectors pulled back along a map

For a `C¹` map `f : M → N`, the covector `η ∘ D f(x)` at `x` depends continuously on the point `x`
and on the covector `η` at `f x`. `TauCeti.CotangentBundle.continuousAt_mk_comp_mfderiv` says so for
continuous families over a topological space of parameters. This file gives the version for limits
along an arbitrary filter, `TauCeti.CotangentBundle.tendsto_mk_comp_mfderiv`, where only the limit
of the family, and no value at a limiting parameter, is available.
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace TauCeti.CotangentBundle

variable {𝕜 E H M E' H' N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- **Pulling converging covectors back along a `C¹` map.** Let `x i → x₀` and let `η i` be
covectors at `f (x i)` converging to a covector `η₀` at `f x₀`. If `f` is `C¹` at `x₀`, then
`η i ∘ D f(x i)` converges to `η₀ ∘ D f(x₀)` in the cotangent bundle. -/
theorem tendsto_mk_comp_mfderiv {ι : Type*} {l : Filter ι} {f : M → N} {x : ι → M} {x₀ : M}
    {η : ∀ i, TangentSpace J (f (x i)) →L[𝕜] 𝕜} {η₀ : TangentSpace J (f x₀) →L[𝕜] 𝕜}
    (hf : ContMDiffAt I J 1 f x₀) (hx : Tendsto x l (𝓝 x₀))
    (hη : Tendsto (fun i ↦ (TotalSpace.mk (f (x i)) (η i) : CotangentBundle J N)) l
      (𝓝 (TotalSpace.mk (f x₀) η₀))) :
    Tendsto (fun i ↦ (TotalSpace.mk (x i) (η i ∘L mfderiv I J f (x i)) : CotangentBundle I M)) l
      (𝓝 (TotalSpace.mk x₀ (η₀ ∘L mfderiv I J f x₀))) := by
  -- Apply the continuity statement over the space of pairs `(x, η)` with `η` a covector at `f x`.
  let S := {z : M × CotangentBundle J N // z.2.proj = f z.1}
  have hlim : Tendsto (fun i ↦ (⟨(x i, TotalSpace.mk (f (x i)) (η i)), rfl⟩ : S)) l
      (𝓝 ⟨(x₀, TotalSpace.mk (f x₀) η₀), rfl⟩) :=
    tendsto_subtype_rng.2 (hx.prodMk_nhds hη)
  exact (continuousAt_mk_comp_mfderiv (Ψ := fun z : S ↦ z.val.2) (g := fun z : S ↦ z.val.1)
    (z₀ := ⟨(x₀, TotalSpace.mk (f x₀) η₀), rfl⟩) (fun z ↦ z.property)
    (continuous_snd.comp continuous_subtypeVal).continuousAt
    (continuous_fst.comp continuous_subtypeVal).continuousAt hf).tendsto.comp hlim

end TauCeti.CotangentBundle
