/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp

/-!
# Continuity of currying in the weak Whitney topology

A perturbation of a jointly differentiable family induces a perturbation of the continuous
map into the space of slices. This lets one impose an open condition on the slices uniformly
over a compact parameter set, by pulling back a compact-open test.
-/

public section

open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [LocallyCompactSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J n N]

/-- Currying is continuous from the weak Whitney topology on maps out of `P × M` to the
compact-open topology on continuous families of maps out of `M` with the weak Whitney topology. -/
theorem continuous_manifoldWeakWhitneyCurry :
    Continuous (manifoldWeakWhitneyCurry :
      C^n⟮I'.prod I, P × M; J, N⟯ → C(P, C^n⟮I, M; J, N⟯)) := by
  -- Currying the identity gives the continuous family of inclusions of the slices.
  let ι := manifoldWeakWhitneyCurry (id : C^n⟮I'.prod I, P × M; I'.prod I, P × M⟯)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (continuous_comp_manifoldWeakWhitney.comp
    (continuous_fst.prodMk (ι.continuous.comp continuous_snd))).congr ?_
  rintro ⟨f, p⟩
  ext x
  simp only [Function.comp_apply, comp_apply, ι, Function.uncurry_apply_pair,
    manifoldWeakWhitneyCurry_apply, id_apply]

end ContMDiffMap
