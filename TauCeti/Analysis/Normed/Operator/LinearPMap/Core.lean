/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Core
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Norm equality on a core of a partial linear map

If two partial linear maps have equal action norms on a core of the first,
closedness of the second and completeness of its target extend this norm equality
to the whole original domain of the first. In particular, the second admits every
vector in that domain. The target spaces may differ, and neither the source nor
the first target needs to be complete.

The relative-bound extension theorem in the relative-core module gives admission
of the original domain; equality of action norms then follows along a core sequence.
-/

public section

namespace LinearPMap

open Filter Topology

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- If the action norms of `A` and `B` agree on a core of `A` contained in `B.domain`,
then closedness of `B` and completeness of its target admit every vector in `A.domain`
to `B.domain`, with the same action norm. -/
theorem HasCore.exists_mem_domain_norm_eq {A : E →ₗ.[R] F} {B : E →ₗ.[R] G}
    {D : Submodule R E} (hD : A.HasCore D) (hBD : D ≤ B.domain) (hB : B.IsClosed)
    (hnorm : ∀ (u : A.domain) (hu : (u : E) ∈ D),
      ‖B ⟨u, hBD hu⟩‖ = ‖A u‖) (x : A.domain) :
    ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  have hBA : B.IsRelativelyBounded A 0 1 :=
    hD.isRelativelyBounded_of_le hBD hB (fun u hu ↦ by
      simpa only [zero_mul, one_mul, zero_add] using (hnorm u hu).le)
  obtain ⟨z, hzD, hfst, hsnd⟩ := hD.exists_seq_tendsto x
  let w (n : ℕ) : B.domain := ⟨z n, hBA.domain_le (z n).property⟩
  have hy := hBA.tendsto_apply hfst hsnd
  have hnorm_lim : Tendsto (fun n ↦ ‖B (w n)‖) atTop (𝓝 ‖A x‖) :=
    hsnd.norm.congr fun n ↦ (hnorm (z n) (hzD n)).symm
  exact ⟨hBA.domain_le x.property, tendsto_nhds_unique hy.norm hnorm_lim⟩

end LinearPMap
