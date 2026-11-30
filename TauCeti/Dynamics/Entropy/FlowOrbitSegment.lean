/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Dynamics.Entropy.Equicontinuous

/-!
# Zero entropy on flow orbit segments

On a compact uniform space, the time-`r` maps of a flow converge uniformly to the time-`s` map
as `r → s` (`Flow.tendstoUniformly_nhds`). Covering a compact set `K` of phases by finitely many
such neighbourhoods bounds, for each time map `g t` and each entourage, the minimal dynamical
cover sizes of the orbit segment `(g · x) '' K` independently of the horizon
(`Flow.exists_coverMincard_image_le`). Hence every nonempty compact orbit segment has zero
topological entropy under every time map (`Flow.coverEntropy_image_eq_zero`).

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331,
  Example 1.6.
-/

public section

open Dynamics Filter Set Topology
open scoped Uniformity

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [UniformSpace X] [CompactSpace X]

/-- On a compact uniform space, the time-`r` maps of a flow converge uniformly to the time-`s`
map as `r → s`. -/
theorem tendstoUniformly_nhds [AddZero τ] (g : Flow τ X) (s : τ) :
    TendstoUniformly (fun r ↦ g r) (g s) (𝓝 s) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.1
    ((ContinuousMap.curry ⟨_, g.cont'⟩).continuous.tendsto s)

variable [AddCommMonoid τ] (g : Flow τ X)

/-- For each time map `g t` and each entourage, the minimal dynamical cover sizes of the orbit
segment of `x` over a compact set of phases are bounded independently of the horizon. -/
theorem exists_coverMincard_image_le {K : Set τ} (hK : IsCompact K) (x : X) (t : τ)
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ C : ℕ, ∀ n, coverMincard (g t) ((g · x) '' K) U n ≤ C := by
  classical
  obtain ⟨s, -, hKs⟩ := hK.elim_nhds_subcover (fun v ↦ {u | ∀ z, (g u z, g v z) ∈ U})
    fun v _ ↦ g.tendstoUniformly_nhds v _ (symm_le_uniformity hU)
  refine ⟨(s.image (g · x)).card, fun n ↦ IsDynCoverOf.coverMincard_le_card ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.1 (hKs hu)
  refine ⟨g v x, Finset.mem_image_of_mem _ hv, mem_dynEntourage.2 fun k _ ↦ ?_⟩
  have hc (w : τ) : (g t)^[k] (g w x) = g w ((g t)^[k] x) :=
    Function.Commute.iterate_left (fun y ↦ g.apply_comm t w y) k x
  simpa only [hc] using huv ((g t)^[k] x)

/-- A nonempty compact orbit segment has zero topological entropy under every time map. -/
theorem coverEntropy_image_eq_zero {K : Set τ} (hK : IsCompact K) (hne : K.Nonempty) (x : X)
    (t : τ) : coverEntropy (g t) ((g · x) '' K) = 0 :=
  TauCeti.coverEntropy_eq_zero_of_forall_exists_coverMincard_le
    (fun _ hU ↦ g.exists_coverMincard_image_le hK x t hU) (hne.image _)

end Flow
