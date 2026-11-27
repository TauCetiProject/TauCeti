/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.StableManifold
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Transverse trajectory spaces between critical submanifolds of a Morse–Bott function

Let `X` be a pseudo-gradient field adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold `M` of dimension `n`,
and let `C` and `D` be pieces of the critical set: sets of critical points on single levels `c`
and `d` of `f`, each containing every critical point near each of its points, such as two
critical submanifolds. The trajectories of `X` from `C` to `D` are the points of

`W^u(C) ∩ W^s(D) = (⋃ p ∈ C, W^u(p)) ∩ ⋃ q ∈ D, W^s(q)`.

The unstable and stable manifolds `W^u(C)` and `W^s(D)` are flattened by slice charts
(`TauCeti.Geometry.Manifold.Morse.Bott.StableManifold`), of dimensions `n - λ⁻_p` and `n - λ_q`
at points of `W^u(p)` and `W^s(q)`, where `λ_q` is the Morse index of `f` at `q` and `λ⁻_p` that
of `-f` at `p`. Their transversality is a hypothesis on the Morse–Bott data, asked of the two
manifolds at each point of `W^u(C) ∩ W^s(D)`: their tangent spaces span the tangent space of `M`.
This file proves its consequences; the declarations named below are in the namespace
`TauCeti.IsBottAdaptedPseudoGradient`.

* **Trajectories.** Near a point where the two manifolds meet transversally, a chart of the maximal
  atlas flattens `W^u(C) ∩ W^s(D)` onto the intersection of their tangent spaces
  (`exists_biUnion_unstableSet_inter_biUnion_stableSet_chart`), of dimension `n - λ⁻_p - λ_q`.
  If they meet transversally everywhere and the indices are constant on `C` and `D`, then
  `W^u(C) ∩ W^s(D)` is an embedded submanifold of `M`.
* **Level crossings.** If `C` and `D` are disjoint, no point of `W^u(C) ∩ W^s(D)` is critical, so
  `f` strictly decreases along each trajectory, which crosses every level strictly between `d` and
  `c` exactly once (`existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`).
  The level slice `W^u(C) ∩ W^s(D) ∩ {f = e}` thus contains one point of each unparametrized
  trajectory.
* **Level slices.** For smooth `f` and disjoint `C` and `D`, the level `{f = e}` cuts
  `W^u(C) ∩ W^s(D)` transversally, since the velocity `X y` is tangent to it and `df_y (X y) < 0`.
  So the level slice is flattened by a chart onto a space of dimension `n - λ⁻_p - λ_q - 1`, and
  under transversality and constant indices it is an embedded submanifold of that dimension.

For critical submanifolds the dimension is the one of Morse–Bott homology. At a point `p` of a
Morse–Bott critical submanifold `C`, the indices of `f` and `-f` and the dimension of `C` add up to
`n` (`IsNondegenerateCriticalSubmanifold.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank`
in the namespace `TauCeti.SmoothEmbedding`), so the level slice of the trajectories from `C` to `D`
has dimension `λ_C - λ_D + dim C - 1`
(`finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add_eq_add`).
For isolated critical points this is the dimension `ind p - ind q - 1` of the Morse trajectory
spaces of `TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`.

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex`,
  `finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg`: the dimensions of
  the tangent spaces of `W^s(D)` and `W^u(C)`.
* `exists_biUnion_unstableSet_inter_biUnion_stableSet_chart`,
  `span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet` and
  `finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_add`: a transverse
  intersection is flattened onto the intersection of the tangent spaces, of dimension
  `n - λ⁻_p - λ_q`.
* `exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet`: the space of
  parametrized trajectories from `C` to `D` is an embedded submanifold.
* `strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet` and
  `existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`: `f` strictly decreases
  along each trajectory, which crosses each intermediate level once.
* `span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`,
  `finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`,
  `exists_isSliceChart_inter_level_of_isInvariant` and
  `span_mtangentConeAt_inter_level_of_isInvariant`: a level cuts a flow-invariant set transversally
  at a noncritical point, in a slice flattened by a chart and of one dimension less. These give the
  level slices below, and those of `TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`.
* `exists_biUnion_unstableSet_inter_biUnion_stableSet_level_chart`,
  `span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level` and
  `finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add`: the level
  slice is flattened by a chart, with tangent space of dimension `n - λ⁻_p - λ_q - 1`.
* `exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet_level`: the level
  slice is an embedded submanifold.
* `finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add_eq_add`:
  for a Morse–Bott critical submanifold `C`, the level slice has dimension
  `λ_C - λ_D + dim C - 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (trajectory spaces between critical submanifolds
  and their dimension).
* D. M. Austin and P. J. Braam, *Morse–Bott theory and equivariant cohomology*, in *The Floer
  memorial volume*, Progr. Math. 133, Birkhäuser, 1995, Section 3 (transversality of unstable and
  stable manifolds of critical submanifolds).
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5
  (Morse–Bott functions).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {S C D : Set M} {c d e : ℝ} {p q y : M}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)
include hX

/-! ### Tangent spaces of the unstable and stable manifolds -/

section TangentSpaces

/-- The tangent space of the stable manifold `⋃ p ∈ S, W^s(p)` of a piece `S` of the critical set,
at a point of `W^s(p)`, has dimension `n - λ`, where `λ` is the Morse index of `f` at `p`. -/
theorem finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex
    (hc : ∀ p ∈ S, f p = c)
    (hSo : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ S)
    (hp : p ∈ S) (hy : y ∈ hX.flow.stableSet p) :
    Module.finrank ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ S, hX.flow.stableSet p) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E := by
  obtain ⟨L, ψ, hL, hyψ, hψ, hs⟩ := hX.exists_isSliceChart_biUnion_stableSet hc hSo hp hy
  rwa [hs.finrank_span_mtangentConeAt (by simp) hψ L.isClosed_of_finiteDimensional hyψ
    (mem_iUnion₂.2 ⟨p, hp, hy⟩)]

/-- The tangent space of the unstable manifold `⋃ p ∈ S, W^u(p)` of a piece `S` of the critical
set, at a point of `W^u(p)`, has dimension `n - λ⁻`, where `λ⁻` is the Morse index of `-f` at
`p`. -/
theorem finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg
    (hc : ∀ p ∈ S, f p = c)
    (hSo : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ S)
    (hp : p ∈ S) (hy : y ∈ hX.flow.unstableSet p) :
    Module.finrank ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ S, hX.flow.unstableSet p) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) (-f) p = Module.finrank ℝ E := by
  obtain ⟨L, ψ, hL, hyψ, hψ, hs⟩ := hX.exists_isSliceChart_biUnion_unstableSet hc hSo hp hy
  rwa [hs.finrank_span_mtangentConeAt (by simp) hψ L.isClosed_of_finiteDimensional hyψ
    (mem_iUnion₂.2 ⟨p, hp, hy⟩)]

/-- The velocity `X y` of the trajectory through a point `y` of a set `T` invariant under the flow
is tangent to `T`, since the trajectory stays in `T`. This applies to `W^u(C) ∩ W^s(D)`. -/
theorem mem_mtangentConeAt_of_isInvariant {T : Set M} (hT : IsInvariant hX.flow T) (hy : y ∈ T) :
    X y ∈ mtangentConeAt 𝓘(ℝ, E) T y := by
  have h := ((hX.isMIntegralCurve_flow y).isMIntegralCurveAt 0).mem_mtangentConeAt (s := T)
    (Eventually.of_forall fun t ↦ hT t hy)
  rwa [Flow.map_zero_apply] at h

end TangentSpaces

/-! ### Transverse intersections -/

section Transverse

variable (hC : ∀ p ∈ C, f p = c)
  (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
  (hD : ∀ q ∈ D, f q = d)
  (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D)
include hC hCo hD hDo

/-- Under transversality at `y`, near `y` a chart of the maximal atlas flattens
`W^u(C) ∩ W^s(D)` onto the intersection of the tangent spaces of `W^u(C)` and `W^s(D)`, which is
the tangent space of `W^u(C) ∩ W^s(D)` at `y`. -/
private theorem transverse_inter
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤) :
    (∃ ψ : OpenPartialHomeomorph M E, y ∈ ψ.source ∧
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) :
            Submodule ℝ E) : Set E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) := by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  obtain ⟨L₁, ψ₁, -, hy₁, hψ₁, h₁⟩ := hX.exists_isSliceChart_biUnion_unstableSet hC hCo hp hyp
  obtain ⟨L₂, ψ₂, -, hy₂, hψ₂, h₂⟩ := hX.exists_isSliceChart_biUnion_stableSet hD hDo hq hyq
  exact ⟨exists_isSliceChart_inter_of_span_mtangentConeAt_sup_eq_top (by simp) hψ₁ hψ₂ h₁ h₂ hy₁
      hy₂ htr (.of_finiteDimensional _) (.of_finiteDimensional _) (.of_finiteDimensional _),
    span_mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top (by simp) hψ₁ hψ₂ h₁ h₂ hy₁
      hy₂ htr (.of_finiteDimensional _) (.of_finiteDimensional _) (.of_finiteDimensional _)⟩

/-- **Transverse unstable and stable manifolds meet in an embedded submanifold.** If `W^u(C)` and
`W^s(D)` meet transversally at `y`, then near `y` a chart of the maximal atlas flattens their
intersection, the set of points on trajectories from `C` to `D`, onto the intersection of their
tangent spaces. -/
theorem exists_biUnion_unstableSet_inter_biUnion_stableSet_chart
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤) :
    ∃ ψ : OpenPartialHomeomorph M E, y ∈ ψ.source ∧
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) :
            Submodule ℝ E) : Set E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :=
  (hX.transverse_inter hC hCo hD hDo hy htr).1

/-- **The tangent space of a transverse intersection.** If `W^u(C)` and `W^s(D)` meet transversally
at `y`, then the tangent space of `W^u(C) ∩ W^s(D)` at `y` is the intersection of their tangent
spaces. -/
theorem span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) :=
  (hX.transverse_inter hC hCo hD hDo hy htr).2

/-- **The dimension of a transverse intersection.** If `W^u(C)` and `W^s(D)` meet transversally at
a point `y` of `W^u(p) ∩ W^s(q)`, with `p ∈ C` and `q ∈ D`, then the tangent space of
`W^u(C) ∩ W^s(D)` at `y` has dimension `n - λ⁻_p - λ_q`, where `λ_q` is the Morse index of `f` at
`q` and `λ⁻_p` that of `-f` at `p`. -/
theorem finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_add
    (hp : p ∈ C) (hyp : y ∈ hX.flow.unstableSet p) (hq : q ∈ D) (hyq : y ∈ hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) (-f) p + manifoldMorseIndex 𝓘(ℝ, E) f q =
        Module.finrank ℝ E := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y))
  rw [htr, finrank_top, ← hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet
    hC hCo hD hDo ⟨mem_iUnion₂.2 ⟨p, hp, hyp⟩, mem_iUnion₂.2 ⟨q, hq, hyq⟩⟩ htr] at hdim
  have hu := hX.finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg hC hCo
    hp hyp
  have hs := hX.finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex hD hDo hq hyq
  omega

/-- **Transverse trajectory spaces are embedded submanifolds.** Let the Morse index of `-f` be `k`
on `C` and that of `f` be `l` on `D`. If `W^u(C)` and `W^s(D)` meet transversally at each of their
common points, then `W^u(C) ∩ W^s(D)`, the space of parametrized trajectories from `C` to `D`,
carries a smooth manifold structure modelled on any subspace `L` of dimension `n - k - l`, with its
subspace topology, for which the inclusion into `M` is a smooth embedding. -/
theorem exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet {k l : ℕ}
    (hk : ∀ p ∈ C, manifoldMorseIndex 𝓘(ℝ, E) (-f) p = k)
    (hl : ∀ q ∈ D, manifoldMorseIndex 𝓘(ℝ, E) f q = l)
    (htr : ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L + k + l = Module.finrank ℝ E) :
    ∃ cs : ChartedSpace L ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q),
      letI := cs
      IsManifold 𝓘(ℝ, L) ∞
          ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E) ∞
          (Subtype.val :
            ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) → M) := by
  refine exists_isSmoothEmbedding_of_finrankSubspaceCharts fun y hy ↦ ?_
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  obtain ⟨ψ, hyψ, hψ, hs⟩ :=
    hX.exists_biUnion_unstableSet_inter_biUnion_stableSet_chart hC hCo hD hDo hy (htr y hy)
  have hdim := hX.finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_add
    hC hCo hD hDo hp hyp hq hyq (htr y hy)
  rw [hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet hC hCo hD hDo hy
    (htr y hy), hk p hp, hl q hq] at hdim
  exact ⟨ψ, _, hyψ, fun z hz ↦ contMDiffAt_of_mem_maximalAtlas hψ hz,
    fun z hz ↦ contMDiffAt_symm_of_mem_maximalAtlas hψ hz, isSliceChart_iff.1 hs, by omega⟩

end Transverse

/-! ### Level crossings -/

section LevelCrossing

/-- **Trajectories between disjoint pieces avoid the critical points.** A point `y` on a trajectory
from a point of `C` to a point of `D`, with `C` and `D` disjoint, is not a critical point of `f`:
a critical point is a rest point of the flow, whose limits in both directions of time are itself.
-/
theorem mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := fun h0 ↦ by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  have hyp' := Flow.mem_unstableSet.1 hyp
  have hyq' := Flow.mem_stableSet.1 hyq
  simp only [hX.flow_apply_of_mfderiv_eq_zero h0, tendsto_const_nhds_iff] at hyp' hyq'
  exact hCD.ne_of_mem hp hq (hyp'.symm.trans hyq')

/-- **`f` strictly decreases along a trajectory between disjoint pieces.** -/
theorem strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    StrictAnti fun t ↦ f (hX.flow t y) :=
  hX.strictAnti_comp (hX.isMIntegralCurve_flow y) fun t ↦
    hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD
      (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D t hy)

/-- **A trajectory crosses each intermediate level exactly once.** Along a trajectory from a point
of `C`, on the level `c`, to a point of `D`, on the level `d`, the function `f` strictly decreases
from `c` to `d`, so it takes each value `e` with `d < e < c` at exactly one time. -/
theorem existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet
    (hC : ∀ p ∈ C, f p = c) (hD : ∀ q ∈ D, f q = d)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (hde : d < e) (hec : e < c) :
    ∃! t : ℝ, f (hX.flow t y) = e := by
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
  -- The two pieces lie on different levels, so they are disjoint.
  have hCD : Disjoint C D := disjoint_left.2 fun x hxC hxD ↦ by
    linarith [hC x hxC, hD x hxD]
  have hf := hX.mdifferentiable
  exact Flow.existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp (hX.flow.continuous continuous_id continuous_const))
    hf.continuous.continuousAt hf.continuous.continuousAt
    (hX.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy) ⟨hyp, hyq⟩
    ⟨(hD q hq).symm ▸ hde, (hC p hp).symm ▸ hec⟩

/-- **Levels are transverse to invariant sets away from the critical points.** At a point `y` of a
set `T` invariant under the flow where `f` is not critical, the tangent space of `T` and the kernel
of `df_y`, the tangent space of the level of `f` through `y`, span the tangent space of `M`: the
velocity `X y` is tangent to `T`, and `df_y (X y) < 0`. -/
theorem span_mtangentConeAt_sup_ker_eq_top_of_isInvariant {T : Set M}
    (hT : IsInvariant hX.flow T) (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊔ (mvfderiv 𝓘(ℝ, E) f y).ker = ⊤ := by
  have hmem := Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant hT hyT)
  exact top_unique ((LinearMap.span_singleton_sup_ker_eq_top _
    (hX.mvfderiv_apply_lt_zero y hy).ne).ge.trans
      (sup_le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) _))

/-- **A level cuts an invariant set in one dimension less.** At a point `y` of a set `T` invariant
under the flow where `f` is not critical, cutting the tangent space of `T` by the hyperplane
`ker df_y`, which misses the velocity `X y`, drops one dimension. -/
theorem finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant {T : Set M}
    (hT : IsInvariant hX.flow T) (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y)) :=
  LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero _
    (Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant hT hyT))
    (hX.mvfderiv_apply_lt_zero y hy).ne

/-- **Levels are transverse to trajectories between disjoint pieces.** At a point `y` of
`W^u(C) ∩ W^s(D)` with `C` and `D` disjoint, the tangent space of `W^u(C) ∩ W^s(D)` and the kernel
of `df_y`, the tangent space of the level of `f` through `y`, span the tangent space of `M`. -/
theorem span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_sup_ker_eq_top
    (hCD : Disjoint C D)
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) ⊔
      (mvfderiv 𝓘(ℝ, E) f y).ker = ⊤ :=
  hX.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D) hy
    (hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy)

end LevelCrossing

/-! ### Level slices of invariant sets -/

section InvariantLevelSlice

variable (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {T : Set M} (hT : IsInvariant hX.flow T)
  (hyT : y ∈ T) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) {ψ : OpenPartialHomeomorph M E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hyψ : y ∈ ψ.source)
  (hs : IsSliceChart ψ ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) : Submodule ℝ E) : Set E) T)
include hfs hT hyT hy hψ hyψ hs

/-- Let `f` be smooth and `T` a set invariant under the flow, flattened onto its tangent space near
a point `y ∈ T` where `f` is not critical by a chart of the maximal atlas. If `f y = e`, then near
`y` a chart of the maximal atlas flattens `T ∩ {f = e}` onto the tangent space of `T` cut by
`ker df_y`, which is the tangent space of `T ∩ {f = e}` at `y`. -/
private theorem inter_level_of_isInvariant (hye : f y = e) :
    (∃ ψ' : OpenPartialHomeomorph M E, y ∈ ψ'.source ∧
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ' ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E) (T ∩ {x | f x = e})) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (T ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓ (mvfderiv 𝓘(ℝ, E) f y).ker := by
  have hlevel : {x | f x = e} = f ⁻¹' {e} := by
    ext
    simp
  -- Subspaces of the tangent space at `y`, such as `ker df_y`, are read as subspaces of `E`.
  have hcc (V : Submodule ℝ E) : V.ClosedComplemented := .of_finiteDimensional V
  have hrange := range_mvfderiv_eq_top_of_mfderiv_ne_zero hy
  have htr := hX.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant hT hyT hy
  rw [hlevel]
  exact ⟨exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hψ hs
      hyψ isOpen_univ (mem_univ y) hfs.contMDiffOn hye hrange htr (hcc _) (hcc _) (hcc _),
    span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (by simp) hψ hs
      hyψ isOpen_univ (mem_univ y) hfs.contMDiffOn hye hrange htr (hcc _) (hcc _) (hcc _)⟩

/-- **A regular level cuts a flattened invariant set in a flattened slice.** Let `f` be smooth and
`T` a set invariant under the flow, flattened onto its tangent space near a point `y ∈ T` where `f`
is not critical by a chart `ψ` of the maximal atlas. If `f y = e`, then near `y` a chart of the
maximal atlas flattens the level slice `T ∩ {f = e}` onto the tangent space of `T` cut by
`ker df_y`. -/
theorem exists_isSliceChart_inter_level_of_isInvariant (hye : f y = e) :
    ∃ ψ' : OpenPartialHomeomorph M E, y ∈ ψ'.source ∧
      ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ' ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E) (T ∩ {x | f x = e}) :=
  (hX.inter_level_of_isInvariant hfs hT hyT hy hψ hyψ hs hye).1

/-- **The tangent space of a regular level slice of an invariant set.** Let `f` be smooth and `T` a
set invariant under the flow, flattened onto its tangent space near a point `y ∈ T` where `f` is not
critical by a chart of the maximal atlas. If `f y = e`, then the tangent space of the level slice
`T ∩ {f = e}` at `y` is the tangent space of `T` cut by `ker df_y`. -/
theorem span_mtangentConeAt_inter_level_of_isInvariant (hye : f y = e) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (T ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T y) ⊓ (mvfderiv 𝓘(ℝ, E) f y).ker :=
  (hX.inter_level_of_isInvariant hfs hT hyT hy hψ hyψ hs hye).2

end InvariantLevelSlice

/-! ### Level slices -/

section LevelSlice

variable (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hC : ∀ p ∈ C, f p = c)
  (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
  (hD : ∀ q ∈ D, f q = d)
  (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D) (hCD : Disjoint C D)
include hfs hC hCo hD hDo hCD

/-- Under transversality, the level slice through `y` is cut out of `W^u(C) ∩ W^s(D)` by a
transverse regular level set: it is flattened by a chart of the maximal atlas, and its tangent
space is that of `W^u(C) ∩ W^s(D)` cut by `ker df_y`. -/
private theorem level_slice
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hye : f y = e) :
    (∃ ψ : OpenPartialHomeomorph M E, y ∈ ψ.source ∧
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e})) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker := by
  obtain ⟨ψ, hyψ, hψ, hs⟩ :=
    hX.exists_biUnion_unstableSet_inter_biUnion_stableSet_chart hC hCo hD hDo hy htr
  rw [← hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet hC hCo hD hDo hy
    htr] at hs
  have hT := Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet hX.flow C D
  have hy0 := hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy
  exact ⟨hX.exists_isSliceChart_inter_level_of_isInvariant hfs hT hy hy0 hψ hyψ hs hye,
    hX.span_mtangentConeAt_inter_level_of_isInvariant hfs hT hy hy0 hψ hyψ hs hye⟩

/-- **The level slice of a transverse trajectory space is an embedded submanifold.** If `W^u(C)`
and `W^s(D)` meet transversally at `y`, with `C` and `D` disjoint, and `f y = e`, then near `y` a
chart of the maximal atlas flattens the level slice `W^u(C) ∩ W^s(D) ∩ {f = e}` onto the
intersection of the tangent spaces of `W^u(C)` and `W^s(D)` with `ker df_y`. -/
theorem exists_biUnion_unstableSet_inter_biUnion_stableSet_level_chart
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hye : f y = e) :
    ∃ ψ : OpenPartialHomeomorph M E, y ∈ ψ.source ∧
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart ψ
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}) := by
  obtain ⟨⟨ψ, hyψ, hψ, hs⟩, -⟩ := hX.level_slice hfs hC hCo hD hDo hCD hy htr hye
  rw [hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet hC hCo hD hDo hy
    htr] at hs
  exact ⟨ψ, hyψ, hψ, hs⟩

/-- **The tangent space of a transverse level slice.** If `W^u(C)` and `W^s(D)` meet transversally
at `y`, with `C` and `D` disjoint, and `f y = e`, then the tangent space of the level slice
`W^u(C) ∩ W^s(D) ∩ {f = e}` at `y` is the intersection of the tangent spaces of `W^u(C)` and
`W^s(D)` with `ker df_y`. -/
theorem span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level
    (hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hye : f y = e) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker := by
  rw [(hX.level_slice hfs hC hCo hD hDo hCD hy htr hye).2,
    hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet hC hCo hD hDo hy htr]

/-- **The dimension of a transverse level slice.** If `W^u(C)` and `W^s(D)` meet transversally at a
point `y` of `W^u(p) ∩ W^s(q)`, with `p ∈ C`, `q ∈ D` and `C` and `D` disjoint, then the tangent
space at `y` of the level slice `W^u(C) ∩ W^s(D) ∩ {f = f y}` has dimension `n - λ⁻_p - λ_q - 1`,
where `λ_q` is the Morse index of `f` at `q` and `λ⁻_p` that of `-f` at `p`. -/
theorem finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add
    (hp : p ∈ C) (hyp : y ∈ hX.flow.unstableSet p) (hq : q ∈ D) (hyq : y ∈ hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hye : f y = e) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) (-f) p + manifoldMorseIndex 𝓘(ℝ, E) f q + 1 =
        Module.finrank ℝ E := by
  have hy : y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q :=
    ⟨mem_iUnion₂.2 ⟨p, hp, hyp⟩, mem_iUnion₂.2 ⟨q, hq, hyq⟩⟩
  rw [(hX.level_slice hfs hC hCo hD hDo hCD hy htr hye).2]
  -- Cutting by the hyperplane `ker df_y`, which misses the velocity `X y`, drops one dimension.
  have hcut := hX.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant
    (Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet _ C D) hy
    (hX.mfderiv_ne_zero_of_mem_biUnion_unstableSet_inter_biUnion_stableSet hCD hy)
  have hW := hX.finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_add
    hC hCo hD hDo hp hyp hq hyq htr
  omega

/-- **Transverse level slices are embedded submanifolds.** Let the Morse index of `-f` be `k` on
`C` and that of `f` be `l` on `D`, with `C` and `D` disjoint. If `W^u(C)` and `W^s(D)` meet
transversally at each point of the level slice `W^u(C) ∩ W^s(D) ∩ {f = e}`, then the slice carries
a smooth manifold structure modelled on any subspace `L` of dimension `n - k - l - 1`, with its
subspace topology, for which the inclusion into `M` is a smooth embedding. Each unparametrized
trajectory from `C` to `D` meets the slice once when `d < e < c`
(`existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`). -/
theorem exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet_level
    {k l : ℕ} (hk : ∀ p ∈ C, manifoldMorseIndex 𝓘(ℝ, E) (-f) p = k)
    (hl : ∀ q ∈ D, manifoldMorseIndex 𝓘(ℝ, E) f q = l)
    (htr : ∀ y ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩
        {x | f x = e},
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L + k + l + 1 = Module.finrank ℝ E) :
    ∃ cs : ChartedSpace L
        ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}),
      letI := cs
      IsManifold 𝓘(ℝ, L) ∞
          ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩
            {x | f x = e}) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E) ∞
          (Subtype.val : ↥((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩
            {x | f x = e}) → M) := by
  refine exists_isSmoothEmbedding_of_finrankSubspaceCharts fun y hy ↦ ?_
  obtain ⟨hyCD, hye⟩ := hy
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hyCD.1
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hyCD.2
  have htry := htr y ⟨hyCD, hye⟩
  obtain ⟨ψ, hyψ, hψ, hs⟩ := hX.exists_biUnion_unstableSet_inter_biUnion_stableSet_level_chart
    hfs hC hCo hD hDo hCD hyCD htry hye
  have hdim := hX.finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add
    hfs hC hCo hD hDo hCD hp hyp hq hyq htry hye
  rw [hX.span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level hfs hC hCo hD hDo
    hCD hyCD htry hye, hk p hp, hl q hq] at hdim
  exact ⟨ψ, _, hyψ, fun z hz ↦ contMDiffAt_of_mem_maximalAtlas hψ hz,
    fun z hz ↦ contMDiffAt_symm_of_mem_maximalAtlas hψ hz, isSliceChart_iff.1 hs, by omega⟩

/-- **The dimension of Morse–Bott trajectory spaces.** Let `C` contain the image of a Morse–Bott
critical submanifold `i : N → M` modelled on `E'`. If `W^u(C)` and `W^s(D)` meet transversally at a
point `y` of `W^u(i s) ∩ W^s(q)`, with `q ∈ D` and `C` and `D` disjoint, then the tangent space at
`y` of the level slice `W^u(C) ∩ W^s(D) ∩ {f = f y}`, the space of unparametrized trajectories
from `C` to `D`, has dimension `λ_C - λ_D + dim N - 1`, where `λ_C` is the Morse index of `f` at
`i s` and `λ_D` that at `q`. -/
theorem finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add_eq_add
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
    {i : SmoothEmbedding J 𝓘(ℝ, E) n N M} (hi : i.IsNondegenerateCriticalSubmanifold f)
    (hn : n ≠ 0) {s : N} (hp : i s ∈ C) (hyp : y ∈ hX.flow.unstableSet (i s)) (hq : q ∈ D)
    (hyq : y ∈ hX.flow.stableSet q)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) y) = ⊤)
    (hye : f y = e) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((⋃ p ∈ C, hX.flow.unstableSet p) ∩ (⋃ q ∈ D, hX.flow.stableSet q) ∩ {x | f x = e}) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f q + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) f (i s) + Module.finrank ℝ E' := by
  have hdim := hX.finrank_span_mtangentConeAt_biUnion_unstableSet_inter_biUnion_stableSet_level_add
    hfs hC hCo hD hDo hCD hp hyp hq hyq htr hye
  have hind := hi.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank hn s
  omega

end LevelSlice

end IsBottAdaptedPseudoGradient

end TauCeti
