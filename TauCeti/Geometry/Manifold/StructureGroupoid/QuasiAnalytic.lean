/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.FlatShift
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid

/-!
# Quasi-analytic pseudogroups

A pseudogroup `G` on a topological space `H` (a Mathlib `StructureGroupoid H`) is
*quasi-analytic* at a point `x` (`StructureGroupoid.IsQuasiAnalyticAt`) when every member `e`
of `G` whose source contains `x` and that is the identity on an open subset `U` of its source
with `x` in the closure of `U` is already the identity on a neighbourhood of `x`. Equivalently,
if the germs of `e` at points accumulating at `x` are identity germs, so is its germ at `x`
(`StructureGroupoid.isQuasiAnalyticAt_iff_frequently`).

This is the condition of Winkelnkemper's criterion: the holonomy groupoid of a foliation is
Hausdorff exactly when the holonomy pseudogroup of a complete transversal is quasi-analytic at
every point. Indeed, for a member `e` that is the identity on such a `U` but not near `x`, the
identity germs at the points of `U` converge both to the identity germ at `x` and to the germ of
`e` at `x`, which cannot be separated.

We prove that pseudogroups of analytic maps on a normed space are quasi-analytic
(`StructureGroupoid.isQuasiAnalyticAt_of_analyticOnNhd`), by the local identity principle
`AnalyticAt.eventuallyEq_of_frequently_eventuallyEq`; in particular the pseudogroup
`contDiffGroupoid ω 𝓘(𝕜, E)` of analytic local diffeomorphisms is
(`StructureGroupoid.isQuasiAnalyticAt_contDiffGroupoid_omega`). The pseudogroups
`contDiffGroupoid n 𝓘(ℝ, ℝ)` of `C^n` local diffeomorphisms of the line, with `n` finite or `∞`,
are quasi-analytic at no point (`StructureGroupoid.not_isQuasiAnalyticAt_contDiffGroupoid`): a
translate of the flat shift `TauCeti.flatShift` is the identity to the left of the point and
differs from the identity on each of its neighbourhoods.

## References

* A. Connes, *A survey of foliations and operator algebras*, Proc. Sympos. Pure Math. 38,
  Part 1, Amer. Math. Soc., 1982, §6.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), 219–327.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff

namespace StructureGroupoid

section Topological

variable {H : Type*} [TopologicalSpace H] {G G' : StructureGroupoid H} {x : H}

/-- A pseudogroup `G` is quasi-analytic at `x` if each member of `G` whose source contains `x` and
that is the identity on an open subset `U` of its source with `x` in the closure of `U` is the
identity near `x`. -/
def IsQuasiAnalyticAt (G : StructureGroupoid H) (x : H) : Prop :=
  ∀ e ∈ G, x ∈ e.source → ∀ U : Set H, IsOpen U → U ⊆ e.source → x ∈ closure U →
    EqOn e id U → ⇑e =ᶠ[𝓝 x] id

/-- The open-set form of quasi-analyticity, restating the definition. -/
theorem isQuasiAnalyticAt_iff :
    G.IsQuasiAnalyticAt x ↔
      ∀ e ∈ G, x ∈ e.source → ∀ U : Set H, IsOpen U → U ⊆ e.source → x ∈ closure U →
        EqOn e id U → ⇑e =ᶠ[𝓝 x] id :=
  Iff.rfl

/-- **Quasi-analyticity in terms of germs.** A pseudogroup is quasi-analytic at `x` exactly when
each member whose source contains `x` and whose germ is the identity germ at points arbitrarily
close to `x` has the identity germ at `x`. -/
theorem isQuasiAnalyticAt_iff_frequently :
    G.IsQuasiAnalyticAt x ↔
      ∀ e ∈ G, x ∈ e.source → (∃ᶠ y in 𝓝 x, ⇑e =ᶠ[𝓝 y] id) → ⇑e =ᶠ[𝓝 x] id := by
  refine ⟨fun h e he hx hfreq ↦ ?_, fun h e he hx U hU _ hxU hEq ↦ ?_⟩
  · -- The points of the source near which `e` is the identity form an open set `U` that
    -- accumulates at `x`.
    refine h e he hx (e.source ∩ {y | ⇑e =ᶠ[𝓝 y] id})
      (e.open_source.inter isOpen_setOfPred_eventually_nhds) inter_subset_left
      (mem_closure_iff_frequently.2 ?_) fun y hy ↦ hy.2.self_of_nhds
    exact hfreq.and_eventually (e.open_source.mem_nhds hx) |>.mono fun y hy ↦ ⟨hy.2, hy.1⟩
  · exact h e he hx <| (mem_closure_iff_frequently.1 hxU).mono fun y hy ↦
      eventually_of_mem (hU.mem_nhds hy) hEq

/-- A sub-pseudogroup of a pseudogroup quasi-analytic at `x` is quasi-analytic at `x`. -/
theorem IsQuasiAnalyticAt.mono (h : G.IsQuasiAnalyticAt x) (hle : G' ≤ G) :
    G'.IsQuasiAnalyticAt x :=
  fun e he ↦ h e (le_iff.1 hle e he)

end Topological

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- **Analytic pseudogroups are quasi-analytic.** A pseudogroup on a normed space whose members
are analytic on their sources is quasi-analytic at every point: a member that is the identity near
points arbitrarily close to `x` is the identity near `x`, by the local identity principle. -/
theorem isQuasiAnalyticAt_of_analyticOnNhd {G : StructureGroupoid E}
    (hG : ∀ e ∈ G, AnalyticOnNhd 𝕜 e e.source) (x : E) : G.IsQuasiAnalyticAt x :=
  isQuasiAnalyticAt_iff_frequently.2 fun e he hx ↦
    (hG e he x hx).eventuallyEq_of_frequently_eventuallyEq analyticAt_id

/-- The pseudogroup of analytic local diffeomorphisms of a normed space is quasi-analytic at every
point. -/
theorem isQuasiAnalyticAt_contDiffGroupoid_omega (x : E) :
    (contDiffGroupoid ω 𝓘(𝕜, E)).IsQuasiAnalyticAt x :=
  isQuasiAnalyticAt_of_analyticOnNhd (𝕜 := 𝕜) (fun _ he _ hz ↦
    (TauCeti.contDiffAt_of_mem_contDiffGroupoid he hz).analyticAt) x

end Analytic

section Smooth

/-- The flat shift conjugated by the translation by `x`: the identity on `(-∞, x]`. -/
private noncomputable def translatedFlatShift (x : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  ((Homeomorph.addRight (-x)).trans
    (TauCeti.flatShiftHomeomorph.trans (Homeomorph.addRight x))).toOpenPartialHomeomorph

private theorem translatedFlatShift_apply (x u : ℝ) :
    translatedFlatShift x u = TauCeti.flatShift (u + -x) + x := by
  simp [translatedFlatShift]

private theorem translatedFlatShift_mem {n : ℕ∞} (x : ℝ) :
    translatedFlatShift x ∈ contDiffGroupoid n 𝓘(ℝ, ℝ) := by
  have h₁ : ContDiff ℝ n fun u ↦ TauCeti.flatShift (u + -x) + x :=
    (TauCeti.contDiff_flatShift.comp (contDiff_id.add contDiff_const)).add contDiff_const
  have h₂ : ContDiff ℝ n fun u ↦ TauCeti.flatShiftHomeomorph.symm (u + -x) + x :=
    (TauCeti.contDiff_flatShiftHomeomorph_symm.comp (contDiff_id.add contDiff_const)).add
      contDiff_const
  -- For the model `𝓘(ℝ, ℝ)`, membership is smoothness of the map and of its inverse on `univ`.
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  simpa [translatedFlatShift, Homeomorph.addRight_symm] using ⟨h₁.contDiffOn, h₂.contDiffOn⟩

/-- **The smooth pseudogroup of the line is not quasi-analytic.** For `n` finite or `∞`, the
pseudogroup of `C^n` local diffeomorphisms of `ℝ` is quasi-analytic at no point: the flat shift
translated to `x` is the identity on `(-∞, x)` but not on any neighbourhood of `x`. -/
theorem not_isQuasiAnalyticAt_contDiffGroupoid {n : ℕ∞} (x : ℝ) :
    ¬ (contDiffGroupoid n 𝓘(ℝ, ℝ)).IsQuasiAnalyticAt x := by
  intro h
  have hEq : EqOn (translatedFlatShift x) id (Iio x) := fun u (hu : u < x) ↦ by
    simp [translatedFlatShift_apply, TauCeti.flatShift_of_nonpos (by linarith : u + -x ≤ 0)]
  have hx := h _ (translatedFlatShift_mem x) (mem_univ x) (Iio x) isOpen_Iio (subset_univ _)
    (by simp) hEq
  -- Translating back to `0` would make the flat shift the identity near `0`.
  have h0 : TauCeti.flatShift =ᶠ[𝓝 0] id := by
    have ht : Tendsto (· + x) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using ((continuous_add_const x).tendsto (0 : ℝ))
    filter_upwards [ht.eventually hx] with v hv
    simpa [translatedFlatShift_apply] using hv
  exact lt_irrefl _ (TauCeti.flatShift_eventuallyEq_id_iff.1 h0)

end Smooth

end StructureGroupoid
