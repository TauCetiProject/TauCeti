/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.Boundary.RegularDomain

/-!
# Extending functions and sections from regular sublevels

The atlas of a regular sublevel `{f ≤ a}` consists of half-space restrictions of ambient charts.
The extension theorems for regular domains give ambient extensions of class `C^k` for functions
and sections whenever `f` is of class `C^m`, with `1 ≤ m` and `k ≤ m`. No compactness is needed.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω} {f : M → ℝ} {a : ℝ}
  (hm : 1 ≤ m) (hf : ContMDiff I 𝓘(ℝ) m f)

variable {k : ℕ∞} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)

/-- A function of class `C^k` near a point of a regular sublevel extends to a `C^k` function
on an ambient neighbourhood, agreeing on the whole intersection with the sublevel. -/
theorem exists_contMDiffOn_extension_scalarRegularSublevel [IsManifold I m M] (hk : (k : ℕ∞ω) ≤ m)
    {x : {x | f x ≤ a}} {U : Set {x | f x ≤ a}} {g : {x | f x ≤ a} → F}
    (hg : letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g U) (hU : U ∈ 𝓝 x) :
    ∃ W : Set M, IsOpen W ∧ (x : M) ∈ W ∧ ∃ G : M → F,
      ContMDiffOn I 𝓘(ℝ, F) k G W ∧ ∀ y : {x | f x ≤ a}, (y : M) ∈ W → G y = g y := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  exact exists_contMDiffOn_extension_of_forall_mem_atlas_halfSpaceChart
    (forall_mem_atlas_scalarRegularSublevel hreg hn hm hf) hk hg hU

variable [IsManifold I ∞ M]

-- The defining function may be analytic (m = ω), while the ambient manifold is only
-- smooth. Capping m at ∞ still suffices for every k : ℕ∞ used in global gluing.
private theorem forall_mem_atlas_scalarRegularSublevel_min_infty :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) {x | f x ≤ a},
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ {x | f x ≤ a} ↔ 0 ≤ e' w 0) (x : {x | f x ≤ a}),
        e'.IsExtendTransChart I (min m ∞) ∧ e = e'.halfSpaceChart he' x := by
  have : IsManifold I (min m ∞) M := IsManifold.of_le (min_le_right _ _)
  exact forall_mem_atlas_scalarRegularSublevel hreg hn (le_min hm ENat.LEInfty.out)
    (hf.of_le (min_le_left m ∞))

variable [T2Space M] [SigmaCompactSpace M]

/-- Every Banach-valued `C^k` function on a regular sublevel extends to the ambient manifold
with the same regularity. Taking `f = -ρ` and `a = 0` gives extension from `{ρ ≥ 0}`. -/
theorem exists_contMDiff_extension_scalarRegularSublevel (hk : (k : ℕ∞ω) ≤ m)
    {g : {x | f x ≤ a} → F}
    (hg : letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g) :
    ∃ G : M → F, ContMDiff I 𝓘(ℝ, F) k G ∧ G ∘ Subtype.val = g := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  exact exists_contMDiff_extension_of_forall_mem_atlas_halfSpaceChart
    (forall_mem_atlas_scalarRegularSublevel_min_infty hm hf hreg hn)
    (isClosed_le hf.continuous continuous_const) (le_min hk ENat.LEInfty.out) hg

/-- A `C^k` section of an ambient vector bundle along the inclusion of a regular sublevel
extends to an ambient `C^k` section. The model fibre can be any real Banach space. -/
theorem exists_contMDiffSection_extension_scalarRegularSublevel (hk : (k : ℕ∞ω) ≤ m)
    {V : M → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle k F V I]
    (s : (x : {x | f x ≤ a}) → V x)
    (hs : letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
      ContMDiff (𝓡∂ (n + 1)) (I.prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x.val (s x)) :
    ∃ σ : Cₛ^k⟮I; F, V⟯, ∀ x : {x | f x ≤ a}, σ x = s x := by
  let := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  exact exists_contMDiffSection_extension_of_forall_mem_atlas_halfSpaceChart
    (forall_mem_atlas_scalarRegularSublevel_min_infty hm hf hreg hn)
    (isClosed_le hf.continuous continuous_const) (le_min hk ENat.LEInfty.out) s hs

end TauCeti
