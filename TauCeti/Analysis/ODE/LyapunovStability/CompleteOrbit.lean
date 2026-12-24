/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.ODE.InvariantGraph
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Complete orbits of autonomous ODEs

`TauCeti.completeOrbitSet` uses `IsIntegralCurve` to select the points of a set that lie
on a complete trajectory contained in that set. `TauCeti.mem_completeOrbitSet_iff`
characterizes membership; `TauCeti.completeOrbitSet_subset` and `TauCeti.completeOrbitSet_monotone`
give containment and monotonicity. Since a complete integral curve is a forward solution,
`TauCeti.completeOrbitSet_subset_singleton` shows `completeOrbitSet f S ⊆ {x₀}` when every forward
solution that stays in `S` starts at `x₀`.

The set is invariant. A complete integral curve inside `S` lies in `completeOrbitSet f S` at every
time (`IsIntegralCurve.mem_completeOrbitSet`). More strongly, call a set `T` invariant
(`TauCeti.IsInvariantSet`) when every solution on an interval of times containing `0` that starts
in `T` stays in `T`. For the graph of a map on a product this is `TauCeti.IsInvariantGraph`
(`TauCeti.isInvariantGraph_iff_isInvariantSet`). When `f` is Lipschitz near every point of `S`,
solutions are unique and `completeOrbitSet f S` is invariant
(`TauCeti.isInvariantSet_completeOrbitSet`). For a `C¹` field on a Banach space and a compact
`S`, an invariant subset of `S` lies in `completeOrbitSet f S`, because a solution confined to a
compact set exists for all real times
(`TauCeti.IsInvariantSet.subset_completeOrbitSet`). So `completeOrbitSet f S` is then the largest
invariant subset of `S` (`TauCeti.isGreatest_completeOrbitSet`). Compactness is needed there: for
`f x = x ^ 2` on `ℝ` the whole line is invariant, but every solution other than `0` escapes in
finite time in one direction, so `completeOrbitSet f Set.univ = {0}`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3 and Lemma 6.3.
-/

public section

open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `completeOrbitSet f S` consists of the points reached at time zero by integral curves
of the autonomous field `f` defined for all real times and staying in `S` at every time. -/
def completeOrbitSet (f : E → E) (S : Set E) : Set E :=
  {x | ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S}

/-- Membership in `completeOrbitSet f S` is witnessed by a complete integral curve
through `x` at time zero with all values in `S`. -/
@[simp]
theorem mem_completeOrbitSet_iff {f : E → E} {S : Set E} {x : E} :
    x ∈ completeOrbitSet f S ↔
      ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S :=
  Iff.rfl

/-- Every point of `completeOrbitSet f S` belongs to `S`. -/
theorem completeOrbitSet_subset (f : E → E) (S : Set E) : completeOrbitSet f S ⊆ S := by
  intro x hx
  obtain ⟨γ, rfl, _, hS⟩ := mem_completeOrbitSet_iff.mp hx
  exact hS 0

/-- Enlarging `S` preserves membership in `completeOrbitSet f S`. -/
theorem completeOrbitSet_monotone (f : E → E) : Monotone (completeOrbitSet f) := by
  intro S T hST x hx
  obtain ⟨γ, h₀, hγ, hS⟩ := mem_completeOrbitSet_iff.mp hx
  have hT : ∀ t, γ t ∈ T := fun t ↦ hST (hS t)
  exact mem_completeOrbitSet_iff.mpr ⟨γ, h₀, hγ, hT⟩

/-- If no forward solution of `x′ = f x` that stays in `S` starts at a point other than `x₀`, then
no point other than `x₀` lies on a solution defined for all real times that stays in `S`. -/
theorem completeOrbitSet_subset_singleton {f : E → E} {S : Set E} {x₀ : E}
    (h : ∀ x, ∀ γ ∈ forwardSolutions f x, (∀ t ≥ 0, γ t ∈ S) → x = x₀) :
    completeOrbitSet f S ⊆ {x₀} := by
  intro y hy
  obtain ⟨η, rfl, hη, hS⟩ := mem_completeOrbitSet_iff.mp hy
  exact h _ η (mem_forwardSolutions_of_isIntegralCurve hη rfl) fun t _ ↦ hS t

/-- A point on a complete integral curve of `f` that stays in `S` lies in `completeOrbitSet f S`
at every time, through the curve restarted at that time. -/
theorem _root_.IsIntegralCurve.mem_completeOrbitSet {f : E → E} {S : Set E} {η : ℝ → E}
    (hη : IsIntegralCurve η (fun _ ↦ f)) (hS : ∀ t, η t ∈ S) (s : ℝ) :
    η s ∈ completeOrbitSet f S :=
  ⟨η ∘ (· + s), by simp, hη.comp_add s, fun t ↦ hS (t + s)⟩

/-- A set `T` is *invariant* under the autonomous field `f` if every solution of `x′ = f x` on an
interval of times containing `0` that starts in `T` stays in `T`. When solutions are unique, as
for a `C¹` field, each such solution is a restriction of the maximal one, so this says that `T`
contains the whole maximal orbit through each of its points (Teschl, §6.3). -/
def IsInvariantSet (f : E → E) (T : Set E) : Prop :=
  ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ f) J →
    γ 0 ∈ T → Set.MapsTo γ J T

/-- Unfolds `TauCeti.IsInvariantSet`. -/
theorem isInvariantSet_iff {f : E → E} {T : Set E} :
    IsInvariantSet f T ↔ ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → ∀ γ : ℝ → E,
      IsIntegralCurveOn γ (fun _ ↦ f) J → γ 0 ∈ T → Set.MapsTo γ J T :=
  Iff.rfl

/-- A solution on an interval of times containing `0` that starts in an invariant set stays in
it. -/
theorem IsInvariantSet.mapsTo {f : E → E} {T : Set E} (hT : IsInvariantSet f T) {J : Set ℝ}
    (hJ : J.OrdConnected) (h₀ : 0 ∈ J) {γ : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγ₀ : γ 0 ∈ T) : Set.MapsTo γ J T :=
  hT J hJ h₀ γ hγ hγ₀

/-- A graph `y = k x` is invariant under a field `v` on `E × F` in the sense of
`TauCeti.IsInvariantGraph`, which tests solutions on intervals `[a, b]` with `a ≤ 0 ≤ b`, exactly
when it is an invariant set: a solution on an interval `J` of times containing `0` stays on the
graph at each `t ∈ J` because it does so on `[min 0 t, max 0 t] ⊆ J`. -/
theorem isInvariantGraph_iff_isInvariantSet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E × F → E × F} {k : E → F} :
    IsInvariantGraph v k ↔ IsInvariantSet v {p | p.2 = k p.1} := by
  rw [isInvariantGraph_def]
  refine ⟨fun h J hJ h₀ γ hγ hγ₀ t ht ↦ ?_, fun h γ a b ha hb hγ hγ₀ ↦
    h.mapsTo Set.ordConnected_Icc ⟨ha, hb⟩ hγ hγ₀⟩
  exact h γ _ _ (min_le_left 0 t) (le_max_left 0 t)
    (hγ.mono (hJ.out (min_rec' (· ∈ J) h₀ ht) (max_rec' (· ∈ J) h₀ ht))) hγ₀ t
    ⟨min_le_right 0 t, le_max_right 0 t⟩

/-- **Invariance of the set of complete orbits.** If `f` is Lipschitz near every point of `S`, in
particular if it is continuously differentiable there, then every solution of `x′ = f x` on an
interval of times containing `0` that starts in `completeOrbitSet f S` stays in it. -/
theorem isInvariantSet_completeOrbitSet {f : E → E} {S : Set E}
    (hf : ∀ y ∈ S, ∃ K, ∃ U ∈ 𝓝 y, LipschitzOnWith K f U) :
    IsInvariantSet f (completeOrbitSet f S) := by
  intro J hJ h₀ γ hγ hx t ht
  obtain ⟨η, hη₀, hη, hS⟩ := mem_completeOrbitSet_iff.mp hx
  -- By uniqueness, `γ` follows the complete curve `η` inside `S` through its initial point.
  have heq : Set.EqOn η γ J :=
    (hη.isIntegralCurveOn J).eqOn_of_lipschitzOnWith hγ hJ.isPreconnected
      (fun s _ ↦ hf _ (hS s)) h₀ hη₀
  rw [← heq ht]
  exact hη.mem_completeOrbitSet hS t

/-- **Invariant subsets of a compact set lie on complete orbits.** For a `C¹` field on a Banach
space and a compact set `S`, every invariant subset `T` of `S` is contained in
`completeOrbitSet f S`: the solution through a point of `T` stays in the compact set `S` in both
directions of time, so it exists for all real times. -/
theorem IsInvariantSet.subset_completeOrbitSet [CompleteSpace E] {f : E → E} {S T : Set E}
    (hf : ContDiff ℝ 1 f) (hS : IsCompact S) (hT : IsInvariantSet f T) (hTS : T ⊆ S) :
    T ⊆ completeOrbitSet f S := by
  intro x hx
  obtain ⟨η, hη₀, hη⟩ := hf.exists_isIntegralCurve_of_isCompact hS
    (fun _ hτ _ hγ hγ₀ ↦
      (hT.mapsTo Set.ordConnected_Ico ⟨le_rfl, hτ⟩ hγ (hγ₀ ▸ hx)).mono_right hTS)
    (fun _ hτ _ hγ hγ₀ ↦
      (hT.mapsTo Set.ordConnected_Ioc ⟨hτ, le_rfl⟩ hγ (hγ₀ ▸ hx)).mono_right hTS)
  exact ⟨η, hη₀, hη, fun t ↦ hTS <| hT.mapsTo Set.ordConnected_univ (Set.mem_univ 0)
    (hη.isIntegralCurveOn _) (hη₀ ▸ hx) (Set.mem_univ t)⟩

/-- **The set of complete orbits is the largest invariant subset.** For a `C¹` field on a Banach
space and a compact set `S`, `completeOrbitSet f S` is the largest subset of `S` that is invariant
under `f` (Teschl, Lemma 6.3). -/
theorem isGreatest_completeOrbitSet [CompleteSpace E] {f : E → E} {S : Set E}
    (hf : ContDiff ℝ 1 f) (hS : IsCompact S) :
    IsGreatest {T | T ⊆ S ∧ IsInvariantSet f T} (completeOrbitSet f S) :=
  ⟨⟨completeOrbitSet_subset f S,
      isInvariantSet_completeOrbitSet fun _ _ ↦ hf.contDiffAt.exists_lipschitzOnWith⟩,
    fun _ hT ↦ hT.2.subset_completeOrbitSet hf hS hT.1⟩

end TauCeti
