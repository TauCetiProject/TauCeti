/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.ODE.InvariantSet
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Maximal

/-!
# Complete orbits of autonomous ODEs

`TauCeti.completeOrbitSet` uses `IsIntegralCurve` to select the points of a set that lie
on a complete trajectory contained in that set. `TauCeti.mem_completeOrbitSet_iff`
characterizes membership; `TauCeti.completeOrbitSet_subset` and `TauCeti.completeOrbitSet_monotone`
give containment and monotonicity. Since a complete integral curve is a forward solution,
`TauCeti.completeOrbitSet_subset_singleton` shows `completeOrbitSet f S ⊆ {x₀}` when every forward
solution that stays in `S` starts at `x₀`.

The set is invariant. A complete integral curve inside `S` lies in `completeOrbitSet f S` at every
time (`IsIntegralCurve.mem_completeOrbitSet`). More strongly, when `f` is Lipschitz near every
point of `S`, as a `C¹` field is, solutions are unique and `completeOrbitSet f S` is invariant in
the sense of `TauCeti.IsInvariantSet` (`TauCeti.isInvariantSet_completeOrbitSet`). If moreover the
space is complete and `S` is compact, an invariant subset of `S` lies in `completeOrbitSet f S`,
because a solution confined to a compact set exists for all real times
(`TauCeti.IsInvariantSet.subset_completeOrbitSet`). So `completeOrbitSet f S` is then the largest
invariant subset of `S` (`TauCeti.isGreatest_completeOrbitSet`). Compactness is needed there: for
`f x = x ^ 2` on `ℝ` the whole line is invariant, but every solution other than `0` escapes in
finite time in one direction, so `completeOrbitSet f Set.univ = {0}`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3 for invariant sets, and Lemma 6.3
  there for the existence for all times of an orbit that stays in a compact set.
-/

public section

open scoped NNReal Topology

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

/-- **Invariance of the set of complete orbits.** If `f` is Lipschitz near every point of `S`, in
particular if it is continuously differentiable there, then every solution of `x′ = f x` on an
interval of times containing `0` that starts in `completeOrbitSet f S` stays in it. -/
theorem isInvariantSet_completeOrbitSet {f : E → E} {S : Set E}
    (hf : ∀ y ∈ S, ∃ K, ∃ U ∈ 𝓝 y, LipschitzOnWith K f U) :
    IsInvariantSet f (completeOrbitSet f S) := by
  refine isInvariantSet_iff.2 fun J hJ h₀ γ hγ hx t ht ↦ ?_
  obtain ⟨η, hη₀, hη, hS⟩ := mem_completeOrbitSet_iff.mp hx
  -- By uniqueness, `γ` follows the complete curve `η` inside `S` through its initial point.
  have heq : Set.EqOn η γ J :=
    (hη.isIntegralCurveOn J).eqOn_of_lipschitzOnWith hγ hJ.isPreconnected
      (fun s _ ↦ hf _ (hS s)) h₀ hη₀
  rw [← heq ht]
  exact hη.mem_completeOrbitSet hS t

/-- **Invariant subsets of a compact set lie on complete orbits.** If `S` is a compact set in a
Banach space and `f` is Lipschitz near every point of `S`, in particular if it is continuously
differentiable there, then every invariant subset `T` of `S` is contained in
`completeOrbitSet f S`: the solution through a point of `T` stays in the compact set `S` in both
directions of time, so it exists for all real times. -/
theorem IsInvariantSet.subset_completeOrbitSet [CompleteSpace E] {f : E → E} {S T : Set E}
    (hf : ∀ y ∈ S, ∃ K, ∃ U ∈ 𝓝 y, LipschitzOnWith K f U) (hS : IsCompact S)
    (hT : IsInvariantSet f T) (hTS : T ⊆ S) : T ⊆ completeOrbitSet f S := by
  intro x hx
  -- Work with the maximal solution in the open set `W ⊇ S` of points near which `f` is Lipschitz.
  let W : Set E := {y | ∃ K, ∃ U ∈ 𝓝 y, LipschitzOnWith K f U}
  have hW : IsOpen (Set.univ ×ˢ W : Set (ℝ × E)) :=
    isOpen_univ.prod <| isOpen_iff_mem_nhds.2 fun y ⟨K, U, hU, hK⟩ ↦
      (eventually_mem_nhds_iff.2 hU).mono fun z hz ↦ ⟨K, U, hz, hK⟩
  have hVc : ContinuousOn (fun p : ℝ × E ↦ f p.2) (Set.univ ×ˢ W) := fun p ⟨_, _, _, hU, hK⟩ ↦
    ((hK.continuousOn.continuousAt hU).comp continuousAt_snd).continuousWithinAt
  have hVL : ∀ p ∈ (Set.univ ×ˢ W : Set (ℝ × E)), ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun y ↦ f y) {y | (r, y) ∈ s} := fun p ⟨_, K, U, hU, hK⟩ ↦
    ⟨K, Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, fun _ ↦ hK.mono fun _ hy ↦ hy.2⟩
  have h₀ : ((0 : ℝ), x) ∈ Set.univ ×ˢ W := ⟨Set.mem_univ _, hf x (hTS hx)⟩
  -- By invariance of `T` it stays in `S`, so by the escape lemma it is defined at all times.
  have hmem : Set.MapsTo (odeMaximalSolution (fun p ↦ f p.2) (Set.univ ×ˢ W) 0 x)
      (odeMaximalInterval (fun p ↦ f p.2) (Set.univ ×ˢ W) 0 x) S :=
    (hT.mapsTo ordConnected_odeMaximalInterval ((self_mem_odeMaximalInterval_iff hW hVc hVL).2 h₀)
      (fun _ ht ↦ (hasDerivAt_odeMaximalSolution hVL ht).hasDerivWithinAt)
      (by rwa [odeMaximalSolution_self])).mono_right hTS
  have hall (t : ℝ) : t ∈ odeMaximalInterval (fun p ↦ f p.2) (Set.univ ×ˢ W) 0 x := by
    rcases le_total 0 t with ht | ht
    · exact mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico hVL hW hVc h₀ ht
        (isCompact_Icc.prod hS) (Set.prod_mono (Set.subset_univ _) hf)
        fun s hs ↦ ⟨Set.Ico_subset_Icc_self hs.2, hmem hs.1⟩
    · exact mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc hVL hW hVc h₀ ht
        (isCompact_Icc.prod hS) (Set.prod_mono (Set.subset_univ _) hf)
        fun s hs ↦ ⟨Set.Ioc_subset_Icc_self hs.2, hmem hs.1⟩
  exact ⟨_, odeMaximalSolution_self, fun t ↦ hasDerivAt_odeMaximalSolution hVL (hall t),
    fun t ↦ hmem (hall t)⟩

/-- **The set of complete orbits is the largest invariant subset.** If `S` is a compact set in a
Banach space and `f` is Lipschitz near every point of `S`, in particular if it is continuously
differentiable there, then `completeOrbitSet f S` is the largest subset of `S` that is invariant
under `f`. -/
theorem isGreatest_completeOrbitSet [CompleteSpace E] {f : E → E} {S : Set E}
    (hf : ∀ y ∈ S, ∃ K, ∃ U ∈ 𝓝 y, LipschitzOnWith K f U) (hS : IsCompact S) :
    IsGreatest {T | T ⊆ S ∧ IsInvariantSet f T} (completeOrbitSet f S) :=
  ⟨⟨completeOrbitSet_subset f S, isInvariantSet_completeOrbitSet hf⟩,
    fun _ hT ↦ hT.2.subset_completeOrbitSet hf hS hT.1⟩

end TauCeti
