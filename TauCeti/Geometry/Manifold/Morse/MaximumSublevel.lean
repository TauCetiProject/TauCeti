/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Topology.Homotopy.Punctured.Chart

/-!
# The sublevel set below a nondegenerate strict maximum

Let `f` be a function on a compact Hausdorff manifold `M` with a boundaryless finite-dimensional
model, continuous, smooth near a point `b`, with a nondegenerate critical point at `b` which is a
strict global maximum: `f x < f b` for every `x ≠ b`. Then for every level `a` slightly below
`f b`, the complement of `b` deforms into the sublevel set `{f ≤ a}` relative to that sublevel set
(`TauCeti.exists_lt_forall_homotopyRel_sublevel`). In a normalized Morse chart `ψ` at `b`, of index
`dim M` (`IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_finrank_of_isLocalMax`),
`f = f b - ‖ψ‖²`, so near `b` the sublevel set is the outside of the chart ball of radius
`√(f b - a)`; the complement of the chart lies in it once `a` is above the maximum of `f` there,
which is less than `f b` by compactness. The deformation is the radial push through the chart
(`OpenPartialHomeomorph.exists_homotopyRel_compl_singleton`).

A Morse function on a compact manifold has such a maximum as soon as only one critical point `b`
has index `dim M` (`TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`).

The sublevel set `{f ≤ a}` is then the Morse model of the lower skeleton of a base with a single top
cell centred at `b`; the consequences for Serre fibrations over `M` are in
`TauCeti.Geometry.Manifold.Morse.MaximumSublevel.Fibration`.

## Main results

* `TauCeti.exists_lt_forall_homotopyRel_sublevel`: below a nondegenerate strict maximum, the
  complement of the maximum deforms into the sublevel sets just below it, relative to them.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3.
-/

public section

noncomputable section

open Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {b : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- In a normalized Morse chart at a critical point of index `dim M`, the function is its value at
the critical point minus the squared norm of the coordinates. -/
private lemma apply_eq_sub_norm_sq {ψ : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) M (EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞}
    (hidx : manifoldMorseIndex I f b = finrank ℝ E)
    (hψ : ∀ y ∈ ψ.source,
      f y = f b + ∑ i, (if i.val < manifoldMorseIndex I f b then -1 else 1) * ψ y i ^ 2)
    {y : M} (hy : y ∈ ψ.source) : f y = f b - ‖ψ y‖ ^ 2 := by
  rw [hψ y hy, EuclideanSpace.real_norm_sq_eq, hidx, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp

variable [CompactSpace M] [T2Space M]

/-- **The complement of a nondegenerate strict maximum deforms into the sublevel sets just below
it.** Let `f` be a continuous function on a compact Hausdorff manifold with a boundaryless
finite-dimensional model, smooth near `b`, with a nondegenerate critical point at `b` such that
`f x < f b` for every `x ≠ b`. Then there is `a < f b` such that for every level `a'` with
`a ≤ a' < f b`, the identity of `M ∖ {b}` is homotopic, relative to the sublevel set
`{f ≤ a'}`, to a map with values in `{f ≤ a'}`. -/
theorem exists_lt_forall_homotopyRel_sublevel (hf : Continuous f)
    (hfb : ∀ᶠ y in 𝓝 b, ContMDiffAt I 𝓘(ℝ) ∞ f y) (h : IsManifoldNondegenerateCriticalPoint I f b)
    (hmax : ∀ x ≠ b, f x < f b) :
    ∃ a < f b, ∀ a' ∈ Ico a (f b), ∃ (g : C(({b}ᶜ : Set M), ({b}ᶜ : Set M)))
      (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' {x | f x ≤ a'})),
      ∀ x, f (g x) ≤ a' := by
  have hle (x : M) : f x ≤ f b := by
    rcases eq_or_ne x b with rfl | hx
    · exact le_rfl
    · exact (hmax x hx).le
  -- A normalized Morse chart `e` at `b`, of index `dim M`: there `f = f b - ‖e‖²`.
  have hidx := h.manifoldMorseIndex_eq_finrank_of_isLocalMax
    (hfb.self_of_nhds.of_le (by norm_cast)) BoundarylessManifold.isInteriorPoint (.of_forall hle)
  obtain ⟨ψ, hbψ, hψb, hψ⟩ := h.exists_normalized_morseChart hfb
  set e := ψ.toOpenPartialHomeomorph
  have hfe {y : M} (hy : y ∈ e.source) : f y = f b - ‖e y‖ ^ 2 :=
    apply_eq_sub_norm_sq hidx hψ hy
  -- A closed ball about `0` of radius `ρ` lies in the target of the chart.
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (hψb ▸ e.map_source hbψ)
  -- Off the chart, which is compact, `f` stays below some `s < f b`.
  obtain ⟨s, hs, hsK⟩ : ∃ s < f b, ∀ x ∉ e.source, f x ≤ s := by
    have hK : IsCompact (e.source)ᶜ := e.open_source.isClosed_compl.isCompact
    rcases (e.source)ᶜ.eq_empty_or_nonempty with hK₀ | hK₀
    · exact ⟨f b - 1, by linarith, fun x hx ↦ absurd (hK₀ ▸ hx : x ∈ (∅ : Set M)) id⟩
    · obtain ⟨m, hm, hmax'⟩ := hK.exists_isMaxOn hK₀ hf.continuousOn
      exact ⟨f m, hmax m fun h ↦ hm (h ▸ hbψ), fun x hx ↦ hmax' hx⟩
  refine ⟨max s (f b - (ρ / 2) ^ 2), max_lt hs (by nlinarith), fun a' ha' ↦ ?_⟩
  -- The sublevel set `{f ≤ a'}` is the outside of the chart ball of radius `r = √(f b - a')`.
  set r := √(f b - a')
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = f b - a' := Real.sq_sqrt (by linarith [ha'.2])
  have hrρ : r ≤ ρ / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ / 2)]
    exact Real.sqrt_le_sqrt (by linarith [le_max_right s (f b - (ρ / 2) ^ 2), ha'.1])
  have hr : closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hmem (x : M) : f x ≤ a' ↔ (x ∈ e.source → r ≤ ‖e x‖) := by
    by_cases hx : x ∈ e.source
    · rw [hfe hx, ← pow_le_pow_iff_left₀ hr₀ (norm_nonneg _) two_ne_zero, hr2]
      exact ⟨fun h _ ↦ by linarith, fun h ↦ by linarith [h hx]⟩
    · exact iff_of_true ((hsK x hx).trans ((le_max_left _ _).trans ha'.1)) fun h ↦ absurd h hx
  obtain ⟨g, H, hg⟩ := e.exists_homotopyRel_compl_singleton hbψ hψb hr
  rw [show {x | f x ≤ a'} = {x | x ∈ e.source → r ≤ ‖e x‖} from Set.ext hmem]
  exact ⟨g, H, fun x ↦ (hmem (g x)).2 (hg x)⟩

end TauCeti
