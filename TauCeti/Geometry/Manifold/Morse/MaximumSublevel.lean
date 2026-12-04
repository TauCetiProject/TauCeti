/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase.Twisted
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
has index `dim M` (`TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`): a global
maximum is a nondegenerate local maximum, hence of index `dim M`, hence `b`. This is the hypothesis
under which the component at the maximum of the DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`) detects the classes that do
not come from the critical points of lower index.

The sublevel set `{f ≤ a}` is then the Morse model of the lower skeleton of a base with a single top
cell centred at `b`. It contains every other critical point, and for a Serre fibration `p : E → M`
with fibre `F` over `b` the homology of `E` relative to the part over `{f ≤ a}` is the local
homology along `F` (`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`, whose acyclicity
hypothesis `TauCeti.TopCat.isZero_twistedHomology_complFiber_of_homotopyRel` supplies). So a class
of `E` lives over the fundamental class at `b` exactly when it does not come from the part of `E`
over the sublevel set (`TauCeti.TopCat.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`,
`TauCeti.LocalCoefficientSystem.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`), the
form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea for the sublevel filtration.

## Main results

* `TauCeti.exists_lt_forall_homotopyRel_sublevel`: below a nondegenerate strict maximum, the
  complement of the maximum deforms into the sublevel sets just below it, relative to them.
* `TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`: a Morse function on a
  compact manifold with a single critical point of index `dim M` has a strict maximum there.
* `TauCeti.TopCat.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`,
  `TauCeti.LocalCoefficientSystem.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`: a
  class of the total space of a Serre fibration lives over the fundamental class at the maximum
  exactly when it does not come from the part over a sublevel set just below the maximum, with
  constant and with local coefficients.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.6 and Lemma 2.9.
-/

public section

noncomputable section

universe u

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **A Morse function with a single critical point of top index has a strict maximum there.** Let
`f` be a Morse function on a compact manifold with a boundaryless finite-dimensional model, and `b`
a point such that every critical point of index `dim M` is `b`. Then `f x < f b` for every
`x ≠ b`: a global maximum is a nondegenerate local maximum, so its index is `dim M`. -/
theorem IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank [CompactSpace M]
    (hf : IsMorse I f)
    (huniq : ∀ x : criticalPoints I f, manifoldMorseIndex I f x = finrank ℝ E → (x : M) = b)
    {x : M} (hx : x ≠ b) : f x < f b := by
  -- Every global maximum is a critical point of index `dim M`, hence equal to `b`.
  have hmax {y : M} (hy : ∀ z, f z ≤ f y) : y = b := by
    have hcrit : y ∈ criticalPoints I f :=
      IsLocalMax.mem_criticalPoints (.of_forall hy) BoundarylessManifold.isInteriorPoint
    refine huniq ⟨y, hcrit⟩ ?_
    exact (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)).manifoldMorseIndex_eq_finrank_of_isLocalMax
        (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) BoundarylessManifold.isInteriorPoint
        (.of_forall hy)
  obtain ⟨m, -, hm⟩ :=
    isCompact_univ.exists_isMaxOn ⟨b, mem_univ b⟩ hf.contMDiff.continuous.continuousOn
  have hb : ∀ z, f z ≤ f b := hmax (fun z ↦ hm (mem_univ z)) ▸ fun z ↦ hm (mem_univ z)
  exact (hb x).lt_of_ne fun h ↦ hx (hmax fun z ↦ h ▸ hb z)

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

/-! ### Serre fibrations over a manifold with a nondegenerate strict maximum -/

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {b : M} {Y : _root_.TopCat.{u}} {p : Y ⟶ _root_.TopCat.of M}
  (hp : TopCat.serreFibrations p) (hf : Continuous f)
  (hfb : ∀ᶠ y in 𝓝 b, ContMDiffAt I 𝓘(ℝ) ∞ f y) (h : IsManifoldNondegenerateCriticalPoint I f b)
  (hmax : ∀ x ≠ b, f x < f b)
include hp hf hfb h hmax

/-- **Living over the fundamental class at a nondegenerate strict maximum through the sublevel
sets below it**: the form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea for the sublevel
filtration. Let `p : Y ⟶ M` be a Serre fibration over a compact Hausdorff manifold, and `f` a
continuous function on `M`, smooth near `b`, with a nondegenerate critical point at `b` which is a
strict global maximum. Then there is `a < f b` such that for every level `a'` with `a ≤ a' < f b`,
a class `α ∈ Hₖ(Y; N)` lives over the fundamental class at `b` exactly when it does not come from
the homology of the part of `Y` over the sublevel set `{f ≤ a'}`. -/
theorem TopCat.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range :
    ∃ a < f b, ∀ a' ∈ Ico a (f b), ∀ {R : Type*} [Ring R] (N : ModuleCat.{u} R) {k : ℕ}
      (α : ((_root_.TopCat.toSSet.obj Y).homology N k : ModuleCat.{u} R)),
      LivesOverFundamentalClass N p b α ↔
        α ∉ LinearMap.range (SSet.homologyMap (_root_.TopCat.toSSet.map
          (TopPair.ofSubset (X := Y) (p ⁻¹' {x | f x ≤ a'})).map) N k).hom := by
  obtain ⟨a, ha, hA⟩ := exists_lt_forall_homotopyRel_sublevel hf hfb h hmax
  exact ⟨a, ha, fun a' ha' _ _ N _ α ↦ livesOverFundamentalClass_iff_notMem_range_of_homotopyRel
    hp (fun hb ↦ not_le.2 ha'.2 hb) (hA a' ha') N α⟩

/-- **Living over the fundamental class at a nondegenerate strict maximum through the sublevel
sets below it, with local coefficients**: the form of Proposition 2.6 of
Barraud–Damian–Humilière–Oancea for the sublevel filtration over a base which need not be
orientable. Let `p : Y ⟶ M` be a Serre fibration over a compact Hausdorff manifold, and `f` a
continuous function on `M`, smooth near `b`, with a nondegenerate critical point at `b` which is a
strict global maximum. Then there is `a < f b` such that for every level `a'` with `a ≤ a' < f b`
and every local coefficient system `K` on `Y`, a class `α ∈ Hₖ(Y; K)` lives over the fundamental
class at `b` exactly when it does not come from the homology of the part of `Y` over the sublevel
set `{f ≤ a'}`. -/
theorem LocalCoefficientSystem.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range :
    ∃ a < f b, ∀ a' ∈ Ico a (f b), ∀ {R : Type*} [Ring R]
      (K : LocalCoefficientSystem.{_, u, u} R Y) {k : ℕ} (α : K.twistedHomology k),
      K.LivesOverFundamentalClass p b α ↔
        α ∉ LinearMap.range (twistedHomologyMap.{_, _, u}
          (TopPair.ofSubset (X := Y) (p ⁻¹' {x | f x ≤ a'})).map K k).hom := by
  obtain ⟨a, ha, hA⟩ := exists_lt_forall_homotopyRel_sublevel hf hfb h hmax
  exact ⟨a, ha, fun a' ha' _ _ K _ α ↦ livesOverFundamentalClass_iff_notMem_range_of_homotopyRel
    hp (fun hb ↦ not_le.2 ha'.2 hb) (hA a' ha') K α⟩

end TauCeti
