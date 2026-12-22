/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase.Twisted
public import TauCeti.Geometry.Manifold.Morse.MaximumSublevel

/-!
# Serre fibrations over a manifold with a nondegenerate strict maximum

Let `f` be a continuous function on a compact Hausdorff manifold `M` with a boundaryless
finite-dimensional model, smooth near `b`, with a nondegenerate critical point at `b` which is a
strict global maximum. The sublevel set `{f ≤ a}` just below `f b` is then the Morse model of the
lower skeleton of a base with a single top cell centred at `b`: the complement of `b` deforms into
it relative to it (`TauCeti.exists_lt_forall_homotopyRel_sublevel`). It contains every other
critical point, and for a Serre fibration `p : E → M` with fibre `F` over `b` the homology of `E`
relative to the part over `{f ≤ a}` is the local homology along `F`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`, whose acyclicity hypothesis
`TauCeti.TopCat.isZero_twistedHomology_complFiber_of_homotopyRel` supplies). So a class of `E`
lives over the fundamental class at `b` exactly when it does not come from the part of `E` over the
sublevel set, the form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea for the sublevel
filtration.

By `TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`, this applies to a Morse
function whose only critical point of index `dim M` is `b`. This is the hypothesis under which the
component at the maximum of the DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`) detects the classes that do
not come from the critical points of lower index.

## Main results

* `TauCeti.TopCat.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`,
  `TauCeti.LocalCoefficientSystem.exists_lt_forall_livesOverFundamentalClass_iff_notMem_range`: a
  class of the total space of a Serre fibration lives over the fundamental class at the maximum
  exactly when it does not come from the part over a sublevel set just below the maximum, with
  constant and with local coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.6 and Lemma 2.9.
-/

public section

noncomputable section

universe u

open Set Topology
open scoped ContDiff Manifold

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
