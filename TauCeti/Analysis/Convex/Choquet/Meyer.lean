/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Choquet.Uniqueness
import TauCeti.Analysis.Convex.Choquet.Basic

/-!
# The Choquet–Meyer theorem

Let `K` be a compact, convex and metrizable set in a real topological vector space whose continuous
linear functionals separate points, for instance a Hausdorff locally convex space. By Choquet's
theorem every point of `K` is the barycenter of a Borel probability measure on `K` carried by the
extreme points. The Choquet–Meyer theorem states that this measure is unique for every point
of `K` exactly when `K` is a Choquet simplex (`TauCeti.IsChoquetSimplex`).

## Main results

* `TauCeti.isChoquetSimplex_iff_existsUnique`: the **Choquet–Meyer theorem** for metrizable sets.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics 187, Cambridge
  University Press, 2011, Theorem 11.12, p. 182.
-/

public section

open MeasureTheory

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [SeparatingDual ℝ V]
  {K : Set V}

/-- **Choquet–Meyer theorem.** Let `K` be a compact, convex and metrizable set in a real space whose
continuous linear functionals separate points, for instance a Hausdorff locally convex space. Then
`K` is a Choquet simplex if and only if every point of `K` is the barycenter of exactly one Borel
probability measure on `K` carried by the extreme points of `K`. -/
theorem isChoquetSimplex_iff_existsUnique (hK : IsCompact K) (hKc : Convex ℝ K)
    [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] :
    IsChoquetSimplex K ↔ ∀ x : K, ∃! μ : Measure K, IsProbabilityMeasure μ ∧
      μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 ∧
        ∀ φ : StrongDual ℝ V, ∫ y, φ y.val ∂μ = φ x.val := by
  refine ⟨fun h x ↦ ?_, fun h ↦ isChoquetSimplex_of_forall_existsUnique hK hKc
    fun x hx ↦ h ⟨x, hx⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨-, μ, hμ, hμ₀, hμx⟩ := hK.exists_probabilityMeasure_barycenter_extremePoints x
  refine ⟨μ, ⟨hμ, hμ₀, hμx⟩, fun ν ⟨hν, hν₀, hνx⟩ ↦ ?_⟩
  exact h.eq_of_forall_integral_eq hK hKc (by simp only [measure_univ])
    (fun φ ↦ (hνx φ).trans (hμx φ).symm) hν₀ hμ₀

end TauCeti
