/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.LpSeries
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Bochner

/-!
# Steinhaus series of projection families

For orthogonal idempotents with densely spanning ranges, two finite estimates on a
dense set of inputs suffice for unconditional reconstruction and two-sided bounds
on the full randomized series. The upper estimate compares the random sum with
the input, while the reverse estimate need only control the selected partial sum.
This formulation accommodates estimates proved on a dense Fourier core.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.5.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.ProjectionFamily

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (D : ProjectionFamily ι ℂ E) {p : ℝ} {A B : ℝ≥0}

/-- For a fixed finite selection of projections, Steinhaus estimates tested on a
dense range hold for every input. -/
theorem steinhausMoment_bounds_of_denseRange {U : Type*} {u : U → E}
    {s : Finset ι} {n : ℕ} (e : s ≃ Fin n) (hu : DenseRange u) (hp : 1 ≤ p)
    (h : ∀ y, steinhausMoment p (fun j ↦ D.component (e.symm j) (u y)) ≤ A * ‖u y‖ ∧
      ‖∑ j, D.component (e.symm j) (u y)‖ ≤
        B * steinhausMoment p (fun j ↦ D.component (e.symm j) (u y))) (x : E) :
    let M := steinhausMoment p (fun j ↦ D.component (e.symm j) x)
    M ≤ A * ‖x‖ ∧ ‖D.partialSum s x‖ ≤ B * M := by
  let k (j : Fin n) : ι := e.symm j
  have hc : Continuous (fun v ↦ steinhausMoment p (fun j ↦ D.component (k j) v)) :=
    (continuous_steinhausMoment hp _).comp (continuous_pi fun j ↦ (D.component (k j)).continuous)
  refine hu.induction_on x (IsClosed.inter (isClosed_le hc (continuous_const.mul continuous_norm))
    (isClosed_le (D.partialSum s).continuous.norm (continuous_const.mul hc))) fun y ↦ ?_
  have he : ∑ j, D.component (k j) (u y) = D.partialSum s (u y) := by
    unfold k
    rw [Equiv.sum_comp e.symm (fun i : s ↦ D.component i (u y)),
      Finset.sum_coe_sort s (fun i ↦ D.component i (u y)), partialSum_apply]
  exact ⟨(h y).1, he ▸ (h y).2⟩

/-- For a projection family with densely spanning ranges, two-sided finite Steinhaus
estimates on a dense test set imply unconditional reconstruction and convergence of
the independently randomized series in Bochner `Lᵖ`, with the same constants on any
realization of the phases. -/
theorem unconditional_and_exists_hasSum_of_steinhausMoment_bounds [CompleteSpace E]
    {U Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    [Fact (1 ≤ ENNReal.ofReal p)] {a : ι → Lp ℂ (.ofReal p) ν}
    (ha : ∀ i, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ))
    (hd : Dense D.finiteSumsOfRanges) {u : U → E} (hu : DenseRange u)
    (h : ∀ {n : ℕ} (k : Fin n → ι), Function.Injective k → ∀ y,
      steinhausMoment p (fun j ↦ D.component (k j) (u y)) ≤ A * ‖u y‖ ∧
      ‖∑ j, D.component (k j) (u y)‖ ≤
        B * steinhausMoment p (fun j ↦ D.component (k j) (u y))) :
    D.Unconditional ∧ ∀ x : E, ∃ F : Lp E (.ofReal p) ν,
      HasSum (fun i ↦ (toSpanSingleton ℂ (D.component i x)).compLp (a i)) F ∧
        ‖F‖ ≤ A * ‖x‖ ∧ ‖x‖ ≤ B * ‖F‖ := by
  have hp := ENNReal.one_le_ofReal.mp (Fact.out : 1 ≤ ENNReal.ofReal p)
  have hb (s : Finset ι) (x : E) :
      let M := ‖∑ i ∈ s, (toSpanSingleton ℂ (D.component i x)).compLp (a i)‖
      M ≤ A * ‖x‖ ∧ ‖D.partialSum s x‖ ≤ B * M := by
    simp only [hr.norm_sum_toSpanSingleton_compLp s.equivFin (fun i _ ↦ ha i)
      (fun i ↦ D.component i x)]
    exact D.steinhausMoment_bounds_of_denseRange s.equivFin hu hp
      (h _ (Subtype.val_injective.comp s.equivFin.symm.injective)) x
  have hD := D.unconditional_of_dense_of_two_sided_bound hd
    (A := A) (B := B) (fun s x ↦ (hb s x).1) (fun s x ↦ (hb s x).2)
  have := hr.independent.isProbabilityMeasure
  refine ⟨hD, fun x ↦ hD.exists_hasSum_compLp_toSpanSingleton
    (l := Filter.atTop) id Filter.tendsto_id a
    (G := Lp.const _ ν (1 : ℝ)) ?_ x (fun s ↦ (hb s x).1) (fun s ↦ (hb s x).2)⟩
  intro i
  filter_upwards [ha i, Lp.coeFn_const (.ofReal p) ν (1 : ℝ)] with ω hω h1
  rw [hω, h1]
  simp

end TauCeti.ProjectionFamily
