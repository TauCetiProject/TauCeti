/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
import TauCeti.Probability.RandomMeasure.CountLaw

/-!
# Stationary point processes

A point process `N : Ω → PointMeasure G` on a topological additive group `G`, defined on a
probability space `(Ω, P)`, is *stationary* if its law `P.map N` is invariant under every
translation `ξ ↦ x +ᵥ ξ`, where `(x +ᵥ ξ)(B) = ξ(B + x)`. Equivalently, `x +ᵥ N` has the law of
`N` for every `x`.

Since the joint count laws on finite families of relatively compact windows determine the law of
a point process, stationarity can be tested on them: `N` is stationary exactly when, for every
finite family of measurable windows `A₁, …, Aₙ` with compact closures and every `x`, the counts
`(N(A₁ + x), …, N(Aₙ + x))` have the same joint law as `(N(A₁), …, N(Aₙ))`. The test needs
neither disjoint windows nor a probability measure: an almost everywhere measurable process on a
finite measure space and a σ-compact group suffice. Invariance of the law of the total count
alone is not enough: the one-point process at a uniform point of `[0, 1]` has total count `1`
under every translation, but its count on `[0, 1]` is `1` and on `[5, 6]` it is `0`.

## Main definitions

* `TauCeti.Probability.IsStationary P N`: the law of `N` under `P` is invariant under all
  translations.

## Main results

* `TauCeti.Probability.isStationary_iff_map_vadd`: `N` is stationary iff `x +ᵥ N` has the law of
  `N` for every `x`.
* `TauCeti.Probability.isStationary_iff_forall_map_count`: stationarity in terms of the joint
  count laws on finite families of relatively compact windows.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (8.1), p. 69, and Definition 8.1, p. 70.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Lemma 6.1.17, p. 302.
-/

public section

open MeasureTheory Set

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω]
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G]

/-- A point process `N` on `(Ω, P)` is *stationary* if its law `P.map N` is invariant under every
translation of point measures. -/
def IsStationary (P : Measure Ω) (N : Ω → PointMeasure G) : Prop :=
  VAddInvariantMeasure G (PointMeasure G) (P.map N)

theorem isStationary_def (P : Measure Ω) (N : Ω → PointMeasure G) :
    IsStationary P N ↔ VAddInvariantMeasure G (PointMeasure G) (P.map N) :=
  Iff.rfl

/-- An almost everywhere measurable point process is stationary exactly when each translate
`x +ᵥ N` has the law of `N`. -/
theorem isStationary_iff_map_vadd {P : Measure Ω} {N : Ω → PointMeasure G}
    (hN : AEMeasurable N P) :
    IsStationary P N ↔ ∀ x : G, P.map (fun ω => x +ᵥ N ω) = P.map N := by
  have hmap (x : G) : (P.map N).map (x +ᵥ ·) = P.map (fun ω => x +ᵥ N ω) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_const_vadd x).aemeasurable hN
  refine ⟨fun h x => ?_, fun h => ⟨fun x s hs => ?_⟩⟩
  · have : VAddInvariantMeasure G (PointMeasure G) (P.map N) := h
    rw [← hmap, MeasureTheory.map_vadd]
  · rw [← Measure.map_apply (measurable_const_vadd x) hs, hmap, h]

/-- **Stationarity in terms of window counts.** An almost everywhere measurable point process on
a finite measure space and a σ-compact group is stationary exactly when, for every finite family
of measurable windows `Aᵢ` with compact closures and every `x`, the translated counts
`N(Aᵢ + x)` have the same joint law as the counts `N(Aᵢ)`. -/
theorem isStationary_iff_forall_map_count [SigmaCompactSpace G] {P : Measure Ω}
    [IsFiniteMeasure P] {N : Ω → PointMeasure G} (hN : AEMeasurable N P) :
    IsStationary P N ↔
      ∀ (n : ℕ) (A : Fin n → Set G) (x : G),
        (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
          P.map (fun ω i => (N ω).count ((· + x) '' A i)) =
            P.map (fun ω i => (N ω).count (A i)) := by
  rw [isStationary_iff_map_vadd hN]
  -- The translated counts of `N` are the counts of the translate `x +ᵥ N`.
  have hcount (n : ℕ) (A : Fin n → Set G) (x : G) :
      (fun ω i => (N ω).count ((· + x) '' A i)) = fun ω i => (x +ᵥ N ω).count (A i) :=
    funext fun ω => funext fun i => (PointMeasure.count_vadd x (N ω) (A i)).symm
  refine ⟨fun h n A x hA => ?_, fun h x => ?_⟩
  · have hF : Measurable fun (ξ : PointMeasure G) i => ξ.count (A i) :=
      Measurable.of_eval fun i => PointMeasure.measurable_count (hA i).1
    have hx : AEMeasurable (fun ω => x +ᵥ N ω) P := (measurable_const_vadd x).comp_aemeasurable hN
    rw [hcount, ← Function.comp_def (fun (ξ : PointMeasure G) i => ξ.count (A i)),
      ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hx, h x,
      AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hN, Function.comp_def]
  · exact PointMeasure.map_eq_of_forall_map_count_eq
      ((measurable_const_vadd x).comp_aemeasurable hN) hN
      fun n A hA _ => by rw [← hcount, h n A x hA]

end TauCeti.Probability
