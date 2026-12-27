/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.DirectedLandscape.Basic

/-!
# Joint laws on disjoint time intervals

One observation per interval gives a product of shifted and scaled GUE Tracy–Widom laws.
Each interval can have its own shear with the parabolic correction of Dauvergne, Ortmann
and Virág, *The directed landscape*, Lemma 10.2(iv). The intervals may share endpoints.
-/

public section

open MeasureTheory ProbabilityTheory Set Function

namespace TauCeti.IsDirectedLandscape

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → C(ForwardPair ℝ, ℝ)}
  {s t : ι → ℝ}

/-- Slice independence extends from the finite families in the definition to arbitrary
families of time intervals with pairwise disjoint interiors. -/
theorem iIndepFun_costSlice_of_pairwise (hL : IsDirectedLandscape P L)
    (hst : ∀ i, s i < t i) (hd : Pairwise (Disjoint on fun i ↦ Ioo (s i) (t i))) :
    iIndepFun (fun i ω ↦ costSlice (hst i) (L ω)) P := by
  refine iIndepFun_iff_finset.mpr fun u ↦ ?_
  let e := (Fintype.equivFin ↥u).symm
  have he : Injective (fun j ↦ (e j : ι)) := Subtype.val_injective.comp e.injective
  exact iIndepFun.of_precomp e.surjective
    (hL.iIndepFun_costSlice (fun j ↦ s (e j)) (fun j ↦ t (e j)) (fun j ↦ hst (e j))
      fun _ _ hij ↦ hd (he.ne hij))

/-- The joint law of one observation per interval with pairwise disjoint interiors.
The slopes of the corrected skew transformations may vary independently. -/
theorem hasLaw_infinitePi_skew (hL : IsDirectedLandscape P L) (c x y : ι → ℝ)
    (hst : ∀ i, s i < t i) (hd : Pairwise (Disjoint on fun i ↦ Ioo (s i) (t i))) :
    HasLaw (fun ω i ↦ L ω ⟨((x i + c i * s i, s i), (y i + c i * t i, t i)), hst i⟩ +
        ((y i - x i + c i * (t i - s i)) ^ 2 - (y i - x i) ^ 2) / (t i - s i))
      (Measure.infinitePi fun i ↦ tracyWidomTwoMeasure.map fun T ↦
        (t i - s i) ^ (1 / 3 : ℝ) * T - (y i - x i) ^ 2 / (t i - s i)) P := by
  have hi := hL.iIndepFun_costSlice_of_pairwise hst hd
  refine iIndepFun.hasLaw_infinitePi (fun i ↦ hL.hasLaw_skew (c i) (x i) (y i) (hst i)) ?_ ?_
  · simpa only [Function.comp_def, costSlice_apply] using
      hi.comp (fun i S ↦ S (x i + c i * s i, y i + c i * t i) +
        ((y i - x i + c i * (t i - s i)) ^ 2 - (y i - x i) ^ 2) / (t i - s i)) fun _ ↦
        (ContinuousMap.measurable_eval _).add_const _
  · refine Measurable.aemeasurable (Measurable.of_eval fun i ↦ ?_)
    exact ((ContinuousMap.measurable_eval _).comp hL.measurable).add_const _

end TauCeti.IsDirectedLandscape
