/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Quasiregularity on degenerate domains and targets

Two degenerate cases of `TauCeti.IsQuasiregularOn`:

* on the empty open set, every map is `K`-quasiregular exactly when `1 ≤ K`: all integrals over
  the empty set vanish, so the zero linear map is a weak derivative and all integrability and
  distortion conditions are vacuous;
* if the target `E` is a subsingleton, every map is constant and hence `K`-quasiregular for
  `1 ≤ K`.

## Main results

* `TauCeti.isQuasiregularOn_empty_iff`: `IsQuasiregularOn K (⊥ : Opens E) f ↔ 1 ≤ K`.
* `TauCeti.isQuasiregularOn_of_subsingleton`: `[Subsingleton E]` implies every map is
  `K`-quasiregular for `1 ≤ K`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : ℝ} {Ω : Opens E}

/-- A private constant-map instance, used only for the subsingleton case below; the public
constant-map API is separate. -/
private lemma isQuasiregularOn_const_aux (c : E) (hK : 1 ≤ K) :
    IsQuasiregularOn K Ω (fun _ : E => c) := by
  refine (isQuasiregularOn_iff (hasWeakFDerivOn_const (μ := volume) (Ω := Ω) c)).2 ?_
  refine ⟨hK, continuousOn_const, ?_, ?_⟩
  · by_cases hn : Module.finrank ℝ E = 0
    · have hconst : LocallyIntegrableOn (fun _ : E => (1 : ℝ)) (Ω : Set E) volume :=
        locallyIntegrableOn_const (μ := volume) (s := (Ω : Set E)) (1 : ℝ)
      simpa [hn] using hconst
    · have hzero : LocallyIntegrableOn (fun _ : E => (0 : ℝ)) (Ω : Set E) volume :=
        locallyIntegrableOn_zero
      simpa [zero_pow hn] using hzero
  · filter_upwards with _
    rw [norm_zero]
    rw [show ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 from rfl, LinearMap.det_zero]
    by_cases hn : Module.finrank ℝ E = 0
    · simpa [hn] using hK
    · rw [zero_pow hn]
      simp

/-- **Every map is quasiregular on the empty open set** exactly when `1 ≤ K`. -/
theorem isQuasiregularOn_empty_iff (f : E → E) :
    IsQuasiregularOn K (⊥ : Opens E) f ↔ 1 ≤ K := by
  constructor
  · exact IsQuasiregularOn.one_le
  · intro hK
    have hzero : HasWeakFDerivOn volume (⊥ : Opens E) (fun _ : E => (0 : E)) 0 :=
      hasWeakFDerivOn_zero
    have hcongr : (fun _ : E => (0 : E)) =ᵐ[volume.restrict (⊥ : Opens E)] f := by
      have hbot : ((⊥ : Opens E) : Set E) = (∅ : Set E) := rfl
      rw [hbot, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    have hweak : HasWeakFDerivOn volume (⊥ : Opens E) f 0 := hzero.congr_ae hcongr
    refine (isQuasiregularOn_iff hweak).2 ⟨hK, continuousOn_empty f, ?_, ?_⟩
    · by_cases hn : Module.finrank ℝ E = 0
      · have hconst : LocallyIntegrableOn (fun _ : E => (1 : ℝ))
            ((⊥ : Opens E) : Set E) volume :=
          locallyIntegrableOn_const (μ := volume) (s := ((⊥ : Opens E) : Set E)) (1 : ℝ)
        simpa [hn] using hconst
      · have hzero' : LocallyIntegrableOn (fun _ : E => (0 : ℝ))
            ((⊥ : Opens E) : Set E) volume :=
          locallyIntegrableOn_zero (μ := volume) (s := ((⊥ : Opens E) : Set E))
        simpa [zero_pow hn] using hzero'
    · have hbot : ((⊥ : Opens E) : Set E) = (∅ : Set E) := rfl
      rw [hbot, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot

/-- **Every map into a subsingleton is quasiregular** for `1 ≤ K`. -/
theorem isQuasiregularOn_of_subsingleton [Subsingleton E] (f : E → E) (hK : 1 ≤ K) :
    IsQuasiregularOn K Ω f := by
  have hconst : f = fun _ : E => f 0 := by
    funext x
    exact congrArg f (Subsingleton.elim x 0)
  rw [hconst]
  exact isQuasiregularOn_const_aux (f 0) hK

end TauCeti

end

end
