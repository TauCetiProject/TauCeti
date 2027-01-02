/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Constant maps are quasiregular

A constant map of a Euclidean domain has weak derivative zero and is continuous, so it is
`K`-quasiregular exactly when `1 ≤ K`. This is the basic constant-map instance of
`TauCeti.IsQuasiregularOn`; `1`-quasiregularity of the identity is in
`TauCeti.Analysis.Quasiregular.Euclidean`.

## Main results

* `TauCeti.isQuasiregularOn_const_iff`: a constant map is `K`-quasiregular on `Ω` exactly when
  `1 ≤ K`.
* `TauCeti.isQuasiregularOn_const`: the corresponding instance for `1 ≤ K`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : ℝ} {Ω : Opens E}

/-- **A constant map is `K`-quasiregular exactly when `1 ≤ K`.** The weak derivative is the zero
linear map, which is continuous, locally integrable after taking powers, and satisfies the
distortion inequality trivially. -/
theorem isQuasiregularOn_const_iff (c : E) :
    IsQuasiregularOn K Ω (fun _ : E => c) ↔ 1 ≤ K := by
  constructor
  · exact IsQuasiregularOn.one_le
  · intro hK
    refine (isQuasiregularOn_iff
      (hasWeakFDerivOn_const (μ := volume) (Ω := Ω) c)).2 ?_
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

/-- A constant map is `K`-quasiregular on `Ω` for every `1 ≤ K`. -/
theorem isQuasiregularOn_const (c : E) (hK : 1 ≤ K) :
    IsQuasiregularOn K Ω (fun _ : E => c) :=
  (isQuasiregularOn_const_iff c).2 hK

end TauCeti

end

end
