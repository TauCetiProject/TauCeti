/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.Weight

/-!
# Weighting measures after extending coefficients

A weight factoring through a finite discrete quotient gives a sum of weighted integrals over
the fibers. Continuous coefficient maps transport the weight and the test together.
-/

public noncomputable section

open ContinuousMap

namespace AbstractMeasure

variable {X O K : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K]
  {B : ℝ} (j : O →+* K) (μ : D(X, O)) (hj : ∀ a, ‖j a‖ ≤ B)

/-- A finite weight integrates as the sum of the weighted integrals over the fibers
of the quotient. -/
theorem weight_extendCoefficients_apply_eq_sum {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcont : Continuous j) (q : C(X, A)) (g : A → K)
    (f : C(X, O)) :
    weight ((equivFnOfDiscrete.symm g).comp q) (extendCoefficients j hj μ)
        ((⟨j, hcont⟩ : C(O, K)).comp f) =
      ∑ a, g a * j (weight (q.fiberIndicator a) μ f) := by
  classical
  let i : C(O, K) := ⟨j, hcont⟩
  have htest : (equivFnOfDiscrete.symm g).comp q * i.comp f =
      ∑ a, g a • i.comp (q.fiberIndicator a * f) := by
    ext x
    simp [i, ite_mul, apply_ite j]
  simp only [weight_apply, htest, map_sum, map_smul, extendCoefficients_apply_comp, smul_eq_mul, i]

/-- A continuous coefficient map transports both the weight and the test of an extended
measure. The maps out of the original coefficient ring must be uniformly bounded. -/
theorem map_weight_extendCoefficients_apply {L : Type*} [NormedCommRing L] [CompleteSpace L]
    [IsUltrametricDist L] (k : K →+* L) (hkc : Continuous k) {B' : ℝ}
    (hkj : ∀ a, ‖k (j a)‖ ≤ B') (g f : C(X, K)) :
    k (weight g (extendCoefficients j hj μ) f) =
      weight ((⟨k, hkc⟩ : C(K, L)).comp g) (extendCoefficients (k.comp j) hkj μ)
        ((⟨k, hkc⟩ : C(K, L)).comp f) := by
  rw [weight_apply, weight_apply, map_extendCoefficients_apply j μ hj k hkc hkj]
  congr 1
  ext x
  simp

end AbstractMeasure
