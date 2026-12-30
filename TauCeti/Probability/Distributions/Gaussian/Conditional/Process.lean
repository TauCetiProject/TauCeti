/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Moments.CrossCovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Regression of a Gaussian process on a Gaussian vector

Let the process `X t`, with values in `EuclideanSpace ℝ ι`, be jointly Gaussian with a random vector
`V`. If every `X t` is uncorrelated with `V`, then the whole process is independent of `V`
(`ProbabilityTheory.IsGaussianProcess.indepFun_of_hasCrossCov_zero`). Hence, if `Σ` is the
covariance matrix of `V` and the cross-covariance matrix of `X t` with `V` is `R t * Σ`, then the
residual process `X t - R t V` is independent of `V`
(`ProbabilityTheory.IsGaussianProcess.indepFun_sub_toEuclideanLin`): it carries the conditional law
of the process given `V`, at all indices simultaneously.

For a process indexed by a finite set, `ProbabilityTheory.HasGaussianLaw.indepFun_sub_affineMap` is
the corresponding statement for a Gaussian vector.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.IsGaussianProcess

variable {T Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {X : T → Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}

/-- **A Gaussian process uncorrelated with a Gaussian vector is independent of it.** If the process
`X` and the vector `V` are jointly Gaussian and each `X t` has cross-covariance `0` with `V`, then
the family `(X t)ₜ` is independent of `V`. -/
theorem indepFun_of_hasCrossCov_zero (h : IsGaussianProcess (fun t ω ↦ (X t ω, V ω)) P)
    (h0 : ∀ t, HasCrossCov P (X t) V 0) : IndepFun (fun ω t ↦ X t ω) V P := by
  have := h.isProbabilityMeasure
  obtain hT | ⟨⟨t₁⟩⟩ := isEmpty_or_nonempty T
  · rw [show (fun ω t ↦ X t ω) = fun _ ↦ isEmptyElim from funext fun ω ↦ funext isEmptyElim]
    exact indepFun_const_left _ V
  -- The coordinates of `X` and `V` form one real Gaussian process.
  have hG : IsGaussianProcess
      (Sum.elim (fun (p : T × ι) ω ↦ X p.1 ω p.2) fun j ω ↦ V ω j) P := by
    refine h.of_isGaussianProcess ?_
    rintro (⟨t, i⟩ | j)
    · exact ⟨{t}, (EuclideanSpace.proj i).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (.proj ⟨t, by simp⟩)), fun ω ↦ rfl⟩
    · exact ⟨{t₁}, (EuclideanSpace.proj j).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (.proj ⟨t₁, by simp⟩)), fun ω ↦ rfl⟩
  have hind := hG.indepFun_of_covariance_eq_zero (fun p ↦ hG.aemeasurable (.inl p))
    (fun j ↦ hG.aemeasurable (.inr j)) fun p j ↦ by simpa using (h0 p.1).covariance_eval p.2 j
  exact hind.comp (φ := fun z t ↦ WithLp.toLp 2 fun i ↦ z (t, i)) (ψ := WithLp.toLp 2)
    (by fun_prop) (by fun_prop)

/-- **Regression of a Gaussian process on a Gaussian vector.** Let the process `X` and the vector
`V` be jointly Gaussian, let `S` be the covariance matrix of `V`, and let `R t` be matrices such
that `X t` and `V` have the cross-covariance matrix `R t * S`. Then the residuals `X t - R t V`, as
a family indexed by `t`, are independent of `V`. The matrix `S` may be singular. -/
theorem indepFun_sub_toEuclideanLin (h : IsGaussianProcess (fun t ω ↦ (X t ω, V ω)) P)
    {S : Matrix κ κ ℝ} (hS : HasCrossCov P V V S) {R : T → Matrix ι κ ℝ}
    (hR : ∀ t, HasCrossCov P (X t) V (R t * S)) :
    IndepFun (fun ω t ↦ X t ω - (R t).toEuclideanLin (V ω)) V P := by
  have := h.isProbabilityMeasure
  have hL2 (t : T) := (h.hasGaussianLaw_eval t).fst.memLp_two
  have hV (t : T) := (h.hasGaussianLaw_eval t).snd.memLp_two
  refine indepFun_of_hasCrossCov_zero ?_ fun t ↦ ?_
  · exact h.comp_left fun t ↦ ((ContinuousLinearMap.fst ℝ _ _) -
      (LinearMap.toContinuousLinearMap (R t).toEuclideanLin).comp (.snd ℝ _ _)).prod (.snd ℝ _ _)
  · simpa using (hR t).sub_left (hL2 t) (Matrix.memLp_toEuclideanLin (R t) (hV t)) (hV t)
      (hS.map_left (R t))

end ProbabilityTheory.IsGaussianProcess
