/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.CrossCovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Moments.Covariance.Basic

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

For a countable family of real variables `y s` that is jointly Gaussian with a real variable `W`,
`ProbabilityTheory.IsGaussianProcess.map_sub_mul_prodMk` gives the joint law of `W` and of the
residuals `y s - cov(W, y s) / Var(W) W`: it is a product measure.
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

variable {S : Type*}

/-- **Splitting off one Gaussian variable.** Let `W` and the family `y` be jointly Gaussian.
Then `W` is independent of the family of the `y s - a s W`, where `a s = cov[W, y s] / Var[W]`, or
`a s = 0` if `Var[W] = 0`. -/
theorem map_sub_mul_prodMk [Countable S] {W : Ω → ℝ} {y : S → Ω → ℝ}
    (h : IsGaussianProcess (fun o : Option S ↦ o.elim W y) P) :
    P.map (fun ω ↦ (fun s ↦ y s ω - cov[W, y s; P] / Var[W; P] * W ω, W ω)) =
      (P.map fun ω s ↦ y s ω - cov[W, y s; P] / Var[W; P] * W ω).prod
        (gaussianReal P[W] Var[W; P].toNNReal) := by
  classical
  have := h.isProbabilityMeasure
  have hWg : HasGaussianLaw W P := h.hasGaussianLaw_eval none
  have hyg (s : S) : HasGaussianLaw (y s) P := h.hasGaussianLaw_eval (some s)
  let Z (s : S) (ω : Ω) : ℝ := y s ω - cov[W, y s; P] / Var[W; P] * W ω
  have hZm (s : S) : AEMeasurable (Z s) P :=
    (hyg s).aemeasurable.sub (hWg.aemeasurable.const_mul _)
  have hZW : IsGaussianProcess (Sum.elim Z fun _ : Unit ↦ W) P := by
    refine h.of_isGaussianProcess fun i ↦ ?_
    rcases i with s | u
    · exact ⟨{none, some s},
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨some s, by simp⟩ -
          (cov[W, y s; P] / Var[W; P]) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨none, by simp⟩,
        fun ω ↦ by simp [Z]⟩
    · exact ⟨{none}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨none, by simp⟩,
        fun ω ↦ by simp⟩
  have hc (s : S) : cov[fun ω ↦ cov[W, y s; P] / Var[W; P] * W ω, W; P] = cov[W, y s; P] := by
    rw [covariance_const_mul_left, covariance_self hWg.aemeasurable]
    exact div_mul_cancel_of_imp fun hW ↦ sq_nonpos_iff _ |>.1 <|
      (sq_covariance_le_variance_mul_variance hWg.memLp_two (hyg s).memLp_two).trans_eq
        (mul_eq_zero_of_left hW _)
  have hind := hZW.indepFun_of_covariance_eq_zero hZm (fun _ ↦ hWg.aemeasurable) fun s _ ↦ by
    rw [covariance_fun_sub_left (hyg s).memLp_two (hWg.memLp_two.const_mul _) hWg.memLp_two,
      hc, covariance_comm, sub_self]
  have hind' : IndepFun (fun ω s ↦ Z s ω) W P :=
    hind.comp (ψ := fun w : Unit → ℝ ↦ w ()) measurable_id (measurable_pi_apply _)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval hZm)
    hWg.aemeasurable).1 hind', hWg.map_eq_gaussianReal]

end ProbabilityTheory.IsGaussianProcess
