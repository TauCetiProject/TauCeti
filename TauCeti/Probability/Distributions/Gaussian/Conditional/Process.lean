/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.Moments.CrossCovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Independence.CondVar

/-!
# Regression of a Gaussian process on a Gaussian vector or on its own variables

Let the process `X t`, with values in `EuclideanSpace ℝ ι`, be jointly Gaussian with a random vector
`V`. If every `X t` is uncorrelated with `V`, then the whole process is independent of `V`
(`ProbabilityTheory.IsGaussianProcess.indepFun_of_hasCrossCov_zero`). Hence, if `Σ` is the
covariance matrix of `V` and the cross-covariance matrix of `X t` with `V` is `R t * Σ`, then the
residual process `X t - R t V` is independent of `V`
(`ProbabilityTheory.IsGaussianProcess.indepFun_sub_toEuclideanLin`): it carries the conditional law
of the process given `V`, at all indices simultaneously.

For a process indexed by a finite set, `ProbabilityTheory.HasGaussianLaw.indepFun_sub_affineMap` is
the corresponding statement for a Gaussian vector.

A real Gaussian process can also be conditioned on an arbitrary, possibly infinite, family
`(X s)`, `s ∈ S`, of its own variables, provided that the regression of `X t` on the family is a
finite linear combination `∑ s, c s * X s`, that is, the residual `X t - ∑ s, c s * X s` is
uncorrelated with every `X s`, `s ∈ S`. Then the residual is independent of the family
(`ProbabilityTheory.IsGaussianProcess.indepFun_sub_finsuppSum`), which gives the conditional mean
and the constant conditional variance
(`ProbabilityTheory.IsGaussianProcess.condExp_condVar_ae_eq`).
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.IsGaussianProcess

section Vector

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

end Vector

section Scalar

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}

/-- **Uncorrelated residuals are independent of the process.** Let `X` be a real Gaussian process
and let `e = X t - ∑ s, c s * X s` be the residual of `X t` with respect to a finite linear
combination of the variables of the process. If `e` is uncorrelated with every `X s`, `s ∈ S`, then
`e` is independent of the family `(X s)`, `s ∈ S`, which may be infinite. -/
theorem indepFun_sub_finsuppSum (hX : IsGaussianProcess X P) (t : T) (S : Set T) (c : T →₀ ℝ)
    (h0 : ∀ s ∈ S, cov[fun ω ↦ X t ω - c.sum fun s a ↦ a * X s ω, X s; P] = 0) :
    IndepFun (fun ω ↦ X t ω - c.sum fun s a ↦ a * X s ω) (fun ω (s : S) ↦ X s ω) P := by
  classical
  have hG : IsGaussianProcess (Sum.elim
      (fun (_ : Unit) ω ↦ X t ω - c.sum fun s a ↦ a * X s ω) fun (s : S) ω ↦ X s ω) P := by
    refine hX.of_isGaussianProcess ?_
    rintro (_ | s)
    · refine ⟨insert t c.support, .proj ⟨t, by simp⟩ -
        ∑ s : c.support, c s • .proj ⟨s, by simp⟩, fun ω ↦ ?_⟩
      simp [Finsupp.sum, Finset.sum_attach c.support fun s ↦ c s * X s ω]
    · exact ⟨{s.val}, .proj ⟨s, by simp⟩, fun ω ↦ rfl⟩
  exact (hG.indepFun_of_covariance_eq_zero (fun u ↦ hG.aemeasurable (.inl u))
    (fun s ↦ hG.aemeasurable (.inr s)) fun _ s ↦ h0 s s.property).comp
    (measurable_pi_apply ()) measurable_id

/-- **Conditioning a Gaussian process on an arbitrary set of its variables.** Let `X` be a real
Gaussian process, `S` a set of indices, and `∑ s, c s * X s` a finite linear combination of the
variables with index in `S` such that the residual `e = X t - ∑ s, c s * X s` is uncorrelated with
every `X s`, `s ∈ S`. Then, given the whole family `(X s)`, `s ∈ S`, the conditional mean of `X t`
is `∑ s, c s * X s + E e` and its conditional variance is the constant `Var e`. -/
theorem condExp_condVar_ae_eq (hX : IsGaussianProcess X P) (t : T) {S : Set T}
    (hm : ∀ s ∈ S, Measurable (X s)) {c : T →₀ ℝ} (hc : ↑c.support ⊆ S)
    (h0 : ∀ s ∈ S, cov[fun ω ↦ X t ω - c.sum fun s a ↦ a * X s ω, X s; P] = 0) :
    P[X t | MeasurableSpace.comap (fun ω (s : S) ↦ X s ω) inferInstance] =ᵐ[P]
        (fun ω ↦ (c.sum fun s a ↦ a * X s ω) +
          ∫ ω', (X t ω' - c.sum fun s a ↦ a * X s ω') ∂P) ∧
      Var[X t; P | MeasurableSpace.comap (fun ω (s : S) ↦ X s ω) inferInstance] =ᵐ[P]
        fun _ ↦ Var[fun ω ↦ X t ω - c.sum fun s a ↦ a * X s ω; P] := by
  have := hX.isProbabilityMeasure
  have hind := (IndepFun_iff_Indep _ _ _).1 (hX.indepFun_sub_finsuppSum t S c h0)
  have hle : MeasurableSpace.comap (fun ω (s : S) ↦ X s ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.2 fun s : S ↦ hm s s.property).comap_le
  have hXt : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  have hY : AEStronglyMeasurable[MeasurableSpace.comap (fun ω (s : S) ↦ X s ω) inferInstance]
      (fun ω ↦ c.sum fun s a ↦ a * X s ω) P :=
    (Finset.measurable_sum _ fun s hs ↦ (((measurable_pi_apply (⟨s, hc hs⟩ : S)).comp
      (comap_measurable fun ω (s : S) ↦ X s ω)).const_mul _)).aestronglyMeasurable
  have hres := (comap_measurable
    (fun ω ↦ X t ω - c.sum fun s a ↦ a * X s ω)).aestronglyMeasurable (μ := P)
  exact hind.condExp_condVar_ae_eq_of_sub hle hY hres hXt

end Scalar

end ProbabilityTheory.IsGaussianProcess
