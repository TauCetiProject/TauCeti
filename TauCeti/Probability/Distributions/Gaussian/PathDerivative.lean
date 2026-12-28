/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit

/-!
# Path derivatives of Gaussian processes

Let `X` be a Gaussian process indexed by a real normed space `E` whose paths are almost surely
differentiable at each point of a set `U`. The derivative at a given point is an almost sure limit
of difference quotients, so

* the values of `X` and its directional derivatives at the points of `U` are jointly Gaussian
  (`ProbabilityTheory.IsGaussianProcess.sumElim_fderiv`);
* the covariance of `X s` with a random variable `Z` that is jointly Gaussian with `X` is
  differentiable in `s`, and its derivative is the covariance of `Z` with the derivative of `X`
  (`ProbabilityTheory.IsGaussianProcess.exists_hasFDerivAt_covariance`).

The exceptional null set may depend on the point, no regularity of the derivative is required, and
no domination hypothesis is needed to differentiate the covariance: almost sure convergence of
Gaussian variables implies convergence of their covariances. These facts supply the joint law of a
smooth Gaussian field and its gradient, on which the Kac–Rice formulas depend.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, §1.4.2.
-/

public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **A Gaussian process and its derivative are jointly Gaussian.** If the paths of a Gaussian
process `X` have almost surely the derivative `X' t ω` at each point `t` of a set `U`, then the
values of `X` together with the directional derivatives `X' t ω v`, for `t ∈ U` and all directions
`v`, form a Gaussian process. -/
theorem sumElim_fderiv [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {X : E → Ω → F} (hX : IsGaussianProcess X P)
    {U : Set E} {X' : E → Ω → E →L[ℝ] F}
    (hd : ∀ t ∈ U, ∀ᵐ ω ∂P, HasFDerivAt (X · ω) (X' t ω) t) :
    IsGaussianProcess (Sum.elim X fun (p : U × E) ω ↦ X' p.1 ω p.2) P := by
  classical
  -- Replace the derivatives by difference quotients of step `c⁻¹`.
  refine isGaussianProcess_of_ae_tendsto (l := atTop) (X := fun c : ℝ ↦ Sum.elim X
    fun (p : U × E) ω ↦ c • (X (p.1 + c⁻¹ • p.2) ω - X p.1 ω)) (fun c ↦ ?_) ?_
  · refine hX.of_isGaussianProcess ?_
    rintro (t | ⟨t, v⟩)
    · exact ⟨{t}, .proj ⟨t, by simp⟩, fun ω ↦ rfl⟩
    · exact ⟨{t.val + c⁻¹ • v, t.val},
        c • (.proj ⟨t.val + c⁻¹ • v, by simp⟩ - .proj ⟨t.val, by simp⟩), fun ω ↦ rfl⟩
  · rintro (t | ⟨t, v⟩)
    · exact .of_forall fun ω ↦ tendsto_const_nhds
    · filter_upwards [hd t t.property] with ω hω using hω.lim_real v

/-- **The derivative of the covariance of a Gaussian process.** Let the real Gaussian process `X`
and the random variable `Z` be jointly Gaussian, and let the paths of `X` have almost surely the
derivative `X'` at `t`. Then `s ↦ cov(X s, Z)` is differentiable at `t`, and its derivative in the
direction `v` is `cov(X' v, Z)`. -/
theorem exists_hasFDerivAt_covariance {X : E → Ω → ℝ} {Z : Ω → ℝ}
    (hXZ : IsGaussianProcess (fun t ω ↦ (X t ω, Z ω)) P) {t : E} {X' : Ω → E →L[ℝ] ℝ}
    (hd : ∀ᵐ ω ∂P, HasFDerivAt (X · ω) (X' ω) t) :
    ∃ C : E →L[ℝ] ℝ, (∀ v, C v = cov[fun ω ↦ X' ω v, Z; P]) ∧
      HasFDerivAt (fun s ↦ cov[X s, Z; P]) C t := by
  have := hXZ.isProbabilityMeasure
  classical
  -- The values of `X`, the derivatives `X' v` and `Z` are jointly Gaussian.
  have hW := hXZ.sumElim_fderiv (U := {t}) (X' := fun _ ω ↦ (X' ω).prod 0) fun s hs ↦ by
    rw [Set.mem_singleton_iff.1 hs]
    filter_upwards [hd] with ω hω using hω.prodMk (hasFDerivAt_const (Z ω) t)
  have hV (v : E) : HasGaussianLaw (fun ω ↦ (X' ω v, Z ω)) P :=
    (hW.hasGaussianLaw_prodMk (s := .inr (⟨t, rfl⟩, v)) (t := .inl t)).map_fun
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ _ _)))
  have hZ : MemLp Z 2 P := (hV 0).snd.memLp_two
  have hX (s : E) : MemLp (X s) 2 P := (hXZ.hasGaussianLaw_eval s).fst.memLp_two
  have hX' (v : E) : MemLp (fun ω ↦ X' ω v) 2 P := (hV v).fst.memLp_two
  let C : E →L[ℝ] ℝ :=
    { toFun v := cov[fun ω ↦ X' ω v, Z; P]
      map_add' v w := by
        simpa only [map_add, Pi.add_def] using covariance_add_left (hX' v) (hX' w) hZ
      map_smul' c v := by
        simp only [map_smul, smul_eq_mul, covariance_const_mul_left, RingHom.id_apply]
      cont := continuous_iff_continuousAt.2 fun v ↦ tendsto_covariance_of_ae_tendsto hV
        (.of_forall fun ω ↦ (X' ω).continuous.tendsto v) (.of_forall fun ω ↦ tendsto_const_nhds) }
  refine ⟨C, fun v ↦ rfl, hasFDerivAt_iff_tendsto.2 ?_⟩
  -- The normalized remainder of `X` at `t` is jointly Gaussian with `Z` and tends to `0`.
  let D (s : E) (ω : Ω) : ℝ := ‖s - t‖⁻¹ * (X s ω - X t ω - X' ω (s - t))
  have hD (s : E) : HasGaussianLaw (fun ω ↦ (D s ω, Z ω)) P := by
    let I : Finset (E ⊕ (({t} : Set E) × E)) := {.inl s, .inl t, .inr (⟨t, rfl⟩, s - t)}
    let π (i : I) : (I → ℝ × ℝ) →L[ℝ] ℝ × ℝ := .proj i
    let i₀ : I := ⟨.inl s, by simp [I]⟩
    let L : (I → ℝ × ℝ) →L[ℝ] ℝ × ℝ := (‖s - t‖⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (π i₀ - π ⟨.inl t, by simp [I]⟩ - π ⟨.inr (⟨t, rfl⟩, s - t), by simp [I]⟩)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (π i₀))
    exact (hW.hasGaussianLaw I).map_fun L
  have hXst (s : E) : MemLp (fun ω ↦ X s ω - X t ω) 2 P := (hX s).sub (hX t)
  have hcov (s : E) : cov[D s, Z; P] =
      ‖s - t‖⁻¹ * (cov[X s, Z; P] - cov[X t, Z; P] - C (s - t)) := by
    rw [covariance_const_mul_left, covariance_fun_sub_left (hXst s) (hX' _) hZ,
      covariance_fun_sub_left (hX s) (hX t) hZ]
    rfl
  have hlim := tendsto_covariance_of_ae_tendsto (l := 𝓝 t) (X₀ := 0) hD ?_
    (.of_forall fun ω ↦ tendsto_const_nhds)
  · simpa [hcov, abs_mul] using hlim.norm
  · filter_upwards [hd] with ω hω
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa [D, abs_mul] using hasFDerivAt_iff_tendsto.1 hω

end ProbabilityTheory.IsGaussianProcess
