/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Forced

/-!
# Forced heat coefficients for the rough Laplacian

For a weak solution with forcing in the dual of bundle `H¹`, the scalar
variation-of-constants formula gives every coefficient of its continuous
`L²` representative. The same coefficients give the expansion in `H¹`
for almost every time. Finite sums from the explicit coefficients converge uniformly in
the pivot norm on the closed interval and in the integrated squared form norm
(`tendstoUniformlyOn_and_tendsto_integral_norm_sq_forcedHeat`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative.IsMetricCompatible

open SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Expanding a weak forced bundle heat solution in an eigensection basis gives the scalar
exponential formula. The expansion converges in the pivot space at every time of the closed
interval and in the form space at almost every time of its interior. -/
theorem hasSum_forcedHeat_coefficients (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    (∀ t ∈ Icc a b, HasSum (fun i ↦ c t i • e i) (w t)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasSum (fun i ↦ c t i • z i) (u t) :=
  HasWeakLineDerivOn.hasSum_forced_eigenbasis isCoercive_innerSL
    (fun v w ↦ real_inner_comm w v) (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v))
    (fun i v ↦ by rw [energyForm_comm, heig, real_inner_comm]) hab h hf hw hae heq

/-- Finite spectral sums from the forced coefficient formula converge uniformly in pivot
norm on the closed interval and in the time `L²` norm of the form space. -/
theorem tendstoUniformlyOn_and_tendsto_integral_norm_sq_forcedHeat
    (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n, c t i • e i) w atTop (Icc a b) ∧
      Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) atTop (𝓝 0) :=
  HasWeakLineDerivOn.tendstoUniformlyOn_and_tendsto_integral_norm_sq_forced_eigenbasis
    isCoercive_innerSL (fun v w ↦ real_inner_comm w v) (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v))
    (fun i v ↦ by rw [energyForm_comm, heig, real_inner_comm]) hab h hu hf hw hae heq hK

end CovariantDerivative.IsMetricCompatible
