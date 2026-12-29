/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
public import TauCeti.Analysis.PDE.Parabolic.Eigenbasis

/-!
# Forced heat coefficients for the rough Laplacian

For a weak solution with forcing in the dual of bundle `H¹`, the scalar
variation-of-constants formula gives every coefficient of its continuous `L²`
representative (`SobolevH1.inner_eq_spectralMode_heat`). Their eigensection series
converges in `L²` (`SobolevH1.hasSum_pivot_forced_heat`). For a metric-compatible
connection, the same coefficients give the expansion in `H¹` for almost every time
(`IsMetricCompatible.ae_hasSum_form_forced_heat`). The finite sums converge uniformly in
the pivot norm on the closed interval and in the integrated squared form norm
(`SobolevH1.tendstoUniformlyOn_forced_heat`,
`IsMetricCompatible.tendsto_integral_norm_sub_sq_forced_heat`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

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

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- At every time in the closed interval, each `L²` coefficient of the continuous
representative of a weak heat solution is its forced eigensection coefficient. -/
theorem SobolevH1.inner_eq_spectralMode_heat
    {z : cov.SobolevH1} {μ : ℝ}
    (heig : ∀ v, energyForm z v = μ * ⟪toLp cov z, toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hf : IntegrableOn (fun r ↦ f r z) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪toLp cov z, w t⟫_ℝ = ScalarLinear.spectralMode μ a ⟪toLp cov z, w a⟫_ℝ (fun s ↦ f s z) t :=
  h.inner_eq_spectralMode (energyForm_apply_eq_mul_inner_toLp_of_eigen heig) hf hw hae heq t ht

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- At every time of the closed interval the forced eigensection series converges in `L²`. -/
theorem SobolevH1.hasSum_pivot_forced_heat
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasSum (fun i ↦
        ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • e i) (w t) :=
  HasWeakLineDerivOn.hasSum_pivot_forced_eigenbasis hval
    (fun i ↦ energyForm_apply_eq_mul_inner_toLp_of_eigen (heig i)) h hf hw hae heq ht

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- Finite forced spectral sums converge uniformly in the pivot norm on the closed interval. -/
theorem SobolevH1.tendstoUniformlyOn_forced_heat
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t)
    {α : Type*} {l : Filter α} {K : α → Finset ι} (hK : Tendsto K l atTop) :
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n,
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • e i)
      w l (Icc a b) :=
  HasWeakLineDerivOn.tendstoUniformlyOn_forced_eigenbasis hval
    (fun i ↦ energyForm_apply_eq_mul_inner_toLp_of_eigen (heig i)) h hf hw hae heq hK

/-- At almost every interior time the forced eigensection series converges in bundle `H¹`. -/
theorem IsMetricCompatible.ae_hasSum_form_forced_heat (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hf : ∀ i, IntegrableOn (fun r ↦ f r (z i)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasSum (fun i ↦
        ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • z i) (u t) :=
  h.ae_hasSum_form_forced_eigenbasis isCoercive_innerSL
    (fun v w ↦ by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
    (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v))
    (fun i ↦ energyForm_apply_eq_mul_inner_toLp_of_eigen (heig i)) hf hw hae heq

/-- Finite forced spectral sums converge in the time `L²` norm of the form space. -/
theorem IsMetricCompatible.tendsto_integral_norm_sub_sq_forced_heat (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1}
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
    Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n,
      ScalarLinear.spectralMode (μ i) a ⟪e i, w a⟫_ℝ (fun s ↦ f s (z i)) t • z i) - u t‖ ^ 2)
      atTop (𝓝 0) :=
  h.tendsto_integral_norm_sub_sq_forced_eigenbasis
    isCoercive_innerSL (fun v w ↦ by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
    (toLp_injective hcov) hval
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (heig i) v))
    (fun i ↦ energyForm_apply_eq_mul_inner_toLp_of_eigen (heig i)) hu hf hw hae heq hK

end CovariantDerivative
