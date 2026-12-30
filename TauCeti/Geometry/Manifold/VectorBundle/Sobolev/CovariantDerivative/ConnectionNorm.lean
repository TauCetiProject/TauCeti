/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Iterated
public import TauCeti.Topology.VectorBundle.Riemannian.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral.FiberNorm

/-!
# The iterated connection norm of `W^{m,p}(V)` through fibre norms

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` and a continuous
fibre norm (`TauCeti.ContinuousFiberNorm`) over a compact manifold without boundary, modelled on a
finite-dimensional real inner product space `E` and carrying a continuous Riemannian metric, and let
`∇ᵀ` and `∇` be smooth connections on `TM` and `V`. Let `ν` be a positive continuous density measure
on `M` (`TauCeti.IsPositiveDensityMeasure`), such as the Riemannian volume. The iterated connection
norm of a section `σ` of `V` is

`∑_{j ≤ m} ‖ |∇ʲσ| ‖_{Lᵖ(M, ν)}`,

where `|∇ʲσ|` is the fibre norm of the `j`-th covariant derivative, a section of the bundle
`Mult^j(TM, V)` of `V`-valued covariant tensors. It involves no charts. This file shows that, for
every natural number `m` and `1 ≤ p ≤ ∞`, it is equivalent to the norm of the Sobolev space
`W^{m,p}(V)` (`TauCeti.SobolevSection`), which is defined by the weak derivatives of the readings in
a finite bundle atlas. For an arbitrary `w ∈ W^{m,p}(V)` the weak covariant derivatives `∇ʲw` are
the values of the bounded operators `CovariantDerivative.iteratedCovariantDerivativeSobolevL`, and
their fibre norms are those of any sections which represent them; for `Cᵐ` sections they are the
classical covariant derivatives.

In particular, on `Cᵐ` sections the finite-chart norms of all bundle atlases and the iterated
connection norms of all smooth connections, continuous metrics, continuous fibre norms and positive
density measures are equivalent to each other.

The proof combines the equivalence of the norm of `W^{m,p}(V)` with the sum of the norms of `∇ʲw` in
`W^{0,p}(Mult^j(TM, V))`
(`CovariantDerivative.exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL`,
`CovariantDerivative.exists_sum_norm_iteratedCovariantDerivativeSobolevL_le`) with the equivalence
of the norm of `W^{0,p}` and the `Lᵖ(M, ν)` norm of fibre norms
(`TauCeti.SobolevSection.exists_eLpNorm_norm_le_mul_enorm`,
`TauCeti.SobolevSection.exists_enorm_le_mul_eLpNorm_norm`).

## Main results

* `CovariantDerivative.exists_enorm_le_mul_sum_eLpNorm_of_represents`,
  `CovariantDerivative.exists_sum_eLpNorm_le_mul_enorm_of_represents`: the equivalence for elements
  of `W^{m,p}(V)`.
* `CovariantDerivative.exists_enorm_le_mul_sum_eLpNorm_iteratedCovariantDerivative`,
  `CovariantDerivative.exists_sum_eLpNorm_iteratedCovariantDerivative_le_mul_enorm`: the equivalence
  for `Cᵐ` sections.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their independence of the metric).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.FiniteBundleAtlas TauCeti.SobolevSection
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {ν : Measure M} (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) (m : ℕ)
include hν

/-- **The Sobolev norm is bounded by the covariant derivatives.** For smooth connections, a
continuous Riemannian metric on `M`, a continuous fibre norm on `V` and a positive density measure
`ν` on `M`, there is `C` with `‖w‖_{W^{m,p}} ≤ C ∑_{j ≤ m} ‖ |τⱼ| ‖_{Lᵖ(M, ν)}` for every
`w ∈ W^{m,p}(V)` and all tensor fields `τⱼ` representing its covariant derivatives `∇ʲw`, where
`|τⱼ|` is the fibre norm. -/
theorem exists_enorm_le_mul_sum_eLpNorm_of_represents :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p m)
      (τ : ∀ j, ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)),
      (∀ j (hj : j ≤ m), (iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0)
        (by omega) w).Represents (τ j)) →
      ‖w‖ₑ ≤ C * ∑ j ∈ Finset.range (m + 1), eLpNorm (fun x ↦ ‖τ j x‖) p ν := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL covT cov A μ p m
  choose D hD using fun j ↦ exists_enorm_le_mul_eLpNorm_norm
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear j) μ p hν
  refine ⟨C.toNNReal * ∑ j ∈ Finset.range (m + 1), D j, fun w τ hτ ↦ ?_⟩
  calc ‖w‖ₑ ≤ ENNReal.ofReal (C * ∑ j : Fin (m + 1),
        ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0) (by omega) w‖) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h w)
    _ = C.toNNReal * ∑ j : Fin (m + 1),
        ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0) (by omega) w‖ₑ := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp only [ofReal_norm, ENNReal.ofNNReal_toNNReal]
    _ ≤ C.toNNReal * ∑ j : Fin (m + 1), D j * eLpNorm (fun x ↦ ‖τ j x‖) p ν := by
        gcongr with j
        exact hD j _ _ (hτ j j.is_le)
    _ = C.toNNReal * ∑ j ∈ Finset.range (m + 1), D j * eLpNorm (fun x ↦ ‖τ j x‖) p ν := by
        rw [Finset.sum_range fun j ↦ D j * eLpNorm (fun x ↦ ‖τ j x‖) p ν]
    _ ≤ _ := by
        push_cast
        rw [mul_assoc]
        gcongr
        rw [Finset.mul_sum]
        gcongr with j hj
        exact Finset.single_le_sum (f := fun j ↦ (D j : ℝ≥0∞)) (fun _ _ ↦ bot_le) hj

/-- **The covariant derivatives are bounded by the Sobolev norm.** For smooth connections, a
continuous Riemannian metric on `M`, a continuous fibre norm on `V` and a positive density measure
`ν` on `M`, there is `C` with `∑_{j ≤ m} ‖ |τⱼ| ‖_{Lᵖ(M, ν)} ≤ C ‖w‖_{W^{m,p}}` for every
`w ∈ W^{m,p}(V)` and all tensor fields `τⱼ` representing its covariant derivatives `∇ʲw`. Together
with `CovariantDerivative.exists_enorm_le_mul_sum_eLpNorm_of_represents`, this shows that the norm
of a finite bundle atlas is equivalent to the iterated connection norm of `M`. -/
theorem exists_sum_eLpNorm_le_mul_enorm_of_represents :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p m)
      (τ : ∀ j, ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)),
      (∀ j (hj : j ≤ m), (iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0)
        (by omega) w).Represents (τ j)) →
      ∑ j ∈ Finset.range (m + 1), eLpNorm (fun x ↦ ‖τ j x‖) p ν ≤ C * ‖w‖ₑ := by
  choose D hD using fun j ↦ exists_eLpNorm_norm_le_mul_enorm
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear j) μ p 0 hν
  refine ⟨∑ j : Fin (m + 1), D j * ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0)
    (m := m) (by omega)‖₊, fun w τ hτ ↦ ?_⟩
  rw [Finset.sum_range]
  push_cast
  rw [Finset.sum_mul]
  gcongr with j
  refine (hD j _ _ (hτ j j.is_le)).trans ?_
  rw [mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opENorm _ w

/-- **The Sobolev norm of a `Cᵐ` section is bounded by its covariant derivatives.** There is `C`
with `‖σ‖_{W^{m,p}} ≤ C ∑_{j ≤ m} ‖ |∇ʲσ| ‖_{Lᵖ(M, ν)}` for every `Cᵐ` section `σ` of `V`, regarded
as the element `w` of `W^{m,p}(V)` which it represents. -/
theorem exists_enorm_le_mul_sum_eLpNorm_iteratedCovariantDerivative :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p m) (σ : ∀ x, V x), w.Represents σ →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) →
      ‖w‖ₑ ≤ C * ∑ j ∈ Finset.range (m + 1),
        eLpNorm (fun x ↦ ‖iteratedCovariantDerivative covT cov j σ x‖) p ν :=
  let ⟨C, hC⟩ := exists_enorm_le_mul_sum_eLpNorm_of_represents covT cov A μ p hν m
  ⟨C, fun w _ hw hσ ↦ hC w _ fun j hj ↦
    represents_iteratedCovariantDerivativeSobolevL covT cov _ hw
      (hσ.of_le (by exact_mod_cast (by omega : 0 + j ≤ m)))⟩

/-- **The covariant derivatives of a `Cᵐ` section are bounded by its Sobolev norm.** There is `C`
with `∑_{j ≤ m} ‖ |∇ʲσ| ‖_{Lᵖ(M, ν)} ≤ C ‖σ‖_{W^{m,p}}` for every `Cᵐ` section `σ` of `V`, regarded
as the element `w` of `W^{m,p}(V)` which it represents. -/
theorem exists_sum_eLpNorm_iteratedCovariantDerivative_le_mul_enorm :
    ∃ C : ℝ≥0, ∀ (w : SobolevSection A μ p m) (σ : ∀ x, V x), w.Represents σ →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) m (fun x ↦ TotalSpace.mk' F x (σ x)) →
      ∑ j ∈ Finset.range (m + 1),
        eLpNorm (fun x ↦ ‖iteratedCovariantDerivative covT cov j σ x‖) p ν ≤ C * ‖w‖ₑ :=
  let ⟨C, hC⟩ := exists_sum_eLpNorm_le_mul_enorm_of_represents covT cov A μ p hν m
  ⟨C, fun w _ hw hσ ↦ hC w _ fun j hj ↦
    represents_iteratedCovariantDerivativeSobolevL covT cov _ hw
      (hσ.of_le (by exact_mod_cast (by omega : 0 + j ≤ m)))⟩

end CovariantDerivative
