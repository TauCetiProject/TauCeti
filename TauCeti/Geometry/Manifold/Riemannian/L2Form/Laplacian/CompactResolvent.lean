/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Regularity
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Sobolev

import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Operators on `L²` forms with domain in `H²`, and the compact resolvent of the Hodge Laplacian

Let `M` be a compact Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric,
and let `T` be a closed operator on the space `L²Ωᵏ(M)` of square-integrable `k`-forms with a real
point `λ` in its resolvent set, such as a nonnegative self-adjoint Laplacian with `λ = -1`. This
file proves that if every element of the domain of `T` is `H²` near every point, then `T` has
compact resolvent (`TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`), and applies
this to the Hodge Laplacian `Δ` on `(k + 1)`-forms of an oriented `M` of dimension `m = k + 2 + l`
(`TauCeti.L2Form.hodgeLaplacian`), whose domain lies in `H²` by elliptic regularity: `Δ` has compact
resolvent (`TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`), so that the space of `L²` harmonic
forms, its kernel, is finite-dimensional (`TauCeti.L2Form.finiteDimensional_harmonicSpace`). The
same criterion gives the compact resolvent of the Witten Laplacian, in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Regularity`.

The Sobolev spaces used are those of a square chart partition `A` of the bundle of forms
(`TauCeti.SquareChartPartition.sobolevSpace`): an `L²` form `u` acts on test forms through the
metric, `β ↦ ⟪u, β⟫` (`TauCeti.L2Form.testPairing`), and this functional is `H^s` with respect to
`A` when its localizations `χᵢ uᵢⱼ` in the charts of `A` lie in `H^s(ℝⁿ)`; the `H^s` norm is
`(∑ᵢⱼ ‖χᵢ uᵢⱼ‖²_{H^s})^{1/2}`.

* **`L²` and `H⁰`.** The functional of every `L²` form is `H⁰`, and the `L²` norm of `u` is
  bounded by a constant times its `H⁰` norm
  (`TauCeti.L2Form.exists_norm_le_mul_norm_ofMemSobolev_zero`).
* **`H²` regularity.** If the domain of `T` lies in `H²_loc`, it lies in `H²`, by the independence
  of the Sobolev spaces of the partition
  (`TauCeti.SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt`). The resolvent
  `(λ - T)⁻¹`, read as a map into `H²`, has closed graph, since convergence in `L²` and in `H²`
  both give convergence against each test form, so it is bounded. This gives the estimate
  `‖u‖_{H²} ≤ C (‖u‖ + ‖T u‖)` on the domain of `T`
  (`TauCeti.L2Form.exists_norm_ofMemSobolev_two_le_of_isLocallySobolevAt_two`). For the Hodge
  Laplacian the domain lies in `H²_loc` by elliptic regularity
  (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing`).
* **Compactness.** The inclusion `H² ⊆ H⁰` is compact
  (`TauCeti.SquareChartPartition.isCompactOperator_inclusion`). So the resolvent, followed by this
  inclusion, is a compact operator into `H⁰`, and by the comparison of the `L²` and `H⁰` norms it
  dominates the resolvent in `L²`, which is therefore compact
  (`IsCompactOperator.of_norm_le_mul_norm`).

## Main results

* `TauCeti.L2Form.exists_norm_ofMemSobolev_two_le_of_isLocallySobolevAt_two`,
  `TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`: an operator on `L²` forms with
  a real point in its resolvent set and domain in `H²_loc` satisfies
  `‖u‖_{H²} ≤ C (‖u‖ + ‖T u‖)` and has compact resolvent.
* `TauCeti.L2Form.memSobolev_two_testPairing`, `TauCeti.L2Form.exists_norm_ofMemSobolev_two_le`:
  the domain of the Hodge Laplacian lies in `H²`, with `‖u‖_{H²} ≤ C (‖u‖ + ‖Δ u‖)`.
* `TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`: the Hodge Laplacian on `L²` forms has
  compact resolvent.
* `TauCeti.L2Form.finiteDimensional_harmonicSpace`: the `L²` harmonic forms form a
  finite-dimensional space.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.6–6.8 (elliptic estimates, compactness and the Hodge
  theorem).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceCompactResolvent :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

variable {ι : Type*} [Fintype ι]

/-! ### Operators whose domain lies in `H²` -/

section Resolvent

variable {T : L2Form 𝓘(ℝ, CoordinateSpace n) M k →ₗ.[ℝ] L2Form 𝓘(ℝ, CoordinateSpace n) M k}

/-- The resolvent `(λ - T)⁻¹` of an operator on `L²` forms whose domain lies in `H²_loc`, read as
a map into `H²`, is continuous: by the closed graph theorem, since both sides are tested against
test forms. This holds at every real `λ`; off the resolvent set of `T` the map is `0`. -/
private theorem exists_toDistribution_eq_testPairing_resolvent
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (lambda : ℝ)
    (h2 : ∀ (u : T.domain) (x : M),
      BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x) :
    ∃ Ψ : L2Form 𝓘(ℝ, CoordinateSpace n) M k →L[ℝ] A.sobolevSpace 2,
      ∀ y, A.toDistribution 2 (Ψ y) = testPairing (T.resolvent lambda y) := by
  set R := T.resolvent lambda
  have hR (y : L2Form 𝓘(ℝ, CoordinateSpace n) M k) : A.MemSobolev 2 (testPairing (R y)) :=
    A.memSobolev_iff_forall_isLocallySobolevAt.2 (h2 ⟨R y, T.resolvent_mem_domain lambda y⟩)
  let Ψ : L2Form 𝓘(ℝ, CoordinateSpace n) M k →ₗ[ℝ] A.sobolevSpace 2 :=
    { toFun y := A.ofMemSobolev 2 (hR y)
      map_add' y z := A.toDistribution_injective 2 (by simp [testPairing_add])
      map_smul' c y := A.toDistribution_injective 2 (by simp [testPairing_smul]) }
  have hΨ : Continuous Ψ := Ψ.continuous_of_injective_comp_eq
    (f := fun y φ ↦ testPairing (R y) φ) (g := fun w φ ↦ A.toDistribution 2 w φ)
    (continuous_pi fun φ ↦ by
      simp only [testPairing_eq_inner]
      exact R.continuous.inner continuous_const)
    (continuous_pi (A.continuous_toDistribution_apply 2))
    (DFunLike.coe_injective.comp (A.toDistribution_injective 2))
    (fun y ↦ by simp [Ψ])
  exact ⟨⟨Ψ, hΨ⟩, fun y ↦ by simp [Ψ]⟩

/-- **The `H²` estimate on a domain in `H²_loc`.** For a square chart partition of the bundle of
`k`-forms on a compact manifold, and an operator `T` on `L²` forms with a real point in its
resolvent set whose domain lies in `H²_loc`, the `H²` norm of a form `u` in the domain of `T` is
bounded by a constant times `‖u‖ + ‖T u‖`. -/
theorem exists_norm_ofMemSobolev_two_le_of_isLocallySobolevAt_two
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    {lambda : ℝ} (hT : lambda ∈ T.continuousResolventSet)
    (h2 : ∀ (u : T.domain) (x : M),
      BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x) :
    ∃ C : ℝ, ∀ u : T.domain,
      ‖A.ofMemSobolev 2 (A.memSobolev_iff_forall_isLocallySobolevAt.2 (h2 u))‖ ≤
        C * (‖(u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)‖ + ‖T u‖) := by
  obtain ⟨Ψ, hΨ⟩ := exists_toDistribution_eq_testPairing_resolvent A lambda h2
  refine ⟨‖Ψ‖ * (|lambda| + 1), fun u ↦ ?_⟩
  -- `u` is the resolvent of `λ u - T u`.
  have hu : A.ofMemSobolev 2 (A.memSobolev_iff_forall_isLocallySobolevAt.2 (h2 u)) =
      Ψ (lambda • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) - T u) :=
    A.toDistribution_injective 2 (by
      rw [hΨ, LinearPMap.resolvent_smul_sub_apply hT, A.toDistribution_ofMemSobolev])
  rw [hu, mul_assoc]
  refine (Ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [abs_nonneg lambda, norm_nonneg (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k),
    norm_nonneg (T u)]

/-- **An operator on `L²` forms with domain in `H²` has compact resolvent.** On a compact
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, an operator `T` on
the space `L²Ωᵏ(M)` of square-integrable `k`-forms with a real point in its resolvent set, every
element of whose domain is `H²` near every point, has compact resolvent. -/
theorem hasCompactResolvent_of_isLocallySobolevAt_two [CompactSpace M]
    {lambda : ℝ} (hT : lambda ∈ T.continuousResolventSet)
    (h2 : ∀ (u : T.domain) (x : M),
      BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x) :
    T.HasCompactResolvent := by
  obtain ⟨N, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)
  obtain ⟨Ψ, hΨ⟩ := exists_toDistribution_eq_testPairing_resolvent A lambda h2
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_ofMemSobolev_zero A
  -- Followed by the compact inclusion `H² ⊆ H⁰`, the resolvent into `H²` is compact, and by the
  -- comparison of the `L²` and `H⁰` norms it dominates the resolvent in `L²`.
  have hK : IsCompactOperator ((A.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp Ψ) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (A.isCompactOperator_inclusion (by norm_num : (0 : ℝ) < 2)).comp_clm Ψ
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hT ?_
  rw [← ContinuousLinearMap.coe_coe]
  refine IsCompactOperator.of_norm_le_mul_norm (C := C)
    (T₀ := ((A.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp Ψ).toLinearMap)
    (by rwa [ContinuousLinearMap.coe_coe]) fun y ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  have hy : (A.inclusion (by norm_num : (0 : ℝ) ≤ 2)).comp Ψ y =
      A.ofMemSobolev 0 (memSobolev_zero_testPairing A (T.resolvent lambda y)) :=
    A.toDistribution_injective 0 (by
      rw [ContinuousLinearMap.comp_apply, SquareChartPartition.toDistribution_inclusion, hΨ,
        A.toDistribution_ofMemSobolev])
  have h := hC (T.resolvent lambda y)
  rw [← hy] at h
  exact h

end Resolvent

/-! ### The Hodge Laplacian -/

section HodgeLaplacian

variable {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- **The domain of the Hodge Laplacian on `L²` forms lies in `H²`.** For a square chart partition
of the bundle of `(k + 1)`-forms, the functional `β ↦ ⟪u, β⟫` of a form `u` in the domain of the
Hodge Laplacian is `H²` with respect to the partition. -/
theorem memSobolev_two_testPairing
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
      (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x))
    (hkl : k + 1 + 1 + l = m) (u : (hodgeLaplacian o hkl).domain) :
    A.MemSobolev 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :=
  A.memSobolev_iff_forall_isLocallySobolevAt.2 (isLocallySobolevAt_two_testPairing o hkl u)

/-- **The `H²` estimate on the domain of the Hodge Laplacian.** For a square chart partition of the
bundle of `(k + 1)`-forms on a compact manifold, the `H²` norm of a form `u` in the domain of the
Hodge Laplacian `Δ` on `L²` forms is bounded by a constant times `‖u‖ + ‖Δ u‖`. -/
theorem exists_norm_ofMemSobolev_two_le
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
      (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x))
    (hkl : k + 1 + 1 + l = m) :
    ∃ C : ℝ, ∀ u : (hodgeLaplacian o hkl).domain,
      ‖A.ofMemSobolev 2 (memSobolev_two_testPairing o A hkl u)‖ ≤
        C * (‖(u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))‖ + ‖hodgeLaplacian o hkl u‖) :=
  exists_norm_ofMemSobolev_two_le_of_isLocallySobolevAt_two A
    (neg_one_mem_continuousResolventSet_hodgeLaplacian o hkl)
    (isLocallySobolevAt_two_testPairing o hkl)

/-- **The Hodge Laplacian on `L²` forms has compact resolvent.** On a compact oriented Riemannian
manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, the self-adjoint Hodge
Laplacian `Δ = d d* + d* d` on the space `L²Ωᵏ⁺¹(M)` of square-integrable `(k + 1)`-forms, for
`m = k + 2 + l`, has compact resolvent. -/
theorem hasCompactResolvent_hodgeLaplacian [CompactSpace M] (hkl : k + 1 + 1 + l = m) :
    (hodgeLaplacian o hkl).HasCompactResolvent :=
  hasCompactResolvent_of_isLocallySobolevAt_two
    (neg_one_mem_continuousResolventSet_hodgeLaplacian o hkl)
    (isLocallySobolevAt_two_testPairing o hkl)

/-- **The space of `L²` harmonic forms is finite-dimensional.** On a compact oriented Riemannian
manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, the space of weakly closed and
weakly coclosed square-integrable `(k + 1)`-forms, for `m = k + 2 + l`, is finite-dimensional: it
is the kernel of the Hodge Laplacian, which has compact resolvent. -/
theorem finiteDimensional_harmonicSpace [CompactSpace M] (hkl : k + 1 + 1 + l = m) :
    FiniteDimensional ℝ (harmonicSpace o hkl) := by
  rw [← ker_hodgeLaplacian o hkl]
  exact (hasCompactResolvent_hodgeLaplacian o hkl).finiteDimensional_ker

end HodgeLaplacian

end L2Form

end TauCeti
