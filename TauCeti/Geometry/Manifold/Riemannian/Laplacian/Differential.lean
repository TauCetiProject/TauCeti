/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Sobolev
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The differential on Sobolev functions and the functions of mean zero

Let `M` be a compact manifold modelled on `ℝⁿ`, without boundary. This file studies the differential
`d : H^r → H^t(T*M)`, `t + 1 ≤ r`, the action on Sobolev spaces of the flat connection on the
trivial line bundle, through the Laplacian `Δ⁺ = d* d` of a Riemannian metric. The metric-free facts
about `d`, such as its kernel, are in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Trivial`.

* A function whose differential is a smooth one-form is smooth.
* On a connected manifold, the functions of mean zero, for a Riemannian metric, are a closed
  complement of the constants, the functions with `df = 0`.
* Every function is the sum of a constant and a function of mean zero, so the differentials of the
  functions of mean zero in `H^(s + 1)` form the closed subspace `d H^(s + 1)` of `H^s(T*M)`.

A Riemannian metric is used in the proofs, through the Laplacian, but appears in the statements only
through the integral of functions.

## Main results

* `TauCeti.Manifold.exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq`: regularity of
  primitives.
* `TauCeti.Manifold.isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial`:
  `H^r = H^r_0 ⊕ ker d`, where `H^r_0` consists of the functions of mean zero.
* `TauCeti.Manifold.isClosed_range_sobolevCovariantDerivativeCLM_comp_subtypeL`: `d H^(s + 1)_0` is
  closed in `H^s(T*M)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §1
  (the Laplace operator on a compact manifold).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.Manifold

open BundleDistribution SquareChartPartition CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {r t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The differential `d : H^r → H^t(T*M)` of functions. -/
local notation "dₛ" => CovariantDerivative.sobolevCovariantDerivativeCLM
  (CovariantDerivative.trivial (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) ℝ)

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local instance instIsContMDiffRiemannianBundleOneTangentSpaceDifferential :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **The functions of mean zero and the constants are complementary** on a connected manifold:
`H^r = H^r_0 ⊕ ker d`, where `H^r_0` consists of the functions of mean zero, and the kernel of
`d : H^r → H^t(T*M)` of the constant functions
(`TauCeti.Manifold.ker_sobolevCovariantDerivativeCLM_trivial`). The decomposition is topological. -/
theorem isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial
    [PreconnectedSpace M] (h : t + 1 ≤ r) :
    (A.sobolevIntegralL r).ker.IsTopCompl (dₛ A B h).ker := by
  rw [ker_sobolevCovariantDerivativeCLM_trivial A B h,
    ← ker_sobolevLaplacian A (t := r - 2) (by linarith)]
  exact (isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL _).symm

/-- **The volume is not zero**: on a nonempty manifold the integral of the constant function `1`
does not vanish. -/
theorem sobolevIntegralL_ofContMDiffSection_trivialConst_one_ne_zero [Nonempty M] :
    A.sobolevIntegralL r (A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ 1)) ≠ 0 := by
  borelize M
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  rw [sobolevIntegralL_ofContMDiffSection]
  simp [MeasureTheory.measureReal_eq_zero_iff, NeZero.ne (riemannianVolume I₀ M)]

/-- A function of class `H^r` is the sum of a constant, its mean, and a function of mean zero. -/
theorem exists_eq_ofContMDiffSection_trivialConst_add (f : A.sobolevSpace r) :
    ∃ c : ℝ, ∃ m ∈ (A.sobolevIntegralL r).ker,
      f = A.ofContMDiffSection r (ContMDiffSection.trivialConst I₀ M ∞ c) + m := by
  obtain _ | _ := isEmpty_or_nonempty M
  · -- On the empty manifold every integral vanishes.
    refine ⟨0, f, ?_, by rw [map_zero, map_zero, zero_add]⟩
    refine (A.denseRange_ofContMDiffSection r).induction_on
      (p := fun f ↦ f ∈ (A.sobolevIntegralL r).ker) f (A.sobolevIntegralL r).isClosed_ker
      fun v ↦ ?_
    borelize M
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevIntegralL_ofContMDiffSection,
      MeasureTheory.integral_of_isEmpty]
  · obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.mem_sup.1
      ((ContinuousLinearMap.isTopCompl_ker_span_singleton
        (sobolevIntegralL_ofContMDiffSection_trivialConst_one_ne_zero A)).isCompl.sup_eq_top ▸
          Submodule.mem_top (x := f))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hk
    exact ⟨c, m, hm, by rw [add_comm, ← map_smul, ← map_smul, smul_eq_mul, mul_one]⟩

/-- On a connected manifold, a function of mean zero with `df = 0` vanishes. -/
theorem eq_zero_of_sobolevCovariantDerivativeCLM_eq_zero [PreconnectedSpace M] (h : t + 1 ≤ r)
    {m : A.sobolevSpace r} (hm : m ∈ (A.sobolevIntegralL r).ker) (hd : dₛ A B h m = 0) :
    m = 0 :=
  Submodule.disjoint_def.1
    (isTopCompl_ker_sobolevIntegralL_ker_sobolevCovariantDerivativeCLM_trivial A B
      h).isCompl.disjoint m hm hd

variable (s : ℝ) in
/-- **The differentials of the functions of mean zero are closed** in `H^s(T*M)`. -/
theorem isClosed_range_sobolevCovariantDerivativeCLM_comp_subtypeL :
    IsClosed (range (dₛ A B (le_refl (s + 1)) ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL)) := by
  have h : range (dₛ A B (le_refl (s + 1)) ∘L (A.sobolevIntegralL (s + 1)).ker.subtypeL) =
      (dₛ A B (le_refl (s + 1))).range := by
    refine Subset.antisymm (range_subset_iff.2 fun m ↦ ⟨m, rfl⟩) ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨c, m, hm, rfl⟩ := exists_eq_ofContMDiffSection_trivialConst_add A f
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_add,
      ContinuousLinearMap.coe_coe,
      sobolevCovariantDerivativeCLM_ofContMDiffSection_trivialConst, zero_add]
  rw [h]
  exact ((isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s).isClosed

/-- Regularity of primitives, for a Riemannian metric. -/
private theorem exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq_aux (h : t + 1 ≤ r)
    {η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯}
    {f : A.sobolevSpace r} (hf : dₛ A B h f = B.ofContMDiffSection t η) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A r g = f := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  -- `Δ f = d* η` is smooth.
  have hΔ : sobolevLaplacian A (t := t - 1) (by linarith) f = A.ofContMDiffSection (t - 1)
      ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) η) := by
    rw [← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (B := B) (sub_add_cancel t 1).le
      h f, hf, sobolevFormalAdjointCLM_ofContMDiffSection]
  rw [sobolevLaplacian_def] at hΔ
  obtain ⟨v, hv, -⟩ := hell.exists_ofContMDiffSection_eq A A _ hΔ
  exact ⟨ContMDiffSection.trivialEquiv v, by
    rw [smoothToSobolev_apply, LinearEquiv.symm_apply_apply, hv]⟩

end Metric

/-- **Regularity of primitives.** A function of class `H^r` whose differential is a smooth one-form
is smooth. -/
theorem exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq (h : t + 1 ≤ r)
    {η : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] ℝ, fun x : M ↦ TangentSpace I₀ x →L[ℝ] Trivial M ℝ x⟯}
    {f : A.sobolevSpace r} (hf : dₛ A B h f = B.ofContMDiffSection t η) :
    ∃ g : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A r g = f :=
  of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦
    exists_smoothToSobolev_eq_of_sobolevCovariantDerivativeCLM_eq_aux A B h hf

end TauCeti.Manifold
