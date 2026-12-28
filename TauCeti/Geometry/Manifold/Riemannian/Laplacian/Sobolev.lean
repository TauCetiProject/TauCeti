/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Laplacian on Sobolev functions

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary. The nonnegative
Laplacian `Δ⁺ = -div grad` acts on the distributions on `M`, and maps `H^r` to `H^t` for all real
orders with `t + 2 ≤ r` (`TauCeti.Manifold.sobolevLaplacian`). It is the case of the connection
Laplacian `∇*∇` on Sobolev sections (`CovariantDerivative.sobolevRoughLaplacian`) for the flat
connection on the trivial line bundle, whose sections are the functions, so `Δ⁺ = d* d` for the
differential `d` and its formal adjoint `d*` on Sobolev spaces.

It is elliptic, so a function whose Laplacian is `H^t` is `H^(t + 2)`, and
`Δ⁺ : H^(t + 2) → H^t` is Fredholm, of index zero since `Δ⁺` is formally self-adjoint. On a
connected manifold its kernel consists of the constants. For `n < 2 s` the energy form
`(u, v) ↦ ∫ u Δ⁺v dV` on `H^(s + 2)` is symmetric and positive semidefinite, so `Δ⁺u = 0` as soon
as `∫ u Δ⁺u dV ≤ 0`. These are the cases, for the flat connection on the trivial line, of the
energy of the rough Laplacian of a metric connection on Sobolev sections
(`CovariantDerivative.IsMetricCompatible.sobolevRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos`).

## Main definitions

* `TauCeti.Manifold.sobolevLaplacian`: the Laplacian `Δ⁺ : H^r → H^t`, for `t + 2 ≤ r`.

## Main results

* `TauCeti.Manifold.isFredholm_sobolevLaplacian`, `TauCeti.Manifold.index_sobolevLaplacian`:
  `Δ⁺ : H^(t + 2) → H^t` is Fredholm of index zero.
* `TauCeti.Manifold.sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM`: `d* d f = Δ⁺f`.
* `TauCeti.Manifold.exists_inclusion_eq_and_sobolevLaplacian_eq`: elliptic regularity.
* `TauCeti.Manifold.exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero`: Sobolev
  solutions of `Δ⁺u = 0` on a connected manifold are constant.
* `sobolevIntegralL_sobolevCovariantDerivativeCLM_eq_sobolevIntegralL_sobolevSMulL`, in the
  namespace `TauCeti.Manifold`: integration by parts, `∫ ⟪df, a⟫ dV = ∫ f d*a dV`, for `f` and a
  one-form `a` of class `H^(s + 1)`.
* `TauCeti.Manifold.sobolevLaplacian_eq_zero_of_sobolevIntegralL_nonpos`: a function of nonpositive
  energy is harmonic.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §1
  (the Laplace operator on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.Manifold

open BundleDistribution SquareChartPartition CovariantDerivative ContMDiffNondegenerateMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {κ : Type*} [Fintype κ]
  (A : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {r s t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevLaplacian :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevLaplacian :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **The Laplacian on Sobolev functions**: the nonnegative Laplacian `Δ⁺ = -div grad` as a
continuous linear map `H^r → H^t`, for real orders with `t + 2 ≤ r`: the rough Laplacian of the flat
connection on the trivial line bundle. -/
def sobolevLaplacian (h : t + 2 ≤ r) : A.sobolevSpace r →L[ℝ] A.sobolevSpace t :=
  (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevRoughLaplacian A h

/-- Unfolding `TauCeti.Manifold.sobolevLaplacian` to the action of a differential operator on
Sobolev spaces. -/
theorem sobolevLaplacian_def (h : t + 2 ≤ r) :
    sobolevLaplacian A h = A.sobolevDifferentialOperatorCLM A
      ((CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection I₀ M))
      (by exact_mod_cast h) :=
  CovariantDerivative.sobolevRoughLaplacian_def _ A h

/-- On smooth functions, `TauCeti.Manifold.sobolevLaplacian` is the connection Laplacian of the
trivial line bundle, which is `-div grad` (`CovariantDerivative.roughLaplacian_trivial`). -/
@[simp]
theorem sobolevLaplacian_ofContMDiffSection (h : t + 2 ≤ r) (u : Cₛ^∞⟮I₀; ℝ, Trivial M ℝ⟯) :
    sobolevLaplacian A h (A.ofContMDiffSection r u) =
      A.ofContMDiffSection t ((CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).smoothRoughLaplacian (leviCivitaConnection I₀ M) u) :=
  CovariantDerivative.sobolevRoughLaplacian_ofContMDiffSection _ A h u

/-- The Laplacian on Sobolev functions is the restriction of the Laplacian on distributions. -/
@[simp]
theorem toDistribution_sobolevLaplacian (h : t + 2 ≤ r) (u : A.sobolevSpace r) :
    A.toDistribution t (sobolevLaplacian A h u) = BundleDistribution.differentialOperatorCLM
      ((CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).smoothRoughLaplacian_mem_differentialOperators_two (leviCivitaConnection I₀ M))
      (A.toDistribution r u) :=
  CovariantDerivative.toDistribution_sobolevRoughLaplacian _ A h u

/-- Applying the Laplacian after lowering the order of the source. -/
@[simp]
theorem sobolevLaplacian_inclusion {q : ℝ} (h : t + 2 ≤ q) (hqr : q ≤ r) (u : A.sobolevSpace r) :
    sobolevLaplacian A h (A.inclusion hqr u) = sobolevLaplacian A (h.trans hqr) u :=
  CovariantDerivative.sobolevRoughLaplacian_inclusion _ A h hqr u

/-- Lowering the order of the target after applying the Laplacian. -/
@[simp]
theorem inclusion_sobolevLaplacian {q : ℝ} (h : t + 2 ≤ r) (hqt : q ≤ t) (u : A.sobolevSpace r) :
    A.inclusion hqt (sobolevLaplacian A h u) = sobolevLaplacian A (by linarith) u :=
  CovariantDerivative.inclusion_sobolevRoughLaplacian _ A h hqt u

variable {A}

/-- The Laplacian `Δ⁺ : H^(t + 2) → H^t` is Fredholm. -/
theorem isFredholm_sobolevLaplacian (h : t + 2 = r) :
    (sobolevLaplacian A h.le).IsFredholm := by
  rw [sobolevLaplacian_def]
  exact ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀
      M)).isSectionElliptic.isFredholm_sobolevDifferentialOperatorCLM A A (by exact_mod_cast h)

/-- The Laplacian `Δ⁺ : H^(t + 2) → H^t` has index zero. -/
theorem index_sobolevLaplacian (h : t + 2 = r) : (sobolevLaplacian A h.le).index = 0 := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  rw [sobolevLaplacian_def, hell.index_sobolevDifferentialOperatorCLM A A
    hasSmoothPositiveDensity_riemannianVolume (isMetricCompatible_trivial (I := I₀) (M := M)
      (F := ℝ)).isFormalAdjoint_smoothRoughLaplacian (by exact_mod_cast h), sub_self]

/-- **Elliptic regularity for the Laplacian.** If `f ∈ H^r` and `Δ⁺f` is the element `g` of `H^t`,
then `f` is the element of `H^(t + 2)` with this Laplacian. -/
theorem exists_inclusion_eq_and_sobolevLaplacian_eq {q : ℝ} (h : q + 2 ≤ r) (hqt : q ≤ t)
    (hrt : r ≤ t + 2) {f : A.sobolevSpace r} {g : A.sobolevSpace t}
    (hf : sobolevLaplacian A h f = A.inclusion hqt g) :
    ∃ u : A.sobolevSpace (t + 2), A.inclusion hrt u = f ∧ sobolevLaplacian A le_rfl u = g := by
  rw [sobolevLaplacian_def] at hf ⊢
  exact IsSectionElliptic.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq A A
    ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).isSectionLaplaceType_smoothRoughLaplacian
      (leviCivitaConnection I₀ M)).isSectionElliptic (by exact_mod_cast h) hqt (by norm_num) hrt hf

/-- **Harmonic Sobolev functions are constant** on a connected manifold: a solution of `Δ⁺u = 0` in
`H^r`, for any real `r`, is a smooth function `v` with `v x = v y` for all `x` and `y`. -/
theorem exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero [PreconnectedSpace M]
    (h : t + 2 ≤ r) {u : A.sobolevSpace r} (hu : sobolevLaplacian A h u = 0) :
    ∃ v : Cₛ^∞⟮I₀; ℝ, Trivial M ℝ⟯, A.ofContMDiffSection r v = u ∧ ∀ x y, v x = v y := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  obtain ⟨v, rfl, hv⟩ := hell.exists_ofContMDiffSection_eq A A (f := 0) (by exact_mod_cast h)
    (by simpa [sobolevLaplacian_def] using hu)
  have hv' : ContMDiff I₀ 𝓘(ℝ) ∞ v := v.contMDiff_coe_trivial
  refine ⟨v, rfl, apply_eq_of_laplaceBeltrami_eq_zero (hv'.of_le (by simp)) fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hv x
  rw [CovariantDerivative.smoothRoughLaplacian_apply,
    CovariantDerivative.roughLaplacian_trivial hv'] at hx
  simpa using hx

/-! ### The Laplacian as `d* d` -/

section FormalAdjoint

variable {ν : Type*} [Fintype ν]
  {B : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}

/-- **The Laplacian is `d* d`**: `d* (d f) = Δ⁺f` for `f ∈ H^r`, where `d : H^r → H^s(T*M)` is the
differential, `d* : H^s(T*M) → H^t` its formal adjoint for the Levi-Civita connection, and
`t + 1 ≤ s`, `s + 1 ≤ r`. This is the case for the flat connection on the trivial line bundle of
`sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM_eq_sobolevRoughLaplacian` in the
namespace `CovariantDerivative`. -/
theorem sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM (h₁ : t + 1 ≤ s) (h₂ : s + 1 ≤ r)
    (f : A.sobolevSpace r) :
    (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) h₁ ((CovariantDerivative.trivial (I := I₀) (M := M)
          ℝ).sobolevCovariantDerivativeCLM A B h₂ f) =
      sobolevLaplacian A (by linarith) f := by
  rw [sobolevLaplacian,
    ← sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM_eq_sobolevRoughLaplacian _ A B h₁
      h₂, ContinuousLinearMap.comp_apply]

end FormalAdjoint

/-! ### Integration by parts for functions -/

section IntegrationByParts

variable {ν : Type*} [Fintype ν]
  {B : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}

/-- **Integration by parts for functions**: `∫ ⟪df, a⟫ dV = ∫ f d*a dV` for `f ∈ H^(s + 1)` and a
one-form `a ∈ H^(s + 1)(T*M)`, where `n < 2 s`, one-forms are paired by the Hilbert–Schmidt
metric, the metric of `T*M` induced by that of `M`, and `d*` is the formal adjoint of `d` for the
Levi-Civita connection. This is the case of
`CovariantDerivative.IsMetricCompatible.sobolevIntegralL_sobolevInnerL_sobolevFormalAdjointCLM` for
the flat connection on the trivial line bundle. -/
theorem sobolevIntegralL_sobolevCovariantDerivativeCLM_eq_sobolevIntegralL_sobolevSMulL
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (f : A.sobolevSpace (s + 1))
    (a : B.sobolevSpace (s + 1)) :
    A.sobolevIntegralL s (B.sobolevBilinOfFinrankLtTwoMulL B A
        (hilbertSchmidtRiemannianMetric I₀ M ∞ ℝ (Trivial M ℝ)).toBilinearSection hs
        ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevCovariantDerivativeCLM A B
          le_rfl f) (B.inclusion (lt_add_one s).le a)) =
      A.sobolevIntegralL s (A.sobolevSMulL A hs (A.inclusion (lt_add_one s).le f)
        ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevFormalAdjointCLM A B
          (leviCivitaConnection I₀ M) le_rfl a)) := by
  have h := IsMetricCompatible.sobolevIntegralL_sobolevInnerL_sobolevFormalAdjointCLM (A := A)
    (B := A) (D := B) (isMetricCompatible_trivial (I := I₀) (M := M) (F := ℝ)) hs f a
  rw [B.sobolevBilinOfFinrankLtTwoMulL_comm A (fun x v w ↦ by
      simp only [ContMDiffRiemannianMetric.toBilinearSection_apply,
        hilbertSchmidtRiemannianMetric_inner, ContinuousLinearMap.hilbertSchmidtInner_comm]),
    sobolevInnerL_eq_sobolevSMulL, sobolevSMulL_comm] at h
  exact h.symm

end IntegrationByParts

/-! ### The energy form `∫ u Δ⁺v dV` -/

section Energy

/-- The energy form is symmetric: `∫ u Δ⁺v dV = ∫ v Δ⁺u dV` for `u, v ∈ H^(s + 2)`. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevLaplacian_comm
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (u v : A.sobolevSpace (s + 2)) :
    A.sobolevIntegralL s (A.sobolevInnerL A hs (A.inclusion (by linarith) u)
        (sobolevLaplacian A le_rfl v)) =
      A.sobolevIntegralL s (A.sobolevInnerL A hs (A.inclusion (by linarith) v)
        (sobolevLaplacian A le_rfl u)) :=
  (isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_comm hs u v

/-- The energy form is positive semidefinite: `0 ≤ ∫ u Δ⁺u dV` for `u ∈ H^(s + 2)`. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevLaplacian_self_nonneg
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (u : A.sobolevSpace (s + 2)) :
    0 ≤ A.sobolevIntegralL s (A.sobolevInnerL A hs (A.inclusion (by linarith) u)
        (sobolevLaplacian A le_rfl u)) :=
  (isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).sobolevIntegralL_sobolevInnerL_sobolevRoughLaplacian_self_nonneg hs u

/-- If `u ∈ H^(s + 2)` has energy `∫ u Δ⁺u dV ≤ 0`, then `Δ⁺u = 0`. -/
theorem sobolevLaplacian_eq_zero_of_sobolevIntegralL_nonpos
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {u : A.sobolevSpace (s + 2)}
    (hu : A.sobolevIntegralL s (A.sobolevInnerL A hs (A.inclusion (by linarith) u)
        (sobolevLaplacian A le_rfl u)) ≤ 0) :
    sobolevLaplacian A (t := s) le_rfl u = 0 :=
  (isMetricCompatible_trivial (I := I₀) (M := M)
    (F := ℝ)).sobolevRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos hs hu

end Energy

end TauCeti.Manifold
