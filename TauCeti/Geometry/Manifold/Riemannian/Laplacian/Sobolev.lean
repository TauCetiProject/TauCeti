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
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Laplacian on Sobolev functions

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary. The nonnegative
Laplacian `Δ⁺ = -div grad` acts on the distributions on `M`, and maps `H^r` to `H^t` for all real
orders with `t + 2 ≤ r` (`TauCeti.Manifold.sobolevLaplacian`). It is the case of the connection
Laplacian `∇*∇` on Sobolev sections (`CovariantDerivative.sobolevRoughLaplacian`) for the flat
connection on the trivial line bundle, whose sections are the functions.

It is elliptic, so a function whose Laplacian is `H^t` is `H^(t + 2)`, and
`Δ⁺ : H^(t + 2) → H^t` is Fredholm, of index zero since `Δ⁺` is formally self-adjoint. On a
connected manifold its kernel consists of the constants. For `n < 2 s` the energy form
`(u, v) ↦ ∫ u Δ⁺v dV` on `H^(s + 2)` is symmetric and positive semidefinite, so `Δ⁺u = 0` as soon
as `∫ u Δ⁺u dV ≤ 0`. These are the cases, for the flat connection on the trivial line, of the
energy of the rough Laplacian of a metric connection on Sobolev sections
(`CovariantDerivative.IsMetricCompatible.sobolevRoughLaplacian_eq_zero_of_sobolevIntegralL_nonpos`).

**Functions of mean zero.** The integral against the Riemannian volume is a continuous linear
functional on every `H^t` (`TauCeti.SquareChartPartition.sobolevIntegralL`); its kernel `H^t_0` is
the space of functions of mean zero, the `L²` complement of the constants. The Laplacian has mean
zero, `∫ Δ⁺u dV = 0` for `u` of any real order, by the divergence theorem on smooth functions and
their density. Since `Δ⁺` is formally self-adjoint, the Fredholm alternative splits
`H^t = Δ⁺ H^(t + 2) ⊕ ker Δ⁺`. On a connected manifold `ker Δ⁺` consists of the constants, which
meet `H^t_0` only in `0`, so the range of `Δ⁺ : H^(t + 2) → H^t` is exactly `H^t_0` and
`H^t = ker Δ⁺ ⊕ H^t_0` topologically. Hence `Δ⁺` restricts to an isomorphism of Banach spaces
`H^(t + 2)_0 ≃ H^t_0` for every real `t`, whose inverse is the bounded inverse of the Laplacian on
functions of mean zero, and `‖u‖_{H^(t + 2)} ≤ C ‖Δ⁺u‖_{H^t}` on `H^(t + 2)_0`. Connectedness is
needed: on a disjoint union of two spheres the kernel consists of the locally constant functions
and is two-dimensional.

## Main definitions

* `TauCeti.Manifold.sobolevLaplacian`: the Laplacian `Δ⁺ : H^r → H^t`, for `t + 2 ≤ r`.
* `TauCeti.Manifold.sobolevLaplacianMeanZeroEquiv`: on a connected manifold, the Laplacian as an
  isomorphism `H^(t + 2)_0 ≃ H^t_0` of the spaces of functions of mean zero.

## Main results

* `TauCeti.Manifold.isFredholm_sobolevLaplacian`, `TauCeti.Manifold.index_sobolevLaplacian`:
  `Δ⁺ : H^(t + 2) → H^t` is Fredholm of index zero.
* `TauCeti.Manifold.exists_inclusion_eq_and_sobolevLaplacian_eq`: elliptic regularity.
* `TauCeti.Manifold.exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero`: Sobolev
  solutions of `Δ⁺u = 0` on a connected manifold are constant.
* `sobolevIntegralL_sobolevCovariantDerivativeCLM_eq_sobolevIntegralL_sobolevSMulL`, in the
  namespace `TauCeti.Manifold`: integration by parts, `∫ ⟪df, a⟫ dV = ∫ f d*a dV`, for `f` and a
  one-form `a` of class `H^(s + 1)`.
* `TauCeti.Manifold.sobolevLaplacian_eq_zero_of_sobolevIntegralL_nonpos`: a function of nonpositive
  energy is harmonic.
* `TauCeti.Manifold.sobolevIntegralL_sobolevLaplacian`: `∫ Δ⁺u dV = 0`.
* `TauCeti.Manifold.isCompl_range_ker_sobolevLaplacian`: the Fredholm alternative
  `H^t = Δ⁺ H^(t + 2) ⊕ ker Δ⁺`.
* `TauCeti.Manifold.range_sobolevLaplacian`: on a connected manifold the range of
  `Δ⁺ : H^(t + 2) → H^t` consists of the functions of mean zero.
* `TauCeti.Manifold.isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL`: on a connected
  manifold, `H^t = ker Δ⁺ ⊕ H^t_0`.
* `TauCeti.Manifold.exists_norm_le_mul_norm_sobolevLaplacian`: the elliptic estimate on functions
  of mean zero, without lower-order term.
* `TauCeti.Manifold.existsUnique_sobolevLaplacian_eq`: the Poisson equation `Δ⁺u = f` has exactly
  one solution of mean zero for `f` of mean zero.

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

/-! ### The Laplacian on functions of mean zero -/

section MeanZero

/-- **The Laplacian has mean zero**: `∫ Δ⁺u dV = 0` for every `u ∈ H^r`, of any real order. -/
@[simp]
theorem sobolevIntegralL_sobolevLaplacian (h : t + 2 ≤ r) (u : A.sobolevSpace r) :
    A.sobolevIntegralL t (sobolevLaplacian A h u) = 0 := by
  borelize M
  refine (A.denseRange_ofContMDiffSection r).induction_on (p := fun u ↦
      A.sobolevIntegralL t (sobolevLaplacian A h u) = 0) u
    (isClosed_eq (by fun_prop) continuous_const) fun v ↦ ?_
  have hv : ContMDiff I₀ 𝓘(ℝ) ∞ v := v.contMDiff_coe_trivial
  rw [sobolevLaplacian_ofContMDiffSection, sobolevIntegralL_ofContMDiffSection]
  simp_rw [CovariantDerivative.smoothRoughLaplacian_apply,
    CovariantDerivative.roughLaplacian_trivial hv]
  rw [integral_neg, integral_laplaceBeltrami_eq_zero (hv.of_le (by simp))
    (.of_compactSpace _), neg_zero]

/-- **The Fredholm alternative for the Laplacian**: `H^t = Δ⁺ H^(t + 2) ⊕ ker Δ⁺`, for every real
order `t`, where the kernel is that of `Δ⁺ : H^t → H^q`, for any `q + 2 ≤ t`. -/
theorem isCompl_range_ker_sobolevLaplacian {q : ℝ} (h : t + 2 = r) (hq : q + 2 ≤ t) :
    IsCompl (sobolevLaplacian A h.le).range (sobolevLaplacian A hq).ker := by
  borelize M
  have hell := ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).isSectionLaplaceType_smoothRoughLaplacian (leviCivitaConnection I₀ M)).isSectionElliptic
  rw [sobolevLaplacian_def, sobolevLaplacian_def,
    hell.ker_sobolevDifferentialOperatorCLM A A (by exact_mod_cast hq)]
  exact hell.isCompl_range_sobolevDifferentialOperatorCLM A A
    hasSmoothPositiveDensity_riemannianVolume (isMetricCompatible_trivial (I := I₀) (M := M)
      (F := ℝ)).isFormalAdjoint_smoothRoughLaplacian (by exact_mod_cast h)

/-- **A harmonic function of mean zero vanishes** on a connected manifold: the kernel of
`Δ⁺ : H^r → H^t` meets the functions of mean zero in `H^r` only in `0`. -/
theorem disjoint_ker_sobolevLaplacian_ker_sobolevIntegralL [PreconnectedSpace M] (h : t + 2 ≤ r) :
    Disjoint (sobolevLaplacian A h).ker (A.sobolevIntegralL r).ker := by
  borelize M
  rw [Submodule.disjoint_def]
  intro u hu hu₀
  obtain ⟨v, rfl, hv⟩ := exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero h hu
  suffices v = 0 by rw [this, map_zero]
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · ext x
    exact isEmptyElim x
  have hvol : 0 < (riemannianVolume I₀ M).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ ⟨x₀, trivial⟩) (measure_ne_top _ _)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevIntegralL_ofContMDiffSection] at hu₀
  simp_rw [hv _ x₀, integral_const, smul_eq_mul] at hu₀
  ext x
  rw [hv x x₀, (mul_eq_zero.1 hu₀).resolve_left hvol.ne', ContMDiffSection.coe_zero,
    Pi.zero_apply]

/-- **The range of the Laplacian consists of the functions of mean zero** on a connected manifold:
`f ∈ H^t` is `Δ⁺u` for some `u ∈ H^(t + 2)` exactly when `∫ f dV = 0`. -/
theorem range_sobolevLaplacian [PreconnectedSpace M] (h : t + 2 = r) :
    (sobolevLaplacian A h.le).range = (A.sobolevIntegralL t).ker := by
  have hq : (t - 2) + 2 ≤ t := by linarith
  have hc := isCompl_range_ker_sobolevLaplacian (A := A) h hq
  refine eq_of_le_of_inf_le_of_le_sup ?_ ?_ (hc.sup_eq_top ▸ le_top)
  · rintro _ ⟨u, rfl⟩
    exact sobolevIntegralL_sobolevLaplacian h.le u
  · rw [inf_comm, (disjoint_ker_sobolevLaplacian_ker_sobolevIntegralL hq).eq_bot]
    exact bot_le

/-- **The constants and the functions of mean zero are complementary** on a connected manifold:
`H^r = ker Δ⁺ ⊕ H^r_0`, where `ker Δ⁺` is the kernel of `Δ⁺ : H^r → H^t`, the constant functions,
and `H^r_0` the functions of mean zero. The decomposition is topological. -/
theorem isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL [PreconnectedSpace M]
    (h : t + 2 ≤ r) :
    (sobolevLaplacian A h).ker.IsTopCompl (A.sobolevIntegralL r).ker := by
  have hc := isCompl_range_ker_sobolevLaplacian (A := A) (t := r) (r := r + 2) rfl h
  rw [range_sobolevLaplacian rfl] at hc
  exact Submodule.isTopCompl_iff_isCompl_isClosed.2
    ⟨hc.symm, (sobolevLaplacian A h).isClosed_ker, (A.sobolevIntegralL r).isClosed_ker⟩

/-- **The elliptic estimate on functions of mean zero**: on a connected manifold there is `C > 0`
with `‖u‖_{H^(t + 2)} ≤ C ‖Δ⁺u‖_{H^t}` for every `u ∈ H^(t + 2)` of mean zero. The lower-order term
of the general elliptic estimate is not needed. -/
theorem exists_norm_le_mul_norm_sobolevLaplacian [PreconnectedSpace M] (h : t + 2 = r) :
    ∃ C > 0, ∀ u : A.sobolevSpace r, A.sobolevIntegralL r u = 0 →
      ‖u‖ ≤ C * ‖sobolevLaplacian A h.le u‖ :=
  (sobolevLaplacian A h.le).exists_norm_le_mul_norm_of_mem
    (isFredholm_sobolevLaplacian h).isClosed_range
    (isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL h.le)

variable (A) in
/-- The Laplacian `Δ⁺ : H^r → H^t`, restricted to the functions of mean zero in `H^r` and
corestricted to those in `H^t`. -/
private def sobolevLaplacianMeanZero (h : t + 2 ≤ r) :
    (A.sobolevIntegralL r).ker →ₗ[ℝ] (A.sobolevIntegralL t).ker :=
  ((sobolevLaplacian A h : A.sobolevSpace r →ₗ[ℝ] A.sobolevSpace t).domRestrict
    (A.sobolevIntegralL r).ker).codRestrict _ fun u ↦
    LinearMap.mem_ker.2 (sobolevIntegralL_sobolevLaplacian h (u : A.sobolevSpace r))

private theorem coe_sobolevLaplacianMeanZero_apply (h : t + 2 ≤ r)
    (u : (A.sobolevIntegralL r).ker) :
    (sobolevLaplacianMeanZero A h u : A.sobolevSpace t) = sobolevLaplacian A h u := by
  rw [sobolevLaplacianMeanZero, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply,
    ContinuousLinearMap.coe_coe]

private theorem injective_sobolevLaplacianMeanZero [PreconnectedSpace M] (h : t + 2 ≤ r) :
    Function.Injective (sobolevLaplacianMeanZero A h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hu' : (u : A.sobolevSpace r) ∈ (sobolevLaplacian A h).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← coe_sobolevLaplacianMeanZero_apply, hu,
      Submodule.coe_zero]
  exact Subtype.ext (Submodule.disjoint_def.1
    (disjoint_ker_sobolevLaplacian_ker_sobolevIntegralL h) _ hu' u.property)

private theorem surjective_sobolevLaplacianMeanZero [PreconnectedSpace M] (h : t + 2 = r) :
    Function.Surjective (sobolevLaplacianMeanZero A h.le) := by
  rintro ⟨f, hf⟩
  rw [← range_sobolevLaplacian h] at hf
  obtain ⟨u, rfl⟩ := hf
  -- Remove from `u` its component in `ker Δ⁺`.
  obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1
    ((isTopCompl_ker_sobolevLaplacian_ker_sobolevIntegralL (A := A) h.le).isCompl.sup_eq_top ▸
      Submodule.mem_top (x := u))
  have hk' : sobolevLaplacian A h.le k = 0 := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker]
    exact hk
  refine ⟨⟨w, hw⟩, Subtype.ext ((coe_sobolevLaplacianMeanZero_apply h.le _).trans ?_)⟩
  simp only [ContinuousLinearMap.coe_coe, map_add, hk', zero_add]

private theorem bijective_sobolevLaplacianMeanZero [PreconnectedSpace M] (h : t + 2 = r) :
    Function.Bijective (sobolevLaplacianMeanZero A h.le) :=
  ⟨injective_sobolevLaplacianMeanZero h.le, surjective_sobolevLaplacianMeanZero h⟩

variable (A) in
/-- The Laplacian from the functions of mean zero in `H^r` onto those in `H^t`, as a linear
equivalence. -/
private noncomputable def sobolevLaplacianMeanZeroLinearEquiv [PreconnectedSpace M]
    (h : t + 2 = r) : (A.sobolevIntegralL r).ker ≃ₗ[ℝ] (A.sobolevIntegralL t).ker :=
  .ofBijective (sobolevLaplacianMeanZero A h.le) (bijective_sobolevLaplacianMeanZero h)

private theorem coe_sobolevLaplacianMeanZeroLinearEquiv_apply [PreconnectedSpace M]
    (h : t + 2 = r) (u : (A.sobolevIntegralL r).ker) :
    (sobolevLaplacianMeanZeroLinearEquiv A h u : A.sobolevSpace t) = sobolevLaplacian A h.le u := by
  rw [sobolevLaplacianMeanZeroLinearEquiv, LinearEquiv.ofBijective_apply,
    coe_sobolevLaplacianMeanZero_apply]

variable (A) in
/-- **The inverse of the Laplacian on functions of mean zero.** On a compact connected Riemannian
manifold without boundary, the Laplacian `Δ⁺ : H^r → H^t`, `r = t + 2`, restricts to an isomorphism
of Banach spaces from the functions of mean zero in `H^r` onto those in `H^t`, for every real
order `t`. Its inverse is the bounded inverse `H^t_0 → H^(t + 2)_0` of the Laplacian. -/
noncomputable def sobolevLaplacianMeanZeroEquiv [PreconnectedSpace M] (h : t + 2 = r) :
    (A.sobolevIntegralL r).ker ≃L[ℝ] (A.sobolevIntegralL t).ker :=
  (sobolevLaplacianMeanZeroLinearEquiv A h).toContinuousLinearEquivOfBounds
    ‖sobolevLaplacian A h.le‖ (exists_norm_le_mul_norm_sobolevLaplacian (A := A) h).choose
    (fun u ↦ by
      have hu := (sobolevLaplacian A h.le).le_opNorm u
      rwa [← coe_sobolevLaplacianMeanZeroLinearEquiv_apply h, Submodule.norm_coe,
        Submodule.norm_coe] at hu)
    fun f ↦ by
      have hu := (exists_norm_le_mul_norm_sobolevLaplacian (A := A) h).choose_spec.2
        ((sobolevLaplacianMeanZeroLinearEquiv A h).symm f)
        (LinearMap.mem_ker.1 ((sobolevLaplacianMeanZeroLinearEquiv A h).symm f).property)
      rwa [← coe_sobolevLaplacianMeanZeroLinearEquiv_apply, LinearEquiv.apply_symm_apply,
        Submodule.norm_coe, Submodule.norm_coe] at hu

/-- `TauCeti.Manifold.sobolevLaplacianMeanZeroEquiv` is the Laplacian. -/
@[simp]
theorem coe_sobolevLaplacianMeanZeroEquiv_apply [PreconnectedSpace M] (h : t + 2 = r)
    (u : (A.sobolevIntegralL r).ker) :
    (sobolevLaplacianMeanZeroEquiv A h u : A.sobolevSpace t) = sobolevLaplacian A h.le u :=
  coe_sobolevLaplacianMeanZeroLinearEquiv_apply h u

/-- The inverse of the Laplacian on functions of mean zero solves the Poisson equation: for
`f ∈ H^t` of mean zero, `u = Δ⁺⁻¹ f` satisfies `Δ⁺u = f`. -/
@[simp]
theorem sobolevLaplacian_sobolevLaplacianMeanZeroEquiv_symm_apply [PreconnectedSpace M]
    (h : t + 2 = r) (f : (A.sobolevIntegralL t).ker) :
    sobolevLaplacian A h.le ((sobolevLaplacianMeanZeroEquiv A h).symm f) = f := by
  rw [← coe_sobolevLaplacianMeanZeroEquiv_apply h, ContinuousLinearEquiv.apply_symm_apply]

/-- **The Poisson equation on a closed connected manifold**: for `f ∈ H^t` of mean zero there is
exactly one `u ∈ H^(t + 2)` of mean zero with `Δ⁺u = f`, for every real order `t`. -/
theorem existsUnique_sobolevLaplacian_eq [PreconnectedSpace M] (h : t + 2 = r)
    {f : A.sobolevSpace t} (hf : A.sobolevIntegralL t f = 0) :
    ∃! u : A.sobolevSpace r, A.sobolevIntegralL r u = 0 ∧ sobolevLaplacian A h.le u = f := by
  set u : A.sobolevSpace r :=
    ((sobolevLaplacianMeanZeroEquiv A h).symm ⟨f, LinearMap.mem_ker.2 hf⟩).val
  have hu : A.sobolevIntegralL r u = 0 ∧ sobolevLaplacian A h.le u = f :=
    ⟨LinearMap.mem_ker.1 ((sobolevLaplacianMeanZeroEquiv A h).symm _).property,
      sobolevLaplacian_sobolevLaplacianMeanZeroEquiv_symm_apply h _⟩
  refine ⟨u, hu, fun v hv ↦ sub_eq_zero.1 (Submodule.disjoint_def.1
    (disjoint_ker_sobolevLaplacian_ker_sobolevIntegralL h.le) (v - u) ?_ ?_)⟩ <;>
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
  · rw [hv.2, hu.2, sub_self]
  · rw [hv.1, hu.1, sub_self]

end MeanZero

end TauCeti.Manifold
