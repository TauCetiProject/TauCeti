/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Symplectic.Liouville.VectorField.MorseIndex
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Weinstein handles

Let `σ = dα` be an exact symplectic form on a manifold `M`, with Liouville field `Z`, `ι_Z σ = α`,
and let `p` be a zero of `Z`. If `Z` is gradient-like near `p` for a function `φ` with a
nondegenerate critical point of index `k` at `p`, then `(M, α)` is a **Weinstein `k`-handle** near
`p` (`TauCeti.IsWeinsteinHandleAt`). In a neighbourhood `U` of `p`, the **core** of the handle is
the local stable set of `p`, of the points whose trajectory stays in `U` forward in time and
converges to `p` as `t → ∞`, and the **cocore** is the local unstable set, of the points whose
trajectory stays in `U` backward in time and converges to `p` as `t → -∞`.

On a Hausdorff manifold without boundary, the index is at most half the dimension
(`TauCeti.IsWeinsteinHandleAt.two_mul_le_finrank`). For `U` small, the local core and cocore meet
only at `p`: no trajectory that stays in `U` for all time, but the constant one, converges to `p` in
both directions of time
(`TauCeti.IsWeinsteinHandleAt.exists_mem_nhds_forall_isMIntegralCurve_eq`). Trajectories that leave
`U` and return are not excluded. Every zero of the Liouville field of a Weinstein manifold is such a
handle (`TauCeti.IsWeinstein.isWeinsteinHandleAt`).

As for `TauCeti.IsWeinstein`, the Riemannian metric is a `Bundle.RiemannianBundle` instance and is
not assumed continuous. For a continuous metric on a finite-dimensional manifold without boundary,
the inequality also makes the zero hyperbolic.

## Main definitions

* `TauCeti.IsWeinsteinHandleAt`: the Liouville structure is a Weinstein `k`-handle near `p`.

## Main results

* `TauCeti.IsWeinstein.isWeinsteinHandleAt`: the zeros of the Liouville field of a Weinstein
  manifold are Weinstein handles.
* `TauCeti.IsWeinsteinHandleAt.eq_zero`: the center of a Weinstein handle is a zero of the
  Liouville field.
* `TauCeti.IsWeinsteinHandleAt.two_mul_le_finrank`: on a Hausdorff manifold without boundary, the
  index is at most half the dimension.
* `TauCeti.IsWeinsteinHandleAt.exists_mem_nhds_forall_isMIntegralCurve_eq`: in a small
  neighbourhood of `p`, the local core and the local cocore meet only at `p`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §5.2 (Weinstein handles).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11.
* K. Cieliebak, Y. Eliashberg, *Flexible Weinstein manifolds*, arXiv:1305.1635, §3.1
  (gradient-like vector fields).
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The exact symplectic form `σ = dα` with Liouville field `Z` is a **Weinstein `k`-handle** near
`p`, for the Riemannian metric of the `Bundle.RiemannianBundle` instance: some function `φ`, smooth
at `p` and with a nondegenerate critical point of index `k` there, satisfies
`dφ(Z) ≥ δ (|Z|² + |dφ|²)` near `p` for some `δ > 0`, with `|dφ|` the dual norm. So `p` is a zero of
`Z` (`TauCeti.IsWeinsteinHandleAt.eq_zero`).

The metric is not assumed continuous, and without continuity the zero of `Z` can be degenerate. On
the plane with `σ = dx ∧ dy`, the field `Z = (x - 6xy², 2y³)` satisfies the inequality near `0` for
`φ = x² + y²` and some metric that is not continuous, although the derivative of `Z` at `0` kills
`∂_y`. The Weinstein handles of the literature (Ganatra–Pardon–Shende, §5.2, with the gradient-like
condition of Cieliebak–Eliashberg for some Riemannian metric, understood to be smooth) are the case
of a continuous metric, for which the zero is nondegenerate on a finite-dimensional manifold without
boundary. Results that need hyperbolic zeros assume `IsContinuousRiemannianBundle`. -/
structure IsWeinsteinHandleAt (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (Z : (x : M) → TangentSpace I x) (p : M) (k : ℕ) : Prop where
  /-- The two-form is nondegenerate. -/
  isNondegenerate : σ.IsNondegenerate
  /-- The one-form is a primitive of the two-form. -/
  mextDeriv_eq : mextDeriv α.val = σ.val
  /-- The field `Z` is the Liouville field of `α`. -/
  interior_eq : RoughForm.interior Z σ.val = α.val
  /-- The Liouville field is gradient-like near `p` for a function with a nondegenerate critical
  point of index `k` at `p`. -/
  exists_gradientLike : ∃ φ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ φ p ∧
    IsManifoldNondegenerateCriticalPoint I φ p ∧ manifoldMorseIndex I φ p = k ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 p,
        δ * (‖Z x‖ ^ 2 + ‖mvfderiv I φ x‖ ^ 2) ≤ mvfderiv I φ x (Z x)

variable {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {φ : M → ℝ} {p : M} {k : ℕ}

/-- **The zeros of the Liouville field of a Weinstein manifold are Weinstein handles**, whose index
is the Morse index of the function of the Weinstein manifold. -/
theorem IsWeinstein.isWeinsteinHandleAt (h : IsWeinstein σ α Z φ) (hp : Z p = 0) :
    IsWeinsteinHandleAt σ α Z p (manifoldMorseIndex I φ p) := by
  obtain ⟨W, hW⟩ := h.exists_isLiouvilleCompletion
  obtain ⟨δ, hδ, hle⟩ := h.gradientLike
  exact ⟨hW.isNondegenerate, hW.mextDeriv_eq, h.interior_eq, φ, h.isMorse.contMDiff p,
    h.isMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (h.eq_zero_iff.1 hp), rfl,
    δ, hδ, .of_forall hle⟩

namespace IsWeinsteinHandleAt

/-- The center of a Weinstein handle is a zero of the Liouville field: there `dφ = 0`, so the
gradient-like inequality gives `|Z| = 0`. -/
theorem eq_zero (h : IsWeinsteinHandleAt σ α Z p k) : Z p = 0 := by
  obtain ⟨φ, -, hφp, -, δ, hδ, hle⟩ := h.exists_gradientLike
  by_contra hZ
  have := norm_pos_iff.2 hZ
  have h0 := hle.self_of_nhds
  rw [mem_criticalPoints.1 hφp.mem_criticalPoints, zero_apply] at h0
  exact h0.not_gt (by positivity)

/-- The Liouville field of a Weinstein handle is smooth. -/
theorem contMDiff [FiniteDimensional ℝ E] (h : IsWeinsteinHandleAt σ α Z p k) :
    ContMDiff I I.tangent ∞ (T% Z) :=
  h.isNondegenerate.contMDiff_of_interior_eq h.interior_eq

/-- The Liouville field of a Weinstein handle is a Liouville vector field of its symplectic form,
`L_Z σ = σ`. -/
theorem isLiouvilleVectorField [FiniteDimensional ℝ E] (h : IsWeinsteinHandleAt σ α Z p k) :
    IsLiouvilleVectorField σ.val Z :=
  isLiouvilleVectorField_of_interior_eq (α.isSmoothForm.of_le (by simp))
    (h.contMDiff.mdifferentiable (by simp)) h.mextDeriv_eq h.interior_eq

/-- **The index of a Weinstein handle is at most half the dimension**, on a Hausdorff manifold
without boundary. -/
theorem two_mul_le_finrank [I.Boundaryless] [T2Space M] (h : IsWeinsteinHandleAt σ α Z p k) :
    2 * k ≤ finrank ℝ E := by
  obtain ⟨φ, hφ, hφp, rfl, δ, hδ, hle⟩ := h.exists_gradientLike
  by_cases hE : Module.Finite ℝ E
  · refine h.isLiouvilleVectorField.two_mul_manifoldMorseIndex_le_finrank
      (h.isNondegenerate.nondegenerate_bilinFormAt p) (h.contMDiff.of_le (by simp)) h.eq_zero
      (hφ.of_le (by simp)) hφp.mem_criticalPoints (hle.mono fun x hx ↦ le_trans ?_ hx)
    positivity
  · have := manifoldMorseIndex_le_finrank (I := I) (f := φ) (x := p)
    rw [finrank_of_not_finite hE] at this ⊢
    omega

/-- **The local core and the local cocore of a Weinstein handle meet only at the zero.** The zero
`p` has a neighbourhood `U` such that the only trajectory of the Liouville field which stays in `U`
for all time and converges to `p` both forward and backward in time is the constant one. -/
theorem exists_mem_nhds_forall_isMIntegralCurve_eq (h : IsWeinsteinHandleAt σ α Z p k) :
    ∃ U ∈ 𝓝 p, ∀ γ : ℝ → M, IsMIntegralCurve γ Z → (∀ t, γ t ∈ U) →
      Tendsto γ atTop (𝓝 p) → Tendsto γ atBot (𝓝 p) → ∀ t, γ t = p := by
  obtain ⟨φ, hφ, -, -, δ, hδ, hle⟩ := h.exists_gradientLike
  refine ⟨_, (hφ.eventually_mdifferentiableAt (by simp)).and hle, fun γ hγ hγU htop hbot t ↦ ?_⟩
  refine hγ.apply_eq_of_tendsto_atTop_of_tendsto_atBot (fun s ↦ (hγU s).1) (fun s hs ↦ ?_)
    hφ.continuousAt htop hbot t
  have := norm_pos_iff.2 hs
  exact lt_of_lt_of_le (by positivity) (hγU s).2

end IsWeinsteinHandleAt

end TauCeti
