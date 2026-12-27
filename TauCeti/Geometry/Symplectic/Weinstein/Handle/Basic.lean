/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Curve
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
only at `p`, since `φ < φ p` on the rest of the core and `φ p < φ` on the rest of the cocore: no
trajectory that stays in `U` for all time, but the constant one, converges to `p` in both directions
of time (`TauCeti.IsWeinsteinHandleAt.exists_mem_nhds_forall_isMIntegralCurve_eq`). Trajectories
that leave `U` and return are not excluded. Every zero of the
Liouville field of a Weinstein manifold is such a handle
(`TauCeti.IsWeinstein.isWeinsteinHandleAt`).

As for `TauCeti.IsWeinstein`, the Riemannian metric is a `Bundle.RiemannianBundle` instance and is
not assumed continuous. For a continuous metric the inequality also makes the zero hyperbolic.

## Main definitions

* `TauCeti.IsWeinsteinHandleAt`: the Liouville structure is a Weinstein `k`-handle near `p`.

## Main results

* `TauCeti.IsWeinstein.isWeinsteinHandleAt`: the zeros of the Liouville field of a Weinstein
  manifold are Weinstein handles.
* `TauCeti.IsWeinsteinHandleAt.two_mul_le_finrank`: on a Hausdorff manifold without boundary, the
  index is at most half the dimension.
* `TauCeti.IsWeinsteinHandleAt.exists_mem_nhds_forall_isMIntegralCurve_eq`: in a small
  neighbourhood of `p`, the local core and the local cocore meet only at `p`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §5.2 (Weinstein handles).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11.
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The exact symplectic form `σ = dα` with Liouville field `Z` is a **Weinstein `k`-handle** near
`p`, for the Riemannian metric of the `Bundle.RiemannianBundle` instance: `p` is a zero of `Z`, and
some function `φ`, smooth at `p` and with a nondegenerate critical point of index `k` there,
satisfies `dφ(Z) ≥ δ (|Z|² + |dφ|²)` near `p` for some `δ > 0`, with `|dφ|` the dual norm. The
metric is not assumed continuous. -/
structure IsWeinsteinHandleAt (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (Z : (x : M) → TangentSpace I x) (p : M) (k : ℕ) : Prop where
  /-- The two-form is nondegenerate. -/
  isNondegenerate : σ.IsNondegenerate
  /-- The one-form is a primitive of the two-form. -/
  mextDeriv_eq : mextDeriv α.val = σ.val
  /-- The field `Z` is the Liouville field of `α`. -/
  interior_eq : RoughForm.interior Z σ.val = α.val
  /-- The point `p` is a zero of the Liouville field. -/
  eq_zero : Z p = 0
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
  exact ⟨hW.isNondegenerate, hW.mextDeriv_eq, h.interior_eq, hp, φ, h.isMorse.contMDiff p,
    h.isMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (h.eq_zero_iff.1 hp), rfl,
    δ, hδ, .of_forall hle⟩

namespace IsWeinsteinHandleAt

/-- The Liouville field of a Weinstein handle is smooth. -/
theorem contMDiff [FiniteDimensional ℝ E] (h : IsWeinsteinHandleAt σ α Z p k) :
    ContMDiff I I.tangent ∞ (T% Z) :=
  h.isNondegenerate.contMDiff_of_interior_eq h.interior_eq

/-- The Liouville field of a Weinstein handle is a Liouville vector field of its symplectic form,
`L_Z σ = σ`. -/
theorem isLiouvilleVectorField [FiniteDimensional ℝ E] (h : IsWeinsteinHandleAt σ α Z p k) :
    IsLiouvilleVectorField σ.val Z := by
  have := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    (h.contMDiff.mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, h.interior_eq])
  rwa [h.mextDeriv_eq] at this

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

/-- **The local core and the local cocore of a Weinstein handle meet only at the zero.** The zero `p` has a
neighbourhood `U` such that the only trajectory of the Liouville field which stays in `U` for all time
and converges to `p` both forward and backward in time is the constant one. -/
theorem exists_mem_nhds_forall_isMIntegralCurve_eq (h : IsWeinsteinHandleAt σ α Z p k) :
    ∃ U ∈ 𝓝 p, ∀ γ : ℝ → M, IsMIntegralCurve γ Z → (∀ t, γ t ∈ U) →
      Tendsto γ atTop (𝓝 p) → Tendsto γ atBot (𝓝 p) → ∀ t, γ t = p := by
  obtain ⟨φ, hφ, -, -, δ, hδ, hle⟩ := h.exists_gradientLike
  have hφd : ∀ᶠ x in 𝓝 p, MDifferentiableAt I 𝓘(ℝ) φ x :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hφ.of_le (by simp))).mono
      fun x hx ↦ hx.mdifferentiableAt one_ne_zero
  refine ⟨_, hφd.and hle, fun γ hγ hγU htop hbot t ↦ ?_⟩
  -- `φ` is monotone along `γ` and has the same limit at both ends, so it is constant along `γ`.
  have hd (s : ℝ) : HasDerivAt (φ ∘ γ) (mvfderiv I φ (γ s) (Z (γ s))) s :=
    Manifold.hasDerivAt_comp_curve (hγU s).1 (hγ s)
  have hmono : Monotone (φ ∘ γ) :=
    monotone_of_hasDerivAt_nonneg hd fun s ↦ le_trans (by positivity) (hγU s).2
  have hlim := hφ.continuousAt.tendsto
  have hconst : φ ∘ γ = fun _ ↦ φ p := funext fun s ↦
    (hmono.ge_of_tendsto (hlim.comp htop) s).antisymm (hmono.le_of_tendsto (hlim.comp hbot) s)
  -- So `dφ(Z) = 0` along `γ`, hence `Z = 0`, and `γ` is constant.
  have hZ (s : ℝ) : Z (γ s) = 0 := by
    have h0 := (hγU s).2
    rw [(hd s).unique (hconst ▸ hasDerivAt_const s (φ p))] at h0
    have h1 := nonpos_of_mul_nonpos_right h0 hδ
    exact norm_eq_zero.1 (sq_nonpos_iff _ |>.1 (by linarith [sq_nonneg ‖mvfderiv I φ (γ s)‖]))
  have := I.t1Space M
  exact tendsto_const_nhds_iff.1 (htop.congr fun s ↦ hγ.apply_eq_of_forall_eq_zero hZ t s)

end IsWeinsteinHandleAt

end TauCeti
