/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
import TauCeti.Analysis.InnerProductSpace.Trace.Positive

/-!
# The Ricci pinching cones

For a real number `s`, the *Ricci pinching cone* `C(s)` on an `n`-dimensional real inner product
space `V` consists of the algebraic curvature tensors whose Ricci contraction is bounded below by
`s / n` times the scalar contraction:

`Ric(u, u) ≥ (s / n) Scal ‖u‖²` for all `u`.

In dimension three this is Hamilton's family `{Ric ≥ (s / 3) Scal Id}`, `0 ≤ s < 1`, which
runs from the cone of nonnegative Ricci curvature at `s = 0` towards the tensors of constant
curvature at `s = 1`, and through which positive Ricci curvature is pinched towards constant
curvature along the three-dimensional Ricci flow. At the endpoint, `C(1)` consists of the tensors
with vanishing trace-free Ricci contraction; in dimension at most three these are all multiples of
the constant-curvature tensor, of either sign, and the round ray is the part with nonnegative
scalar contraction.

Each `C(s)` is a closed convex cone, an intersection of closed half-spaces. For `s < 1` its
members have nonnegative scalar contraction, by taking the trace of the defining inequality, so
the family decreases with `s` on `s < 1`, and for `0 ≤ s < 1` it lies in the nonnegative-Ricci
cone. The nonnegative multiples of the constant-curvature tensor lie in `C(s)` for every `s ≤ 1`,
and the cones are invariant under linear isometric equivalences.

## Main definitions

* `TauCeti.FourTensor.ricciPinchingCone V s`: the cone `C(s)`.

## Main results

* `TauCeti.FourTensor.ricciPinchingCone_zero`: `C(0)` is the nonnegative-Ricci cone.
* `TauCeti.FourTensor.scalar_nonneg_of_mem_ricciPinchingCone`: members of `C(s)`, `s < 1`, have
  nonnegative scalar contraction.
* `TauCeti.FourTensor.ricciPinchingCone_anti`: `C(t) ≤ C(s)` for `s ≤ t < 1`.
* `TauCeti.FourTensor.ricciPinchingCone_le_nonnegRicciCone`: `C(s)` lies in the nonnegative-Ricci
  cone for `0 ≤ s < 1`.
* `TauCeti.FourTensor.smul_constantCurvature_mem_ricciPinchingCone`: the round ray lies in `C(s)`
  for `s ≤ 1`.
* `TauCeti.FourTensor.mem_ricciPinchingCone_one_iff`: `C(1)` consists of the tensors with
  vanishing trace-free Ricci contraction.
* `TauCeti.FourTensor.eq_scalarPart_of_mem_ricciPinchingCone_one`: in dimension at most three,
  `C(1)` consists of multiples of the constant-curvature tensor, of either sign.
* `TauCeti.FourTensor.comap_algebraicCurvaturePullback_ricciPinchingCone`: orthogonal invariance.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* P. Topping, *Lectures on the Ricci flow*, LMS Lecture Note Series 325 (2006), §9.7.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {s t : ℝ}

variable (V) in
/-- The Ricci pinching cone `C(s)`: the algebraic curvature tensors with
`Ric(u, u) ≥ (s / n) Scal ‖u‖²` for all `u`, where `n` is the dimension of `V`. -/
noncomputable def ricciPinchingCone (s : ℝ) : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ u : V, (ProperCone.positive ℝ ℝ).comap
    ((LinearMap.toContinuousLinearMap
        (LinearMap.applyₗ u ∘ₗ LinearMap.applyₗ u ∘ₗ ricci -
          (s / finrank ℝ V * ‖u‖ ^ 2) • scalar)).comp
      (algebraicCurvatureSubmodule V).subtypeL)

/-- Membership in the pinching cone `C(s)` is the pointwise lower bound
`(s / n) Scal ‖u‖² ≤ Ric(u, u)` on the Ricci quadratic form. This is not a `simp` lemma: at
`s = 1` the `simp` normal form of membership is `mem_ricciPinchingCone_one_iff`. -/
theorem mem_ricciPinchingCone {r : algebraicCurvatureSubmodule V} :
    r ∈ ricciPinchingCone V s ↔
      ∀ u, s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u := by
  simp [ricciPinchingCone, mul_right_comm]

variable (V) in
/-- At `s = 0` the pinching cone is the nonnegative-Ricci cone. -/
@[simp]
theorem ricciPinchingCone_zero : ricciPinchingCone V 0 = nonnegRicciCone V := by
  ext r
  simp [mem_ricciPinchingCone]

/-- Taking the metric trace of the pinching inequality: a member of `C(s)` has
`s Scal ≤ Scal`. -/
theorem mul_scalar_le_scalar_of_mem_ricciPinchingCone {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ ricciPinchingCone V s) : s * scalar r.val ≤ scalar r.val := by
  have h := LinearMap.BilinMap.metricTrace_nonneg
    (B := ricci r.val - (s / finrank ℝ V * scalar r.val) • innerₗ V) fun u => by
      simpa [real_inner_self_eq_norm_sq] using mem_ricciPinchingCone.mp hr u
  have hsub := map_sub LinearMap.BilinMap.metricTrace (ricci r.val)
    ((s / finrank ℝ V * scalar r.val) • innerₗ V)
  rw [hsub, map_smul, LinearMap.BilinMap.metricTrace_inner, ← scalar_apply, smul_eq_mul,
    sub_nonneg] at h
  rcases eq_or_ne (finrank ℝ V : ℝ) 0 with hn | hn
  · -- In dimension zero every algebraic curvature tensor vanishes.
    rw [(mem_algebraicCurvatureSubmodule.mp r.property).eq_zero_of_finrank_le_one
      (by rw [Nat.cast_eq_zero.mp hn]; exact Nat.zero_le 1), map_zero, mul_zero]
  · rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hn] at h

/-- A member of the pinching cone `C(s)` with `s < 1` has nonnegative scalar contraction. -/
theorem scalar_nonneg_of_mem_ricciPinchingCone (hs : s < 1) {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ ricciPinchingCone V s) : 0 ≤ scalar r.val := by
  have h := mul_scalar_le_scalar_of_mem_ricciPinchingCone hr
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

/-- The pinching cones decrease with the pinching constant below `1`: `C(t) ≤ C(s)` for
`s ≤ t < 1`. -/
theorem ricciPinchingCone_anti (hst : s ≤ t) (ht : t < 1) :
    ricciPinchingCone V t ≤ ricciPinchingCone V s := fun r hr =>
  mem_ricciPinchingCone.mpr fun u => by
    have hS := scalar_nonneg_of_mem_ricciPinchingCone ht hr
    refine le_trans ?_ (mem_ricciPinchingCone.mp hr u)
    gcongr

/-- For `0 ≤ s < 1` the pinching cone `C(s)` lies in the nonnegative-Ricci cone. -/
theorem ricciPinchingCone_le_nonnegRicciCone (hs : 0 ≤ s) (hs' : s < 1) :
    ricciPinchingCone V s ≤ nonnegRicciCone V :=
  (ricciPinchingCone_anti hs hs').trans_eq (ricciPinchingCone_zero V)

/-- The round ray lies in every pinching cone `C(s)` with `s ≤ 1`: a nonnegative multiple of the
constant-curvature tensor has `Ric = (Scal / n) ⟪·, ·⟫`. -/
theorem smul_constantCurvature_mem_ricciPinchingCone {κ : ℝ} (hκ : 0 ≤ κ) (hs : s ≤ 1) :
    (⟨κ • constantCurvature V, Submodule.smul_mem _ κ (mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature)⟩ : algebraicCurvatureSubmodule V) ∈
      ricciPinchingCone V s :=
  mem_ricciPinchingCone.mpr fun u => by
    -- The trace-free Ricci contraction of the round tensor vanishes, so the inequality reads
    -- `s Ric(u, u) ≤ Ric(u, u)`, and its Ricci contraction is nonnegative.
    have hT : tracelessRicci (κ • constantCurvature V) u u = 0 := by simp
    rw [tracelessRicci_apply_apply, real_inner_self_eq_norm_sq, sub_eq_zero] at hT
    have hric : 0 ≤ ricci (κ • constantCurvature V) u u := by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hκ (mem_nonnegRicciCone.mp
        (nonnegSectionalCurvatureCone_le_nonnegRicciCone
          (nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone
            constantCurvature_mem_nonnegCurvatureOperatorCone)) u)
    calc s / finrank ℝ V * scalar (κ • constantCurvature V) * ‖u‖ ^ 2
        = s * (scalar (κ • constantCurvature V) / finrank ℝ V * ‖u‖ ^ 2) := by ring
      _ = s * ricci (κ • constantCurvature V) u u := by rw [hT]
      _ ≤ ricci (κ • constantCurvature V) u u := mul_le_of_le_one_left hric hs

/-- **The endpoint of the pinching family.** A tensor lies in `C(1)` exactly when its trace-free
Ricci contraction vanishes, that is, when `Ric = (Scal / n) ⟪·, ·⟫`: the trace-free Ricci
contraction is then a symmetric form that is nonnegative on the diagonal with zero trace. -/
@[simp]
theorem mem_ricciPinchingCone_one_iff {r : algebraicCurvatureSubmodule V} :
    r ∈ ricciPinchingCone V 1 ↔ tracelessRicci r.val = 0 := by
  have hT (u : V) : tracelessRicci r.val u u =
      ricci r.val u u - 1 / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 := by
    rw [tracelessRicci_apply_apply, real_inner_self_eq_norm_sq]
    ring
  rw [mem_ricciPinchingCone]
  refine ⟨fun h => ?_, fun h u => ?_⟩
  · exact LinearMap.BilinMap.eq_zero_of_isSymm_of_metricTrace_eq_zero
      (mem_algebraicCurvatureSubmodule.mp r.property).isSymm_tracelessRicci
      (fun u => by rw [hT]; linarith [h u]) (metricTrace_tracelessRicci _)
  · have h0 := hT u
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h0
    linarith

/-- **The constant-curvature endpoint.** In dimension at most three, the tensors of `C(1)` are
the multiples of the constant-curvature tensor, of either sign: an algebraic curvature tensor is
there the sum of its trace-free Ricci part and its scalar part, and the first vanishes on `C(1)`.
Each cone `C(s)` with `s < 1` lies in the half-space of nonnegative scalar contraction, so their
intersection is contained in the round ray, the nonnegative multiples. -/
theorem eq_scalarPart_of_mem_ricciPinchingCone_one (hV : finrank ℝ V ≤ 3)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ ricciPinchingCone V 1) :
    r.val = scalarPart r.val := by
  simpa [tracelessRicciPart_apply, mem_ricciPinchingCone_one_iff.mp hr] using
    (mem_algebraicCurvatureSubmodule.mp
      r.property).eq_tracelessRicciPart_add_scalarPart_of_finrank_le_three hV

/-- The pinching cones are invariant under linear isometric equivalences. -/
theorem comap_algebraicCurvaturePullback_ricciPinchingCone (e : W ≃ₗᵢ[ℝ] V) :
    (ricciPinchingCone W s).comap
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      ricciPinchingCone V s := by
  ext r
  simp only [ProperCone.mem_comap, mem_ricciPinchingCone, coe_algebraicCurvaturePullback,
    ricci_compContinuousLinearMap_linearIsometryEquiv,
    scalar_compContinuousLinearMap_linearIsometryEquiv, e.toLinearEquiv.finrank_eq]
  simp only [← e.norm_map]
  exact (e.surjective.forall
    (p := fun u => s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u)).symm

end TauCeti.FourTensor
