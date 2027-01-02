/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.TameMetric

/-!
# Uniform tameness in the charts of a manifold, and bounds on Hamiltonians

Let `ω` be a nondegenerate two-form on a manifold `M` with finite-dimensional model space, and let
`J(z, x)` be almost complex structures on the tangent spaces of `M` depending on a parameter `z` in
a compact set `D`, continuous in the charts at the points of a set `Q ⊆ M` and tamed by `ω` at the
points of `Q`. This file compares the energy form `ω(v, J(z, x) v)` at points `x ∈ Q` with other
quantities attached to a tangent vector `v`.

* Near any point `x₀`, if `Q` is closed, it bounds the square of the coordinate of `v` in the
  trivialization of the tangent bundle at `x₀`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_mul_norm_chart_sq_le`). This refines
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le` to the chart
  coordinates, which are not the differential of a map defined on all of `M`.
* If `Q` is compact, it bounds the square `dK_z(v)²` of the differentials of Hamiltonians `K_z`
  whose Hamiltonian vector fields are continuous in the charts at the points of `Q`, uniformly in
  `z ∈ D` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_mvfderiv_le`).
* At a point where `dK(v)² ≤ C ω(v, j v)` for every `v`, the energy form of the Hamiltonian vector
  field `X_K` is at most `C`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_hamiltonianVectorField_le`).

These are the pointwise estimates behind energy bounds for Floer solutions with values in `Q`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.1,
  on the energy of curves for tame almost complex structures and its comparison with the norm of
  the derivative.
-/

public section

open Bundle Filter Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

/-- **The energy form bounds the chart coordinates near a point.** Let `Q ⊆ M` be closed and let
the structures `J(z, x)`, for `z` in a compact set `D`, be continuous in the chart at `x₀` and tamed
by `ω` at the points of `Q`. There are `r > 0`, such that the closed ball of radius `r` about the
chart coordinate of `x₀` lies in the chart target, and `c > 0` such that `c ‖ξ‖² ≤ ω(v, J(z, x) v)`
for every `z ∈ D`, every point `x ∈ Q` with chart coordinate in that ball and every tangent vector
`v` at `x`, where `ξ` is the coordinate of `v` in the trivialization of the tangent bundle at
`x₀`. -/
theorem IsNondegenerate.exists_forall_mul_norm_chart_sq_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsClosed Q) {x₀ : M}
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I x₀ J) (D ×ˢ (extChartAt I x₀).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) :
    ∃ r > 0, closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧ ∃ c > 0,
      ∀ z ∈ D, ∀ x ∈ (extChartAt I x₀).source ∩ Q,
        extChartAt I x₀ x ∈ closedBall (extChartAt I x₀ x₀) r → ∀ v : TangentSpace I x,
          c * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖ ^ 2 ≤
            hω.symplecticFormAt x v (J z x v) := by
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  -- The chart coordinates of the points of `Q` in the closed ball form a compact set.
  set K := closedBall (extChartAt I x₀ x₀) r ∩ (extChartAt I x₀).symm ⁻¹' Q
  have hKt : K ⊆ (extChartAt I x₀).target := inter_subset_left.trans hrt
  have hK : IsCompact K := (isCompact_closedBall _ r).of_isClosed_subset
    (((continuousOn_extChartAt_symm x₀).mono hrt).preimage_isClosed_of_isClosed
      isClosed_closedBall hQ) inter_subset_left
  obtain ⟨c, hc, _, hcb⟩ := hω.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq x₀ hD hK hKt
    (hJ.mono (prod_mono subset_rfl hKt)) fun z hz y hy ↦ hJt z hz _ hy.2
  refine ⟨r, hr, hrt, c, hc, fun z hz x ⟨hx, hxQ⟩ hxr v ↦ ?_⟩
  have hxT := TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  have hxK : extChartAt I x₀ x ∈ K :=
    ⟨hxr, by rwa [mem_preimage, (extChartAt I x₀).left_inv hx]⟩
  have h := (hcb z hz _ hxK
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v)).1
  rwa [(extChartAt I x₀).left_inv hx, Trivialization.symmL_continuousLinearMapAt _ hxT,
    ← hω.symplecticFormAt_apply] at h

/-- **The energy form bounds the differentials of Hamiltonians on a compact set.** Let `Q ⊆ M` be
compact and let the structures `J(z, x)`, for `z` in a compact set `D`, be continuous in the charts
at the points of `Q` and tamed by `ω` at the points of `Q`. If the Hamiltonian vector fields of the
Hamiltonians `K z` are continuous in the charts at the points of `Q`, there is a constant `C` with
`dK_z(v)² ≤ C ω(v, J(z, x) v)` for every `z ∈ D`, `x ∈ Q` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_forall_sq_mvfderiv_le [T2Space M] (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) {K : P → M → ℝ}
    (hX : ∀ x ∈ Q, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x K)
      (D ×ˢ (extChartAt I x).target)) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) := by
  have h0 {z : P} (hz : z ∈ D) {x : M} (hx : x ∈ Q) (v : TangentSpace I x) :
      0 ≤ hω.symplecticFormAt x v (J z x v) :=
    SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz x hx) v
  suffices h : ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, x ∈ Q → ∀ v : TangentSpace I x,
      mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, fun z hz x hx ↦ h z hz x hx hx⟩
  -- The local constants near the points of `Q` combine, through finitely many of them, into one.
  refine hQ.induction_on (p := fun S ↦ ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ S, x ∈ Q →
      ∀ v : TangentSpace I x, mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v))
    ⟨0, le_rfl, fun _ _ _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun z hz x hx ↦ h z hz x (hst hx)⟩)
    (fun _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, _, h₂⟩ ↦ ⟨max C₁ C₂, le_max_of_le_left hC₁, fun z hz x hx hxQ v ↦
      hx.elim (fun hx ↦ (h₁ z hz x hx hxQ v).trans <|
          mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 hz hxQ v))
        fun hx ↦ (h₂ z hz x hx hxQ v).trans <|
          mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 hz hxQ v)⟩) fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr, hrt, c, hc, hcb⟩ :=
    hω.exists_forall_mul_norm_chart_sq_le hD hQ.isClosed (hJ x₀ hx₀) hJt
  set φ := extChartAt I x₀
  set T := trivializationAt E (TangentSpace I) x₀
  have hB := isCompact_closedBall (φ x₀) r
  obtain ⟨B₁, hB₁⟩ := hB.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt x₀).mono hrt)
  obtain ⟨B₂, hB₂⟩ := (hD.prod hB).exists_bound_of_continuousOn
    ((hX x₀ hx₀).mono (prod_mono subset_rfl hrt))
  refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ x₀) r, mem_nhdsWithin_of_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (closedBall_mem_nhds _ hr))),
    (B₁ * B₂) ^ 2 / c, by positivity, fun z hz x ⟨hxs, hxr⟩ hxQ v ↦ ?_⟩
  have hxT : x ∈ T.baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hxs
  set a := T.continuousLinearMapAt ℝ x v
  -- In the chart, `dK(v) = ω(X_K, v)` is the coordinate expression of `ω` on bounded vectors.
  have hv : mvfderiv I (K z) x v = RoughForm.inChartAt (ω : RoughForm I M ℝ 2) x₀ (φ x)
      ![ω.hamiltonianVectorFieldInChartAt x₀ K (z, φ x), a] := by
    rw [ω.inChartAt_apply_eq_eval₂ (φ.map_source hxs), hamiltonianVectorFieldInChartAt_apply,
      φ.left_inv hxs, Trivialization.symmL_continuousLinearMapAt _ hxT,
      Trivialization.symmL_continuousLinearMapAt _ hxT, hω.eval₂_hamiltonianVectorField]
  have hle : |mvfderiv I (K z) x v| ≤ B₁ * B₂ * ‖a‖ := by
    rw [hv, ← Real.norm_eq_abs]
    refine ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hB₁ _ hxr) (hB₂ (z, φ x) ⟨hz, hxr⟩)
        (norm_nonneg _) ((norm_nonneg _).trans (hB₁ _ hxr))) (norm_nonneg a))
    simp [Fin.prod_univ_two, mul_assoc]
  calc mvfderiv I (K z) x v ^ 2 ≤ (B₁ * B₂ * ‖a‖) ^ 2 := sq_le_sq.2 (hle.trans (le_abs_self _))
    _ = (B₁ * B₂) ^ 2 / c * (c * ‖a‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr; exact hcb z hz x ⟨hxs, hxQ⟩ hxr v

omit [I.Boundaryless] in
/-- **The energy form of a Hamiltonian vector field.** If `dK(v)² ≤ C ω(v, j v)` for every tangent
vector `v` at `x`, where `j` is an almost complex structure on the tangent space at `x`, then the
energy form `ω(X_K, j X_K)` of the Hamiltonian vector field of `K` at `x` is at most `C`. -/
theorem IsNondegenerate.symplecticFormAt_hamiltonianVectorField_le
    (hω : ω.IsNondegenerate) {x : M} {K : M → ℝ}
    {j : AlmostComplexStructure (TangentSpace I x)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : TangentSpace I x, mvfderiv I K x v ^ 2 ≤ C * hω.symplecticFormAt x v (j v)) :
    hω.symplecticFormAt x (ω.hamiltonianVectorField K x) (j (ω.hamiltonianVectorField K x)) ≤
      C := by
  set X := ω.hamiltonianVectorField K x
  set q := hω.symplecticFormAt x X (j X)
  have h1 : mvfderiv I K x (j X) = q := by
    rw [← hω.eval₂_hamiltonianVectorField, ← hω.symplecticFormAt_apply]
  have h2 : hω.symplecticFormAt x (j X) (j (j X)) = q := by
    rw [AlmostComplexStructure.apply_apply]
    exact (map_neg _ _).trans ((hω.symplecticFormAt x).neg_eq (j X) X)
  have h3 := h (j X)
  rw [h1, h2] at h3
  by_contra! hlt
  nlinarith

end TauCeti.SmoothTwoForm
