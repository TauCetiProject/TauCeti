/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Symplectic.TameMetric

/-!
# Uniform tameness in the charts of a manifold, and bounds on Hamiltonians

Let `ω` be a nondegenerate two-form on a manifold `M` with finite-dimensional model space, and let
`J(z, x)` be almost complex structures on the tangent spaces of `M` depending on a parameter `z` in
a compact set `D`, continuous in the charts at the points of a set `Q ⊆ M` and tamed by `ω` at the
points of `Q`. This file compares the energy form `ω(v, J(z, x) v)` at points `x ∈ Q` with other
quantities attached to a tangent vector `v`.

* If `Q` is compact, it bounds the squares of covectors `β_z` which near each point `x₀` of `Q`
  are bounded by a multiple of the coordinate of `v` in the trivialization of the tangent bundle at
  `x₀`, uniformly in `z ∈ D`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_le_of_eventually_abs_le`). Near `x₀`
  the energy form bounds these coordinates
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_mul_norm_chart_sq_le`).
* In particular, it bounds the square `dK_z(v)²` of the differentials of Hamiltonians `K_z` whose
  Hamiltonian vector fields are continuous in the charts at the points of `Q`, uniformly in
  `z ∈ D` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_mvfderiv_le`).
* At a point where `dK(v)² ≤ C ω(v, j v)` for every `v`, with `C ≥ 0`, the energy form of the
  Hamiltonian vector field `X_K` is at most `C`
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
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

/-- **The energy form bounds locally bounded covectors on a compact set.** Let `Q ⊆ M` be compact
and let the structures `J(z, x)`, for `z` in a compact set `D`, be continuous in the charts at the
points of `Q` and tamed by `ω` at the points of `Q`. Let `β z x` be functions on the tangent spaces
which near each point `x₀` of `Q` are bounded by a multiple of the coordinate in the trivialization
of the tangent bundle at `x₀`, uniformly in `z ∈ D`. Then there is a constant `C` with
`β_z(v)² ≤ C ω(v, J(z, x) v)` for every `z ∈ D`, `x ∈ Q` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_forall_sq_le_of_eventually_abs_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x))
    {β : P → (x : M) → TangentSpace I x → ℝ}
    (hβ : ∀ x₀ ∈ Q, ∃ B, ∀ᶠ x in 𝓝 x₀, ∀ z ∈ D, ∀ v : TangentSpace I x,
      |β z x v| ≤ B * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      β z x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) := by
  have h0 {z : P} (hz : z ∈ D) {x : M} (hx : x ∈ Q) (v : TangentSpace I x) :
      0 ≤ hω.symplecticFormAt x v (J z x v) :=
    SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz x hx) v
  suffices h : ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, x ∈ Q → ∀ v : TangentSpace I x,
      β z x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) by
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, fun z hz x hx ↦ h z hz x hx hx⟩
  -- The local constants near the points of `Q` combine, through finitely many of them, into one.
  refine hQ.induction_on (p := fun S ↦ ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ S, x ∈ Q →
      ∀ v : TangentSpace I x, β z x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v))
    ⟨0, le_rfl, fun _ _ _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun z hz x hx ↦ h z hz x (hst hx)⟩)
    (fun _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, _, h₂⟩ ↦ ⟨max C₁ C₂, le_max_of_le_left hC₁, fun z hz x hx hxQ v ↦
      hx.elim (fun hx ↦ (h₁ z hz x hx hxQ v).trans <|
          mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 hz hxQ v))
        fun hx ↦ (h₂ z hz x hx hxQ v).trans <|
          mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 hz hxQ v)⟩) fun x₀ hx₀ ↦ ?_
  -- Near `x₀` the energy form bounds the chart coordinates, which bound `β`.
  obtain ⟨c, hc, hcoer⟩ :=
    hω.exists_pos_eventually_mul_norm_chart_sq_le hD (hJ x₀ hx₀) fun z hz ↦ hJt z hz x₀ hx₀
  obtain ⟨B, hB⟩ := hβ x₀ hx₀
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hB.and hcoer), B ^ 2 / c, by positivity,
    fun z hz x hx _ v ↦ ?_⟩
  set a := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v
  calc β z x v ^ 2 ≤ (B * ‖a‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx.1 z hz v) 2
    _ = B ^ 2 / c * (c * ‖a‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr; exact hx.2 z hz v

/-- **The energy form bounds the differentials of Hamiltonians on a compact set.** Let `Q ⊆ M` be
compact and let the structures `J(z, x)`, for `z` in a compact set `D`, be continuous in the charts
at the points of `Q` and tamed by `ω` at the points of `Q`. If the Hamiltonian vector fields of the
Hamiltonians `K z` are continuous in the charts at the points of `Q`, there is a constant `C` with
`dK_z(v)² ≤ C ω(v, J(z, x) v)` for every `z ∈ D`, `x ∈ Q` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_forall_sq_mvfderiv_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) {K : P → M → ℝ}
    (hX : ∀ x ∈ Q, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x K)
      (D ×ˢ (extChartAt I x).target)) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) := by
  refine hω.exists_forall_sq_le_of_eventually_abs_le hD hQ hJ hJt fun x₀ hx₀ ↦ ?_
  set φ := extChartAt I x₀
  set T := trivializationAt E (TangentSpace I) x₀
  -- The chart coordinates near `φ x₀` in the model range form a compact subset of the chart
  -- target, on which the coordinate expressions of `ω` and of `X_K` are bounded.
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x₀)
  set L := closedBall (φ x₀) (ε / 2) ∩ range I
  have hLt : L ⊆ φ.target := fun y hy ↦
    hεt ⟨closedBall_subset_ball (half_lt_self hε) hy.1, hy.2⟩
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right I.isClosed_range
  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt x₀).mono hLt)
  obtain ⟨B₂, hB₂⟩ := (hD.prod hL).exists_bound_of_continuousOn
    ((hX x₀ hx₀).mono (prod_mono subset_rfl hLt))
  refine ⟨B₁ * B₂, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀,
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hε))]
    with x hxs hxr z hz v
  have hxL : φ x ∈ L := ⟨hxr, extChartAt_target_subset_range x₀ (φ.map_source hxs)⟩
  have hxT : x ∈ T.baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hxs
  set a := T.continuousLinearMapAt ℝ x v
  -- In the chart, `dK(v) = ω(X_K, v)` is the coordinate expression of `ω` on bounded vectors.
  have hv : mvfderiv I (K z) x v = RoughForm.inChartAt (ω : RoughForm I M ℝ 2) x₀ (φ x)
      ![ω.hamiltonianVectorFieldInChartAt x₀ K (z, φ x), a] := by
    rw [ω.inChartAt_apply_eq_eval₂ (φ.map_source hxs), hamiltonianVectorFieldInChartAt_apply,
      φ.left_inv hxs, Trivialization.symmL_continuousLinearMapAt _ hxT,
      Trivialization.symmL_continuousLinearMapAt _ hxT, hω.eval₂_hamiltonianVectorField]
  rw [hv, ← Real.norm_eq_abs]
  refine ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (hB₁ _ hxL) (hB₂ (z, φ x) ⟨hz, hxL⟩)
      (norm_nonneg _) ((norm_nonneg _).trans (hB₁ _ hxL))) (norm_nonneg a))
  simp [Fin.prod_univ_two, mul_assoc]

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
