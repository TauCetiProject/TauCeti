/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Symplectic.TameMetric
import TauCeti.Topology.Compactness.Compact

/-!
# Bounds on covectors by the energy form, uniform on compact sets

Let `ω` be a nondegenerate two-form on a manifold `M` with finite-dimensional model space, and let
`J(z, x)` be almost complex structures on the tangent spaces of `M` depending on a parameter `z` in
a compact set `D`, continuous in the charts at the points of a set `Q ⊆ M` and tamed by `ω` at the
points of `Q`. This file compares the energy form `ω(v, J(z, x) v)` at points `x ∈ Q` with other
quantities attached to a tangent vector `v`.

* If `Q` is compact, it bounds the squares of covectors `β_z` which near each point `x₀` of `Q`, at
  the points of `Q`, are bounded by a multiple of the coordinate of `v` in the trivialization of the
  tangent bundle at `x₀`, uniformly in `z ∈ D`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_le_of_eventually_abs_le`). Near `x₀`
  the energy form bounds these coordinates
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_mul_norm_chart_sq_le`).
* In particular, it bounds the square `dK_z(v)²` of the differentials of Hamiltonians `K_z` whose
  Hamiltonian vector fields are continuous in the charts at the points of `Q`, uniformly in
  `z ∈ D` (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_mvfderiv_le`).
* For a single smooth almost complex structure `J₀` tamed by `ω`, it bounds the square `β(v)²` of a
  smooth one-form `β` (`TauCeti.SmoothTwoForm.Tames.exists_forall_sq_apply_le`).

These are the pointwise estimates behind energy bounds for Floer solutions with values in `Q`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.1,
  on the energy of curves for tame almost complex structures and its comparison with the norm of
  the derivative.
-/

public section

open Bundle Filter Metric Set Topology
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

/-- **The energy form bounds locally bounded covectors on a compact set.** Let `Q ⊆ M` be compact
and let the structures `J(z, x)`, for `z` in a compact set `D`, be continuous in the charts at the
points of `Q` and tamed by `ω` at the points of `Q`. Let `β z x` be functions on the tangent spaces
which at the points of `Q` near each `x₀ ∈ Q` are bounded by a multiple of the coordinate in the
trivialization of the tangent bundle at `x₀`, uniformly in `z ∈ D`. Then there is a constant `C`
with `β_z(v)² ≤ C ω(v, J(z, x) v)` for every `z ∈ D`, `x ∈ Q` and tangent vector `v` at `x`. -/
theorem IsNondegenerate.exists_forall_sq_le_of_eventually_abs_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x))
    {β : P → (x : M) → TangentSpace I x → ℝ}
    (hβ : ∀ x₀ ∈ Q, ∃ B, ∀ᶠ x in 𝓝[Q] x₀, ∀ z ∈ D, ∀ v : TangentSpace I x,
      |β z x v| ≤ B * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      β z x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) := by
  -- It suffices to find such a constant near each point of `Q`.
  suffices h : ∃ C : ℝ≥0, ∀ x ∈ Q, x ∈ Q ∧ ∀ z ∈ D, ∀ v : TangentSpace I x,
      β z x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) by
    obtain ⟨C, h⟩ := h
    exact ⟨C, C.coe_nonneg, fun z hz x hx ↦ (h x hx).2 z hz⟩
  refine hQ.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (fun C C' hCC' x ⟨hx, h⟩ ↦ ⟨hx, fun z hz v ↦ (h z hz v).trans <|
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hCC') <|
        SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz x hx) v⟩)
    fun x₀ hx₀ ↦ ?_
  -- Near `x₀` the energy form bounds the chart coordinates, which bound `β`.
  obtain ⟨c, hc, hcoer⟩ :=
    hω.exists_pos_eventually_mul_norm_chart_sq_le hD (hJ x₀ hx₀) fun z hz ↦ hJt z hz x₀ hx₀
  obtain ⟨B, hB⟩ := hβ x₀ hx₀
  have hBc : 0 ≤ B ^ 2 / c := by positivity
  refine ⟨(B ^ 2 / c).toNNReal, ?_⟩
  filter_upwards [hB, hcoer.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with x hxB hxc hxQ
  refine ⟨hxQ, fun z hz v ↦ ?_⟩
  set a := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v
  calc β z x v ^ 2 ≤ (B * ‖a‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxB z hz v) 2
    _ = B ^ 2 / c * (c * ‖a‖ ^ 2) := by field_simp
    _ ≤ _ := by rw [Real.coe_toNNReal _ hBc]; gcongr; exact hxc z hz v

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
  -- The chart coordinates of the points near `x₀` lie in a compact subset of the chart target, on
  -- which the coordinate expressions of `ω` and of `X_K` are bounded.
  have : LocallyCompactSpace HM := I.locallyCompactSpace
  obtain ⟨V, L, hV, hx₀V, hVs, hL, hLt, hVL⟩ :=
    exists_precompact_extChartAt_neighborhood (I := I) x₀
  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt x₀).mono hLt)
  obtain ⟨B₂, hB₂⟩ := (hD.prod hL).exists_bound_of_continuousOn
    ((hX x₀ hx₀).mono (prod_mono subset_rfl hLt))
  refine ⟨B₁ * B₂, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx₀V)] with x hx z hz v
  have hxs := hVs hx
  have hxL : φ x ∈ L := hVL (mem_image_of_mem φ hx)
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

/-- **A one-form is bounded by the energy form on a compact set.** Let the two-form `ω` tame the
smooth almost complex structure `J₀`, and let `β` be a smooth one-form. On a compact set `Q` there
is a constant `C` with `β(v)² ≤ C ω(v, J₀ v)` for all tangent vectors `v` at the points of `Q`. This
is the case of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_le_of_eventually_abs_le` for
a single structure and a single covector. -/
theorem Tames.exists_forall_sq_apply_le {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    (β : SmoothForm I M ℝ 1) (hQ : IsCompact Q) :
    ∃ C ≥ 0, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      (β.val x fun _ ↦ v) ^ 2 ≤ C * SmoothBundleForm.eval₂ ω x v (J₀ x v) := by
  have hω := hJ₀.isNondegenerate
  -- Near `x₀` the chart coordinates lie in a compact set, on which the chart expression of `β` is
  -- bounded.
  have hβ (x₀ : M) : ∃ B, ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x, |β.val x fun _ ↦ v| ≤
      B * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖ := by
    have : LocallyCompactSpace HM := I.locallyCompactSpace
    obtain ⟨V, L, hV, hx₀V, hVs, hL, hLt, hVL⟩ :=
      exists_precompact_extChartAt_neighborhood (I := I) x₀
    obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn
      ((β.isSmoothForm.continuousOn_inChartAt x₀).mono hLt)
    refine ⟨B, ?_⟩
    filter_upwards [hV.mem_nhds hx₀V] with x hx v
    rw [RoughForm.apply_eq_inChartAt_continuousLinearMapAt β.val (hVs hx), ← Real.norm_eq_abs]
    simpa only [Fin.prod_univ_one] using
      ContinuousAlternatingMap.le_of_opNorm_le (hB _ (hVL (mem_image_of_mem _ hx))) _
  obtain ⟨C, hC, h⟩ := hω.exists_forall_sq_le_of_eventually_abs_le (P := ℝ)
    (J := fun _ ↦ J₀.almostComplexStructureAt) (β := fun _ x v ↦ β.val x fun _ ↦ v)
    (isCompact_singleton (x := 0)) hQ
    (fun x _ ↦ (Floer.contDiffOn_almostComplexInChartAt_const (n := 0) J₀ x).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ x _ ↦ hω.tames_iff.1 hJ₀ x) fun x₀ _ ↦
      (hβ x₀).imp fun _ h ↦ (h.filter_mono nhdsWithin_le_nhds).mono fun _ hx _ _ ↦ hx
  refine ⟨C, hC, fun x hx v ↦ ?_⟩
  simpa only [hω.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using h 0 rfl x hx v

end TauCeti.SmoothTwoForm
