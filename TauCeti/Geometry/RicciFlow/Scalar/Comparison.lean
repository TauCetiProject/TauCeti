/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Scalar.Evolution
public import TauCeti.Geometry.RicciFlow.Scalar.CurvatureComparison
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import Mathlib.Algebra.Order.Chebyshev

/-!
# Geometric scalar comparison for Ricci flow

The actual native Ricci-flow metric equation implies the scalar heat inequality and its
quadratic reaction bound. On a closed manifold this gives the scalar lower comparison from
initial data, including the three-dimensional bound `-6 / (1 + 4t)`.
On compact time slabs it also gives an initial-data-independent lower bound.
A positive initial lower bound on scalar curvature gives an upper bound on elapsed time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 4.1 and Claim 4.2.
* P. Topping, *Lectures on the Ricci Flow*, Chapter 3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Set TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- The scalar curvature of a Ricci flow is a supersolution of the native heat equation. -/
theorem laplaceBeltrami_le_deriv_scalarCurvature_of_mem_interior
    {s : Set ℝ} (hflow : IsRicciFlowOn r s) {t : ℝ} (ht : t ∈ interior s)
    (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    laplaceBeltrami I (r t).scalarCurvature x ≤ deriv (fun s ↦ (r s).scalarCurvature x) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  rw [(hflow.hasDerivAt_scalarCurvature_sum ht x).deriv]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

/-- On the interior of a closed time interval, scalar curvature is a heat
supersolution along a Ricci flow. -/
theorem laplaceBeltrami_le_deriv_scalarCurvature_of_mem_Ioo
    {a b t : ℝ} (hflow : IsRicciFlowOn r (Icc a b)) (ht : t ∈ Ioo a b)
    (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    laplaceBeltrami I (r t).scalarCurvature x ≤ deriv (fun s ↦ (r s).scalarCurvature x) t :=
  hflow.laplaceBeltrami_le_deriv_scalarCurvature_of_mem_interior
    (by simpa only [interior_Icc] using ht) x

/-- The native scalar-curvature equation has reaction at least `2 R² / n`, where `n` is the
dimension. The zero-dimensional case is included, with the usual convention for division by zero. -/
theorem laplaceBeltrami_add_mul_sq_le_deriv_scalarCurvature_of_mem_interior
    {s : Set ℝ} (hflow : IsRicciFlowOn r s) {t : ℝ} (ht : t ∈ interior s)
    (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    laplaceBeltrami I (r t).scalarCurvature x +
        (2 / Module.finrank ℝ E) * (r t).scalarCurvature x ^ 2 ≤
      deriv (fun s ↦ (r s).scalarCurvature x) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  by_cases hn : Module.finrank ℝ E = 0
  · simpa only [hn, Nat.cast_zero, div_zero, zero_mul, add_zero] using
      hflow.laplaceBeltrami_le_deriv_scalarCurvature_of_mem_interior ht x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let Q : ℝ := ∑ i, ∑ j, ((r t).ricciTensor x (b i) (b j)) ^ 2
  have htrace : (r t).scalarCurvature x =
      ∑ i, (r t).ricciTensor x (b i) (b i) :=
    (r t).scalarCurvature_eq_sum_ricciTensor x b
  have hdiag : (∑ i, ((r t).ricciTensor x (b i) (b i)) ^ 2) ≤ Q := by
    exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ((r t).ricciTensor x (b i) (b j)))
      (Finset.mem_univ i)
  have hsq : (r t).scalarCurvature x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * Q := by
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i ↦ (r t).ricciTensor x (b i) (b i))
    rw [← htrace] at hs
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hreaction : (2 / Module.finrank ℝ E) * (r t).scalarCurvature x ^ 2 ≤ 2 * Q := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hnpos).mpr (by nlinarith)
  rw [(hflow.hasDerivAt_scalarCurvature_sum ht x).deriv]
  dsimp only [Q, b] at hreaction
  linarith

variable [I.Boundaryless]

/-- At a spatial local minimum of scalar curvature along a Ricci flow, the time derivative
is at least the quadratic reaction `2 R² / n`. -/
theorem mul_sq_le_deriv_scalarCurvature_of_isLocalMin_of_mem_interior
    {s : Set ℝ} (hflow : IsRicciFlowOn r s) {t : ℝ} (ht : t ∈ interior s) {x : M}
    (hmin : IsLocalMin (r t).scalarCurvature x) :
    (2 / Module.finrank ℝ E) * (r t).scalarCurvature x ^ 2 ≤
      deriv (fun s ↦ (r s).scalarCurvature x) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have hΔ := laplaceBeltrami_nonneg_of_isLocalMin
    (((r t).contMDiff_scalarCurvature x).of_le (by simp))
    (BoundarylessManifold.isInteriorPoint (I := I)) hmin
  have hreaction :=
    hflow.laplaceBeltrami_add_mul_sq_le_deriv_scalarCurvature_of_mem_interior ht x
  linarith

/-- At an interior time of a Ricci flow on a closed interval, the time derivative at a
spatial local minimum of scalar curvature is bounded below by the quadratic reaction. -/
theorem mul_sq_le_deriv_scalarCurvature_of_isLocalMin_of_mem_Ioo
    {a b t : ℝ} (hflow : IsRicciFlowOn r (Icc a b)) (ht : t ∈ Ioo a b) {x : M}
    (hmin : IsLocalMin (r t).scalarCurvature x) :
    (2 / Module.finrank ℝ E) * (r t).scalarCurvature x ^ 2 ≤
      deriv (fun s ↦ (r s).scalarCurvature x) t :=
  hflow.mul_sq_le_deriv_scalarCurvature_of_isLocalMin_of_mem_interior
    (by simpa only [interior_Icc] using ht) hmin

variable [CompactSpace M]

/-- On a closed manifold, the actual native Ricci-flow equation propagates every initial
scalar lower bound by `ρ / (1 - (2/n)ρ(t-a))`, as long as the comparison denominator is positive. -/
theorem div_one_sub_mul_le_scalarCurvature
    {a b ρ : ℝ}
    (hflow : IsRicciFlowOn r (Icc a b))
    (hb : 0 < 1 - (2 / Module.finrank ℝ E) * ρ * (b - a))
    (hinit : ∀ x, ρ ≤ (r a).scalarCurvature x) :
    ∀ t ∈ Icc a b, ∀ x,
      ρ / (1 - (2 / Module.finrank ℝ E) * ρ * (t - a)) ≤ (r t).scalarCurvature x := by
  apply TauCeti.div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin hb
    (continuousOn_scalarCurvature_Icc r hflow.isSmoothMetricFamilyOn)
    (fun _ ht x ↦ (hflow.hasDerivAt_scalarCurvature_sum_of_mem_Ioo ht x).differentiableAt)
    _ hinit
  exact fun _ ht _ hmin _ ↦ hflow.mul_sq_le_deriv_scalarCurvature_of_isLocalMin_of_mem_Ioo ht hmin

/-- At positive elapsed time the scalar curvature of a compact Ricci flow is bounded below by
`-n / (2 (b - a))`, independently of the initial metric. -/
theorem neg_finrank_div_two_mul_time_le_scalarCurvature {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn r (Icc a b)) (x : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * (b - a)) ≤ (r b).scalarCurvature x := by
  by_cases hn : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    rw [(r b).scalarCurvature_eq_zero_of_subsingleton, hn]
    simp
  let n : ℝ := Module.finrank ℝ E
  have hnpos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
    (r a).continuous_scalarCurvature.continuousOn
  let ρ := min ((r a).scalarCurvature p) 0
  have hρ : ρ ≤ 0 := min_le_right _ _
  have hinit (y : M) : ρ ≤ (r a).scalarCurvature y :=
    (min_le_left _ _).trans (hp (mem_univ y))
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have hden : 0 < 1 - (2 / n) * ρ * d := by
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 / n) hρ) hd.le
    linarith
  refine le_trans ?_ (hflow.div_one_sub_mul_le_scalarCurvature hden hinit
    b (right_mem_Icc.mpr hab.le) x)
  apply (le_div_iff₀ hden).mpr
  -- Use the local names for the dimension and elapsed time in the field identity.
  change -n / (2 * d) * (1 - 2 / n * ρ * d) ≤ ρ
  have hprod : -n / (2 * d) * (1 - 2 / n * ρ * d) = ρ - n / (2 * d) := by
    field_simp [hnpos.ne', hd.ne']
    ring
  rw [hprod]
  exact sub_le_self _ (by positivity)

/-- A compact flow with a uniform positive initial scalar curvature bound cannot reach the pole
of the scalar reaction solution. -/
theorem elapsed_lt_finrank_div_two_mul_of_scalarCurvature_ge [Nonempty M]
    {a b ρ : ℝ} (hflow : IsRicciFlowOn r (Icc a b)) (hρ : 0 < ρ)
    (hinit : ∀ x, ρ ≤ (r a).scalarCurvature x) :
    b - a < Module.finrank ℝ E / (2 * ρ) := by
  let x : M := Classical.choice inferInstance
  by_cases hn : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact (hρ.not_ge ((r a).scalarCurvature_eq_zero_of_subsingleton x ▸ hinit x)).elim
  let n : ℝ := Module.finrank ℝ E
  have hnpos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let c := 2 / n * ρ
  have hc : 0 < c := by positivity
  have hrecip : 1 / c = n / (2 * ρ) := by
    dsimp only [c]
    field_simp
  let B := a + 1 / c
  have haB : a < B := lt_add_of_pos_right a (by positivity)
  by_contra! hbad
  have hBb : B ≤ b := by dsimp only [B]; rw [hrecip]; linarith
  have hzero : 1 - c * (B - a) = 0 := by
    dsimp only [B]
    rw [add_sub_cancel_left, mul_one_div_cancel hc.ne', sub_self]
  have hs : Ioo a B ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hBb)
  have htime : ContinuousOn (fun t ↦ (r t).scalarCurvature x) (Icc a b) :=
    (TauCeti.Manifold.continuousOn_scalarCurvature_Icc r
      hflow.isSmoothMetricFamilyOn).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have hpoly : Continuous (fun t : ℝ ↦ 1 - c * (t - a)) :=
    continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hfun : ContinuousWithinAt (fun t ↦ (r t).scalarCurvature x * (1 - c * (t - a)))
      (Ioo a B) B :=
    ((htime B ⟨haB.le, hBb⟩).mono hs).mul hpoly.continuousWithinAt
  have hcomparison (t : ℝ) (ht : t ∈ Ioo a B) :
      ρ ≤ (r t).scalarCurvature x * (1 - c * (t - a)) := by
    have hd : 0 < 1 - c * (t - a) := by
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 a) hc
      linarith
    have hslab := hflow.mono (Icc_subset_Icc_right (ht.2.le.trans hBb))
    exact (div_le_iff₀ hd).mp
      (hslab.div_one_sub_mul_le_scalarCurvature hd hinit t (right_mem_Icc.mpr ht.1.le) x)
  have hl := ContinuousWithinAt.closure_le
    (by rw [closure_Ioo haB.ne]; exact right_mem_Icc.mpr haB.le)
    continuousWithinAt_const hfun hcomparison
  exact hρ.not_ge (by simpa only [hzero, mul_zero] using hl)

/-- Nonnegative scalar curvature is preserved by an actual Ricci flow on a closed manifold. -/
theorem scalarCurvature_nonneg
    {a b : ℝ}
    (hflow : IsRicciFlowOn r (Icc a b))
    (hinit : ∀ x, 0 ≤ (r a).scalarCurvature x) :
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ (r t).scalarCurvature x := by
  simpa only [mul_zero, zero_mul, sub_zero, zero_div] using
    hflow.div_one_sub_mul_le_scalarCurvature (ρ := 0) (by simp) hinit

/-- The normalized three-dimensional scalar bound propagates from any nonnegative restart time,
with the same absolute time clock and both endpoints of the slab included. -/
theorem neg_six_div_one_add_four_mul_le_scalarCurvature
    (hn : Module.finrank ℝ E = 3) {a b : ℝ} (ha : 0 ≤ a)
    (hflow : IsRicciFlowOn r (Icc a b))
    (hinit : ∀ x, -6 / (1 + 4 * a) ≤ (r a).scalarCurvature x) :
    ∀ t ∈ Icc a b, ∀ x, -6 / (1 + 4 * t) ≤ (r t).scalarCurvature x := by
  apply TauCeti.neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin ha
    (continuousOn_scalarCurvature_Icc r hflow.isSmoothMetricFamilyOn)
    (fun _ ht x ↦ (hflow.hasDerivAt_scalarCurvature_sum_of_mem_Ioo ht x).differentiableAt)
    _ hinit
  intro _ ht _ hmin _
  simpa [hn] using hflow.mul_sq_le_deriv_scalarCurvature_of_isLocalMin_of_mem_Ioo ht hmin

end TauCeti.IsRicciFlowOn
