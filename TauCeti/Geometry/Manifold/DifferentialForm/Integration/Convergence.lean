/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Convergence of integrals of top forms

On a compact manifold, convergence of integrable top forms uniformly on compact coordinate sets
implies convergence of their oriented integrals.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompactSpace M] {k : ℕ} {ι : Type*} {p : Filter ι}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M] in
/-- Uniform convergence of coordinate forms implies uniform convergence of their signed
coefficients, which are extended by zero outside the chart target. -/
theorem tendstoUniformlyOn_signedInChartAt (b : Module.Basis (Fin k) ℝ E) (x : M)
    (σ : (extChartAt I x).source → ℤˣ) {K : Set E}
    {φs : ι → RoughForm I M ℝ k} {φ : RoughForm I M ℝ k}
    (h : TendstoUniformlyOn (fun i ↦ (φs i).inChartAt x) (φ.inChartAt x) p K) :
    TendstoUniformlyOn (fun i ↦ (φs i).signedInChartAt b x σ)
      (φ.signedInChartAt b x σ) p K := by
  let B : ℝ := ∏ t, ‖b t‖
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / (B + 1)) (by positivity)]
    with i hi y hy
  by_cases hyt : y ∈ (extChartAt I x).target
  · simp only [RoughForm.signedInChartAt_apply, dite_eq_left hyt,
      dist_eq_norm, ← mul_sub, norm_mul]
    have sign_norm (w : ℤˣ) : ‖(w : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or w with rfl | rfl <;> simp
    rw [sign_norm, one_mul, ← _root_.sub_apply]
    refine ((φ.inChartAt x y - (φs i).inChartAt x y).le_opNorm b).trans_lt ?_
    simp only [dist_eq_norm] at hi
    calc
      _ ≤ (ε / (B + 1)) * B := mul_le_mul_of_nonneg_right (hi y hy).le hB
      _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · simpa only [RoughForm.signedInChartAt_apply, dite_eq_right hyt, dist_self] using hε

/-- The oriented integral of integrable top forms on a compact manifold respects convergence
that is uniform on compact subsets of every coordinate chart. -/
theorem tendsto_integralTopForm_of_tendstoUniformlyOn
    (o : Manifold.Orientation I M (Fin k)) {φs : ι → RoughForm I M ℝ k}
    {φ : RoughForm I M ℝ k} (hφs : ∀ i, IntegrableTopForm (φs i)) (hφ : IntegrableTopForm φ)
    (h : ∀ (x : M) {K : Set E}, IsCompact K → K ⊆ (extChartAt I x).target →
      TendstoUniformlyOn (fun i ↦ (φs i).inChartAt x) (φ.inChartAt x) p K) :
    Tendsto (fun i ↦ integralTopForm o (φs i)) p (𝓝 (integralTopForm o φ)) := by
  classical
  obtain ⟨b⟩ := hφ.nonempty_basis
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨lift, rfl⟩ := o.exists_lift
  obtain ⟨m, center, U, K, hU, hcover⟩ :=
    exists_finite_precompact_chart_cover (I := I) (M := M) isCompact_univ
  have hc (ψ : RoughForm I M ℝ k) (hψ : IntegrableTopForm ψ) :
      integralTopForm (Manifold.Orientation.mk lift) ψ =
        (Orientation.signBasis lift.modelOrientation b : ℝ) * ∑ j,
          ∫ y in (extChartAt I (center j)) '' disjointed U j,
            ψ.signedInChartAt b (center j) (fun x ↦ lift.signAt (center j) x) y ∂b.addHaar :=
    integralTopForm_eq_sum_disjointed_chart_integrals lift ψ hψ b center U
      (fun j ↦ (hU j).1) (fun j ↦ (hU j).2.1)
      ((subset_univ _).trans hcover)
  simp only [hc _ (hφs _), hc _ hφ]
  apply Tendsto.const_mul
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  let s := (extChartAt I (center j)) '' disjointed U j
  have hs : s ⊆ K j := (image_mono (disjointed_subset U j)).trans (hU j).2.2.2.2
  have hfinite : b.addHaar s < ⊤ := lt_of_le_of_lt (measure_mono hs) (hU j).2.2.1.measure_lt_top
  let : IsFiniteMeasure (b.addHaar.restrict s) := ⟨by simpa using hfinite⟩
  let coef := fun ψ : RoughForm I M ℝ k ↦
    ψ.signedInChartAt b (center j) (fun x ↦ lift.signAt (center j) x)
  have hi (ψ : RoughForm I M ℝ k) (hψ : IntegrableTopForm ψ) : Integrable (coef ψ) b.addHaar :=
    signed_coefficient_integrable lift hψ b (center j)
  have hlim := tendstoUniformlyOn_signedInChartAt b (center j)
    (fun x ↦ lift.signAt (center j) x)
    (h (center j) (hU j).2.2.1 (hU j).2.2.2.1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let vol := (b.addHaar.restrict s).real univ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε / (vol + 1)) (by positivity)]
    with i hi'
  rw [dist_eq_norm, ← integral_sub (hi _ (hφs i)).integrableOn (hi _ hφ).integrableOn]
  have hbnd : ∀ᵐ y ∂b.addHaar.restrict s,
      ‖coef (φs i) y - coef φ y‖ ≤ ε / (vol + 1) := by
    apply ae_restrict_of_ae_restrict_of_subset hs
    exact (ae_restrict_mem (hU j).2.2.1.measurableSet).mono fun y hy ↦ by
      simpa only [dist_eq_norm, norm_sub_rev] using (hi' y hy).le
  refine (norm_integral_le_of_norm_le_const hbnd).trans_lt ?_
  have hv : 0 ≤ vol := ENNReal.toReal_nonneg
  have hvol : 0 < vol + 1 := by linarith only [hv]
  calc
    ε / (vol + 1) * vol < ε / (vol + 1) * (vol + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ _ (ne_of_gt hvol)

end TauCeti
