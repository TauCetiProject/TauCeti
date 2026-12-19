/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.VectorLp
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pi

/-!
# Fourier approximation with zero coordinate mean

On a finite product of circles, the kernel of conditional expectation given all but one
coordinate is the closure of the Fourier polynomials with nonzero frequency in that
coordinate. In particular, an adapted mean-zero increment on the first `j+1` circles can
be approximated by polynomials whose last frequency is nonzero. This preserves the
cancellation needed when transferring signed coordinate Hilbert-transform inequalities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4 (adapted trigonometric polynomial tests).
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Topology TauCeti.UnitAddTorus.Haar

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d E : Type*} [Fintype d]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Integrating one coordinate of a Fourier mode deletes precisely the modes with nonzero
frequency in that coordinate. -/
theorem integral_update_mFourier_smul [DecidableEq d] (i : d) (n : d → ℤ)
    (x : UnitAddTorus d) (v : E) :
    (∫ y : UnitAddCircle, mFourier n (update x i y) • v) =
      if n i = 0 then mFourier n x • v else 0 := by
  have hprod (y : UnitAddCircle) : mFourier n (update x i y) =
      (∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j)) *
        AddCircle.fourier (n i) y := by
    rw [mFourier, ContinuousMap.coe_mk, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    · rw [update_self]
  simp_rw [hprod, mul_smul]
  rw [integral_smul, integral_smul_const]
  have hint : (∫ y : UnitAddCircle, AddCircle.fourier (n i) y) =
      if n i = 0 then 1 else 0 := by
    -- The Fourier coefficient uses the complex-induced real scalar structure; congruence
    -- identifies its integral with the standard scalar integral here.
    convert congrFun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) (n i)) 0 using 1 <;>
      simp [AddCircle.fourierCoeff, Pi.single_apply, eq_comm]
    congr 1
  rw [hint]
  by_cases hn : n i = 0
  · simp only [hn, ite_true, one_smul]
    congr 1
    rw [mFourier, ContinuousMap.coe_mk, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp [hn]
  · simp [hn]

/-- Conditional expectation given the other coordinates retains exactly the Fourier modes
whose frequency in the omitted coordinate is zero. -/
@[simp]
theorem condExpLpCLM_mFourierModeLp (i : d) (n : d → ℤ) (v : E) :
    condExpLpCLM ℂ p
      (MeasurableSpace.comap (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j)
        inferInstance) volume (mFourierModeLp p n v) =
      if n i = 0 then mFourierModeLp p n v else 0 := by
  classical
  have hf : Integrable (fun x : UnitAddTorus d ↦ mFourier n x • v) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hce := TauCeti.condExp_comap_restrict_ae_eq
    (fun _ : d ↦ (volume : Measure UnitAddCircle)) i hf
  rw [← volume_pi] at hce
  have hm := coeFn_mFourierModeLp (p := p) n v
  have hc := (coeFn_condExpLpCLM (𝕜 := ℂ) (p := p)
    (m := MeasurableSpace.comap
      (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j) inferInstance)
    (μ := volume) (mFourierModeLp p n v)).trans (condExp_congr_ae hm)
  refine Lp.ext ?_
  by_cases hn : n i = 0
  · rw [ite_eq_left hn]
    filter_upwards [hc, hce, hm] with x hx hcx hmx
    rw [hx, hcx, integral_update_mFourier_smul, ite_eq_left hn, hmx]
  · rw [ite_eq_right hn]
    filter_upwards [hc, hce, Lp.coeFn_zero E p (volume : Measure (UnitAddTorus d))]
      with x hx hcx hz
    simpa only [Pi.zero_apply] using
      hx.trans (hcx.trans (by simp [integral_update_mFourier_smul, hn])) |>.trans hz.symm

/-- A function with zero conditional mean in coordinate `i` admits arbitrarily close finite
Fourier approximations using only frequencies nonzero in that coordinate. -/
theorem exists_sum_mFourierModeLp_sub_lt_of_condExp_eq_zero (hp : p ≠ ∞) (i : d)
    (f : Lp E p (volume : Measure (UnitAddTorus d)))
    (hf : condExpLpCLM ℂ p
      (MeasurableSpace.comap (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j)
        inferInstance) volume f = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (d → ℤ)) (c : (d → ℤ) → E),
      (∀ n ∈ s, n i ≠ 0) ∧ ‖f - ∑ n ∈ s, mFourierModeLp p n (c n)‖ < ε := by
  classical
  let P := condExpLpCLM ℂ p
    (MeasurableSpace.comap (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j)
      inferInstance) (volume : Measure (UnitAddTorus d)) (F := E)
  let A := ContinuousLinearMap.id ℂ (Lp E p (volume : Measure (UnitAddTorus d))) - P
  let S := Submodule.span ℂ {g : Lp E p (volume : Measure (UnitAddTorus d)) |
    ∃ (n : d → ℤ) (v : E), mFourierModeLp p n v = g}
  have hAf : A f = f := by simp [A, P, hf]
  have hclosure : f ∈ closure (A '' (S : Set _)) := by
    rw [← hAf]
    exact image_closure_subset_closure_image A.continuous
      ⟨f, dense_span_mFourierModeLp hp f, rfl⟩
  obtain ⟨g, ⟨q, hq, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hclosure ε hε
  obtain ⟨s, c, rfl⟩ := (Lp.mem_span_mFourierModeLp_iff q).1 hq
  refine ⟨s.filter (fun n ↦ n i ≠ 0), c, by simp, ?_⟩
  have heq : A (∑ n ∈ s, mFourierModeLp p n (c n)) =
      ∑ n ∈ s.filter (fun n ↦ n i ≠ 0), mFourierModeLp p n (c n) := by
    simp only [map_sum]
    simp [A, P, condExpLpCLM_mFourierModeLp, Finset.sum_filter, sub_ite]
  simpa only [heq, dist_eq_norm, norm_sub_rev] using hg

/-- The nonzero-coordinate Fourier modes span densely exactly the kernel of conditional
expectation given the other coordinates. On the first `j+1` circles, choosing the last
coordinate characterizes the polynomial tests for adapted mean-zero increments. -/
theorem mem_closure_span_mFourierModeLp_iff_condExp_eq_zero (hp : p ≠ ∞) (i : d)
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    f ∈ (Submodule.span ℂ {g : Lp E p (volume : Measure (UnitAddTorus d)) |
      ∃ (n : d → ℤ) (v : E), n i ≠ 0 ∧ mFourierModeLp p n v = g}).topologicalClosure ↔
    condExpLpCLM ℂ p
      (MeasurableSpace.comap (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j)
        inferInstance) volume f = 0 := by
  classical
  let P := condExpLpCLM ℂ p
    (MeasurableSpace.comap (fun x : UnitAddTorus d ↦ fun j : {j // j ≠ i} ↦ x j)
      inferInstance) (volume : Measure (UnitAddTorus d)) (F := E)
  constructor
  · intro hf
    have hle : (Submodule.span ℂ {g : Lp E p (volume : Measure (UnitAddTorus d)) |
        ∃ (n : d → ℤ) (v : E), n i ≠ 0 ∧ mFourierModeLp p n v = g}).topologicalClosure ≤
        LinearMap.ker P.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · refine Submodule.span_le.mpr ?_
        rintro g ⟨n, v, hn, rfl⟩
        simp [P, condExpLpCLM_mFourierModeLp, hn]
      · exact P.isClosed_ker
    exact hle hf
  · intro hf
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨s, c, hs, hc⟩ :=
      exists_sum_mFourierModeLp_sub_lt_of_condExp_eq_zero hp i f hf hε
    refine ⟨∑ n ∈ s, mFourierModeLp p n (c n), ?_, ?_⟩
    · exact Submodule.sum_mem _ fun n hn ↦ Submodule.subset_span ⟨n, c n, hs n hn, rfl⟩
    · simpa only [dist_eq_norm, norm_sub_rev] using hc

end TauCeti.UnitAddTorus
