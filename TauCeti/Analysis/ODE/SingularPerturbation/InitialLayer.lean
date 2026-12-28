/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SingularPerturbation.InvariantGraph
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.ODE.ContinuousDependence
import TauCeti.Analysis.ODE.ExistUnique

/-!
# The initial layer in a slow–fast system

On a fixed interval of fast time, the solution of `x' = f`, `ε y' = g` from `(ξ, Y 0)`
follows the layer solution `Y' = g (ξ, Y, 0)` with an error of order `ε` in both components
(`LocallyLipschitz.exists_isIntegralCurveOn_slowFastField_and_dist_le`).
If the layer orbit converges to the critical graph, the full
solution enters any prescribed neighbourhood of the graph in time of order `ε`
(`LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_dist_lt_of_tendsto`).
This is the initial interval in the proof of Tikhonov's theorem.

In fast time, adjoining `ε' = 0` makes the perturbation a change of initial value.
At `ε = 0` the augmented equation then has the reference orbit `(0, ξ, Y)`.

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Springer, 2005,
  §8.2, Theorem 8.1.
* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*,
  Springer, 1991, §2D, pp. 46–55.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E × F × ℝ → E} {g : E × F × ℝ → F} {ξ : E} {Y : ℝ → F} {S : ℝ}

/-- For nonzero `ε`, a curve in fast time solves `dx/dτ = ε f`, `dy/dτ = g` on `s`
precisely when its rescaling by `τ = t / ε` solves the slow–fast system on `ε • s`. -/
theorem isIntegralCurveOn_slowFastField_comp_div_iff {ε : ℝ} (hε : ε ≠ 0)
    {s : Set ℝ} {z : ℝ → E × F} :
    IsIntegralCurveOn (fun t ↦ z (t / ε)) (fun _ ↦ slowFastField f g ε) (ε • s) ↔
    IsIntegralCurveOn z (fun _ p ↦ (ε • f (p.1, p.2, ε), g (p.1, p.2, ε))) s := by
  rw [funext (slowFastField_def f g ε)]
  simpa only [Function.comp_def, inv_inv, Pi.smul_def, Prod.smul_mk, inv_smul_smul₀ hε,
    div_eq_mul_inv] using
    (isIntegralCurveOn_comp_mul_ne_zero (γ := z) (s := s)
      (v := fun _ p ↦ (ε • f (p.1, p.2, ε), g (p.1, p.2, ε))) (inv_ne_zero hε))

variable [CompleteSpace E] [CompleteSpace F]

/-- Compare with the layer orbit before returning to the original time variable. -/
private theorem exists_isIntegralCurveOn_fastTime_dist_le (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hS : 0 ≤ S)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (ξ, y, 0)) (Icc 0 S)) :
    ∃ K > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z : ℝ → E × F, z 0 = (ξ, Y 0) ∧
      IsIntegralCurveOn z (fun _ p ↦ (ε • f (p.1, p.2, ε), g (p.1, p.2, ε))) (Icc 0 S) ∧
      ∀ τ ∈ Icc 0 S, dist (z τ) (ξ, Y τ) ≤ K * ε := by
  let v (p : ℝ × E × F) :=
    ((0 : ℝ), p.1 • f (p.2.1, p.2.2, p.1), g (p.2.1, p.2.2, p.1))
  have hv : LocallyLipschitz v := by
    have hi : LocallyLipschitz (fun p : ℝ × E × F ↦ (p.2.1, p.2.2, p.1)) :=
      (show ContDiff ℝ 1 _ by fun_prop).locallyLipschitz
    have hm : LocallyLipschitz (fun p : ℝ × E ↦ p.1 • p.2) :=
      (contDiff_fst.smul contDiff_snd : ContDiff ℝ 1 _).locallyLipschitz
    exact (LocallyLipschitz.const _).prodMk
      ((hm.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk (hf.comp hi))).prodMk (hg.comp hi))
  have hγ : IsIntegralCurveOn (fun τ ↦ ((0 : ℝ), ξ, Y τ)) (fun _ ↦ v) (Icc 0 S) := by
    intro τ hτ
    simpa only [v, zero_smul] using (hasDerivWithinAt_const τ (Icc 0 S) (0 : ℝ)).prodMk
      ((hasDerivWithinAt_const τ (Icc 0 S) ξ).prodMk (hY τ hτ))
  obtain ⟨K, hK, δ, hδ, hsol⟩ :=
    hγ.exists_isIntegralCurveOn_dist_le_mul (fun _ _ ↦ hv _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩
  have hd : dist (ε, ξ, Y 0) ((0 : ℝ), ξ, Y 0) = ε := by
    simp [Prod.dist_eq, abs_of_pos hε, hε.le]
  obtain ⟨u, hu0, hu, hdist⟩ := hsol 0 (left_mem_Icc.mpr hS) (ε, ξ, Y 0)
    (mem_closedBall.mpr (hd.trans_le hεδ.le))
  have hp (τ : ℝ) (hτ : τ ∈ Icc 0 S) : (u τ).1 = ε := by
    have hconst := constant_of_has_deriv_right_zero hu.continuousOn.fst
      (fun t ht ↦ (hasFDerivAt_fst (𝕜 := ℝ) (p := u t)).comp_hasDerivWithinAt t
        ((hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)))
    simpa only [hu0] using hconst τ hτ
  refine ⟨fun τ ↦ (u τ).2, congrArg Prod.snd hu0, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := u τ)).comp_hasDerivWithinAt τ (hu τ hτ)
    simpa only [v, ContinuousLinearMap.coe_snd', hp τ hτ, Function.comp_def] using h
  · have h := hdist τ hτ
    rw [hd, Prod.dist_eq] at h
    exact (max_le_iff.mp h).2

/-- **Finite fast-time approximation.** Suppose the frozen layer problem has a solution
`Y` up to fast time `S`. For all sufficiently small positive `ε` the slow–fast system has a
solution from `(ξ, Y 0)` up to time `ε S`. Every such solution stays within `K ε` of
`(ξ, Y (t / ε))` in the product distance. The constant may depend on `S`. -/
theorem _root_.LocallyLipschitz.exists_isIntegralCurveOn_slowFastField_and_dist_le
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hS : 0 ≤ S)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (ξ, y, 0)) (Icc 0 S)) :
    ∃ K > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ γ : ℝ → E × F, γ 0 = (ξ, Y 0) ∧
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 (ε * S))) ∧
      ∀ γ : ℝ → E × F, γ 0 = (ξ, Y 0) →
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 (ε * S)) →
        ∀ t ∈ Icc 0 (ε * S), dist (γ t) (ξ, Y (t / ε)) ≤ K * ε := by
  obtain ⟨K, hK, hsol⟩ := exists_isIntegralCurveOn_fastTime_dist_le hf hg hS hY
  refine ⟨K, hK, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsol] with ε hε ⟨z, hz0, hz, hd⟩
  have hpos : 0 < ε := hε
  have hz' := (isIntegralCurveOn_slowFastField_comp_div_iff hpos.ne').mpr hz
  rw [LinearOrderedField.smul_Icc hpos, mul_zero] at hz'
  have hz0' : z (0 / ε) = (ξ, Y 0) := by rwa [zero_div]
  refine ⟨⟨_, hz0', hz'⟩, fun γ hγ0 hγ t ht ↦ ?_⟩
  have heq := (hf.slowFastField hg ε).eqOn_Icc_of_hasDerivWithinAt hγ.continuousOn
    (fun u hu ↦ (hγ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    hz'.continuousOn (fun u hu ↦ (hz' u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) (hγ0.trans hz0'.symm)
  rw [heq ht]
  exact hd _ ⟨div_nonneg ht.1 hpos.le, (div_le_iff₀ hpos).mpr (ht.2.trans_eq (mul_comm ε S))⟩

/-- **Entry into a tube around the critical graph.** If the layer orbit tends to `h ξ`,
then for any neighbourhood `U` of `ξ` and radius `r > 0`, one can fix a sufficiently large
fast time `S` and then take `ε > 0` sufficiently small. The slow coordinate remains in `U`
through time `ε S`, when the fast coordinate is within `r` of the graph over the actual
slow coordinate. Only continuity of the graph at `ξ` is required. -/
theorem
    _root_.LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_dist_lt_of_tendsto
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (ξ, y, 0)) (Ici 0))
    {h : E → F} (hh : ContinuousAt h ξ) (hlim : Tendsto Y atTop (𝓝 (h ξ)))
    {U : Set E} (hU : U ∈ 𝓝 ξ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ S in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ γ : ℝ → E × F, γ 0 = (ξ, Y 0) ∧
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 (ε * S))) ∧
      ∀ γ : ℝ → E × F, γ 0 = (ξ, Y 0) →
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 (ε * S)) →
        (∀ t ∈ Icc 0 (ε * S), (γ t).1 ∈ U) ∧
          dist (γ (ε * S)).2 (h (γ (ε * S)).1) < r := by
  have hr3 : 0 < r / 3 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (hh.preimage_mem_nhds (ball_mem_nhds _ hr3)))
  filter_upwards [eventually_ge_atTop 0, hlim.eventually (ball_mem_nhds _ hr3)] with S hS hYS
  obtain ⟨K, hK, hsol⟩ :=
    hf.exists_isIntegralCurveOn_slowFastField_and_dist_le hg hS (hY.mono Icc_subset_Ici_self)
  filter_upwards [hsol, Ioo_mem_nhdsGT (div_pos (lt_min hδ hr3) hK)] with ε hε ⟨hpos, hsmall⟩
  refine ⟨hε.1, fun γ hγ0 hγ ↦ ?_⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 (ε * S)) :=
    (hε.2 γ hγ0 hγ t ht).trans_lt ((lt_div_iff₀' hK).mp hsmall)
  have hx (t : ℝ) (ht : t ∈ Icc 0 (ε * S)) : (γ t).1 ∈ U ∩ h ⁻¹' ball (h ξ) (r / 3) := by
    have hdt := hd t ht
    rw [Prod.dist_eq] at hdt
    exact hnear ((max_lt_iff.mp hdt).1.trans_le (min_le_left _ _))
  have hend : ε * S ∈ Icc 0 (ε * S) := right_mem_Icc.mpr (mul_nonneg hpos.le hS)
  refine ⟨fun t ht ↦ (hx t ht).1, ?_⟩
  have hy := hd _ hend
  rw [mul_div_cancel_left₀ _ hpos.ne', Prod.dist_eq] at hy
  have hy' := (max_lt_iff.mp hy).2.trans_le (min_le_right _ _)
  have hh' : dist (h (γ (ε * S)).1) (h ξ) < r / 3 := (hx _ hend).2
  refine (dist_triangle4_right _ _ (Y S) (h ξ)).trans_lt ?_
  linarith only [hy', hh', mem_ball.mp hYS]

end TauCeti
