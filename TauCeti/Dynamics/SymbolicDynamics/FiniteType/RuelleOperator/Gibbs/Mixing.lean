/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.Correlation.Decay
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Exponential
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Exponential mixing of the Gibbs measure of a Ruelle operator

Let the transition matrix of `A` be primitive, let the potential `φ` on `sftOneSided A` be Lipschitz
for `d_θ`, `θ < 1`, and let `μ = h ν` be the Gibbs measure of the eigentriple `(r, h, ν)` of its
Ruelle operator `L` (`TauCeti.ruelleGibbsMeasure`). Since
`∫ (f ∘ σ^n) g dμ = ∫ f (r^(-n) L^n (g h)) dν`, the exponential convergence of `r^(-n) L^n (g h)` to
`(∫ g dμ) h` bounds the correlations of `f ∘ σ^n` and `g` by `C ρ^n ‖f‖ ‖g‖_θ`, with `ρ < 1`, for
continuous `f` and Lipschitz `g`
(`TauCeti.IsRuelleEigentriple.exists_abs_integral_comp_sftShift_iterate_mul_sub_le`).

For a metric on `sftOneSided A` in which points that agree on the first `m` coordinates are at
distance at most `K κ^m`, `κ < 1`, for example `d_κ`, the shift is therefore exponentially mixing on
Hölder observables of every positive exponent
(`TauCeti.IsRuelleEigentriple.isExponentiallyMixingMap_ruelleGibbsMeasure`). In particular it is
mixing (`TauCeti.IsRuelleEigentriple.mixingAlong_ruelleGibbsMeasure`), hence ergodic
(`TauCeti.IsRuelleEigentriple.ergodic_ruelleGibbsMeasure`).

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 2.3 (mixing) and Proposition 2.4 (exponential
  decay of correlations), for a normalized potential.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate NNReal

namespace TauCeti.IsRuelleEigentriple

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : α → α → Bool} {θ r : ℝ}

section Topology

variable [TopologicalSpace α] [DiscreteTopology α] {φ h : C(sftOneSided A, ℝ)}
  {ν : Measure (sftOneSided A)}

/-- **Exponential decay of correlations.** Let the transition matrix be primitive and the potential
Lipschitz for `d_θ`, `θ < 1`. There are `C` and `ρ < 1` such that, for every continuous `f` and
every `g` with norm and Lipschitz constant for `d_θ` at most `M`, the correlation of `f ∘ σ^n` and
`g` for the Gibbs measure is at most `C ρ^n ‖f‖ M`. No regularity of `f` beyond continuity
is needed. -/
theorem exists_abs_integral_comp_sftShift_iterate_mul_sub_le (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (f g : C(sftOneSided A, ℝ)) (M : ℝ), ‖g‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |g x - g y| ≤ M * θ ^ m) →
      ∀ n : ℕ, |∫ x, f ((sftShift A)^[n] x) * g x ∂ruelleGibbsMeasure h ν -
        (∫ x, f x ∂ruelleGibbsMeasure h ν) * ∫ x, g x ∂ruelleGibbsMeasure h ν| ≤
          C * ρ ^ n * ‖f‖ * M := by
  have := H.isProbabilityMeasure
  have := H.nonempty
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` only `g = 0` and `M = 0` are left.
    refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, fun f g M hgM hg n ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_of_abs_sub_le_mul_pow_of_neg hθ₀ hgM hg
    simp
  obtain ⟨C, ρ, hC, hρ₀, hρ₁, hconv⟩ :=
    H.exists_norm_inv_pow_smul_ruelleOperator_pow_sub_le_mul_pow hA hθ₁ hφ
  obtain ⟨B, hB⟩ := mem_sftLipschitz_iff.1 (H.eigenfunction_mem_sftLipschitz hA hθ₀ hφ)
  have hB₀ : 0 ≤ B := by
    simpa using hB 0 (Classical.arbitrary _) (Classical.arbitrary _) fun _ _ ↦ rfl
  have hh : 0 < ‖h‖ :=
    (H.eigenfunction_pos (Classical.arbitrary _)).trans_le (h.apply_le_norm _)
  refine ⟨C * (‖h‖ + B), ρ, by positivity, hρ₀, hρ₁, fun f g M hgM hg n ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg g).trans hgM
  -- The norm and the Lipschitz constant of `g h` are at most `M (‖h‖ + B)`.
  have hnorm : ‖g * h‖ ≤ M * (‖h‖ + B) :=
    (norm_mul_le g h).trans (by gcongr; exact le_add_of_nonneg_right hB₀)
  have hosc (m : ℕ) (x y : sftOneSided A) (hxy : ∀ k < m, x.val k = y.val k) :
      |(g * h) x - (g * h) y| ≤ M * (‖h‖ + B) * θ ^ m :=
    calc |(g * h) x - (g * h) y| ≤ ‖g‖ * |h x - h y| + |g x - g y| * ‖h‖ :=
          g.norm_mul_apply_sub_mul_apply_le h x y
      _ ≤ M * (B * θ ^ m) + M * θ ^ m * ‖h‖ := by
          gcongr
          exacts [hB m x y hxy, hg m x y hxy]
      _ = _ := by ring
  have hdec := (hconv (g * h) _ hnorm hosc n).1
  rw [H.integral_comp_sftShift_iterate_mul_sub_ruelleGibbsMeasure]
  set E := (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (g * h) - (∫ y, (g * h) y ∂ν) • h
  calc |∫ x, (f * E) x ∂ν| ≤ ‖f * E‖ :=
        (BoundedContinuousFunction.mkOfCompact (f * E)).norm_integral_le_norm ν
    _ ≤ ‖f‖ * (C * ρ ^ n * (M * (‖h‖ + B))) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdec (norm_nonneg f))
    _ = _ := by ring

end Topology

section Metric

variable [TopologicalSpace α] [DiscreteTopology α] {φ h : C(sftOneSided A, ℝ)}
  {ν : Measure (sftOneSided A)} {d : MetricSpace (sftOneSided A)} {K κ : ℝ}

omit [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A complex function whose norm is at most `M` and whose oscillation on the cylinders of length
`m` is at most `M τ ^ m`, `τ < 1`, is `u + i v` for continuous real `u`, `v` with the same
bounds. -/
private theorem exists_continuousMap_re_im [Finite α] {F : sftOneSided A → ℂ} {M τ : ℝ}
    (hM : 0 ≤ M) (hτ₁ : τ < 1) (hF : ∀ x, ‖F x‖ ≤ M)
    (hosc : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
      ‖F x - F y‖ ≤ M * τ ^ m) :
    ∃ u v : C(sftOneSided A, ℝ), (F = fun x ↦ u x + Complex.I * v x) ∧
      ∀ w ∈ ({u, v} : Set C(sftOneSided A, ℝ)), ‖w‖ ≤ M ∧
        ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |w x - w y| ≤ M * τ ^ m := by
  have hre (m : ℕ) (x y : sftOneSided A) (hxy : ∀ k < m, x.val k = y.val k) :
      |(F x).re - (F y).re| ≤ M * τ ^ m := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hosc m x y hxy)
  have him (m : ℕ) (x y : sftOneSided A) (hxy : ∀ k < m, x.val k = y.val k) :
      |(F x).im - (F y).im| ≤ M * τ ^ m := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hosc m x y hxy)
  have hFc : Continuous F := continuous_of_forall_dist_le_mul_pow hτ₁ fun m x y hxy ↦ by
    rw [dist_eq_norm]
    exact hosc m x y hxy
  refine ⟨⟨fun x ↦ (F x).re, Complex.continuous_re.comp hFc⟩,
    ⟨fun x ↦ (F x).im, Complex.continuous_im.comp hFc⟩,
    funext fun x ↦ by simp [mul_comm Complex.I, Complex.re_add_im], ?_⟩
  rintro w (rfl | rfl)
  · exact ⟨(ContinuousMap.norm_le _ hM).2 fun x ↦ (Complex.abs_re_le_norm _).trans (hF x), hre⟩
  · exact ⟨(ContinuousMap.norm_le _ hM).2 fun x ↦ (Complex.abs_im_le_norm _).trans (hF x), him⟩

/-- **Exponential mixing.** Let the transition matrix be primitive and the potential Lipschitz for
`d_θ`, `θ < 1`. For every metric on `sftOneSided A` in which points that agree on the first `m`
coordinates are at distance at most `K κ^m`, `κ < 1`, such as `d_κ`, the shift is exponentially
mixing for the Gibbs measure on Hölder observables of every exponent `η > 0`. -/
theorem isExponentiallyMixingMap_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    (hκ₁ : κ < 1)
    (hd : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → dist x y ≤ K * κ ^ m)
    {η : ℝ≥0} (hη : 0 < η) :
    IsExponentiallyMixingMap (ruelleGibbsMeasure h ν) (sftShift A) η := by
  have := H.isProbabilityMeasure_ruelleGibbsMeasure
  have x₀ : sftOneSided A := Classical.choice H.nonempty
  have hK : 0 ≤ K := by simpa using hd 0 x₀ x₀ fun _ _ ↦ rfl
  -- For `κ < 0` the hypothesis gives `K = 0`, and `κ` can be replaced by `0`.
  wlog hκ₀ : 0 ≤ κ generalizing κ
  · have hK₀ : K = 0 := hK.antisymm' (nonpos_of_mul_nonneg_left
      (by simpa using hd 1 x₀ x₀ fun _ _ ↦ rfl) (not_le.1 hκ₀))
    exact this one_pos (fun m x y hxy ↦ by simpa [hK₀] using hd m x y hxy) le_rfl
  -- Hölder observables are Lipschitz for `d_τ`, `τ = max θ (κ ^ η) < 1`.
  set τ := max θ (κ ^ (η : ℝ))
  have hτ₁ : τ < 1 := max_lt hθ₁ (Real.rpow_lt_one hκ₀ hκ₁ (by exact_mod_cast hη))
  obtain ⟨C, ρ, hC, hρ₀, hρ₁, hdecay⟩ := H.exists_abs_integral_comp_sftShift_iterate_mul_sub_le hA
    hτ₁ (sftLipschitz_mono (le_max_left _ _) hφ)
  set c := 1 + K ^ (η : ℝ)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Real.rpow_nonneg hK _)
  -- The real and imaginary parts of an observable.
  have hparts (F : HolderSpace η (sftOneSided A) ℂ) :=
    exists_continuousMap_re_im (F := F) (M := c * ‖F‖) (by positivity) hτ₁
      (fun x ↦ (F.norm_apply_le x).trans (le_mul_of_one_le_left (norm_nonneg F) hc))
      fun m x y hxy ↦ by
        rw [← dist_eq_norm]
        refine (F.holderWith_nnnorm.dist_le_mul_pow_of_forall_lt_apply_eq hd hxy).trans ?_
        rw [coe_nnNorm, mul_comm ‖F‖]
        gcongr
        exacts [le_add_of_nonneg_left zero_le_one, le_max_right _ _]
  refine isExponentiallyMixingMap_iff.2 ⟨4 * C * c ^ 2, -Real.log ρ,
    neg_pos.2 (Real.log_neg hρ₀ hρ₁), fun n F G ↦ ?_⟩
  obtain ⟨u, v, hF, huv⟩ := hparts F
  obtain ⟨p, q, hG, hpq⟩ := hparts G
  have hexp : Real.exp (-(-Real.log ρ * n)) = ρ ^ n := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hρ₀]
  rw [mapCorrelation_eq_observableCorrelation, hexp, hF, hG]
  have hL (w : C(sftOneSided A, ℝ)) : MemLp w 2 (ruelleGibbsMeasure h ν) :=
    w.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ((H.measurePreserving_sftShift_ruelleGibbsMeasure.iterate
    n).norm_observableCorrelation_add_I_mul_le (b := C * ρ ^ n * (c * ‖F‖) * (c * ‖G‖))
    (hL u) (hL v) (hL p) (hL q) fun f hf g hg ↦ ?_).trans_eq (by ring)
  obtain ⟨f, hfuv, rfl⟩ : ∃ f' ∈ ({u, v} : Set C(sftOneSided A, ℝ)), ⇑f' = f := by
    simpa [eq_comm] using hf
  obtain ⟨g, hgpq, rfl⟩ : ∃ g' ∈ ({p, q} : Set C(sftOneSided A, ℝ)), ⇑g' = g := by
    simpa [eq_comm] using hg
  refine (hdecay f g _ (hpq g hgpq).1 (hpq g hgpq).2 n).trans ?_
  gcongr
  exact (huv f hfuv).1

end Metric

section Mixing

variable [TopologicalSpace α] [DiscreteTopology α] {φ h : C(sftOneSided A, ℝ)}
  {ν : Measure (sftOneSided A)}

/-- **Mixing.** If the transition matrix is primitive and the potential is Lipschitz for `d_θ`,
`θ < 1`, the shift is mixing for the Gibbs measure. -/
theorem mixingAlong_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    MixingAlong (IterateMulAct (sftShift A)) (sftOneSided A) (ruelleGibbsMeasure h ν)
      (map IterateMulAct.mk atTop) := by
  have := H.isProbabilityMeasure_ruelleGibbsMeasure
  -- Use the metric `(1/2) ^ min {k | x k ≠ y k}`.
  let d₀ : MetricSpace (ℕ → α) := PiNat.metricSpace
  let d : MetricSpace (sftOneSided A) := inferInstance
  refine (H.isExponentiallyMixingMap_ruelleGibbsMeasure (d := d) (K := 1) (κ := 1 / 2) hA hθ₁ hφ
    (by norm_num) (fun m x y hxy ↦ ?_) one_pos).mixingAlong
      H.measurePreserving_sftShift_ruelleGibbsMeasure le_rfl
  rw [one_mul, Subtype.dist_eq]
  exact PiNat.mem_cylinder_iff_dist_le.1 (PiNat.mem_cylinder_iff.2 hxy)

/-- **Ergodicity.** If the transition matrix is primitive and the potential is Lipschitz for `d_θ`,
`θ < 1`, the shift is ergodic for the Gibbs measure. -/
theorem ergodic_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    Ergodic (sftShift A) (ruelleGibbsMeasure h ν) := by
  have := H.isProbabilityMeasure_ruelleGibbsMeasure
  have hσ := H.measurePreserving_sftShift_ruelleGibbsMeasure
  have := hσ.smulInvariantMeasure_iterateMulAct
  exact (ergodicSMul_iterateMulAct hσ.measurable).1
    (H.mixingAlong_ruelleGibbsMeasure hA hθ₁ hφ).ergodicSMul

end Mixing

end TauCeti.IsRuelleEigentriple
