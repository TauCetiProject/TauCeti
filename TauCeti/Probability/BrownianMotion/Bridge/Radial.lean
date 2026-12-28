/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.Kernel.Bessel
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.BrownianMotion.Bridge.Markov
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The Bessel bridge: the distance of a Brownian bridge to the origin

Let `b i` be independent Brownian bridges on `[0, 1]`, for `i` in a finite type `ι` with `d`
elements. The vector `(b i)ᵢ` is the `d`-dimensional Brownian bridge from `0` to `0`, and its
Euclidean norm is the Bessel bridge of dimension `d`. This file shows that the norm is a Markov
process and identifies its transition kernels: for `s ≤ u`, given the norms up to time `s` the norm
at time `u` has the law `TauCeti.Probability.besselBridgeKernel d s u` started at the norm at time
`s`.

The kernel is a Bessel kernel after a linear rescaling. Given the past, the bridge at time `u` is
Gaussian with mean `(1 - u) / (1 - s) • b s` and variance `(u - s) (1 - u) / (1 - s)` in every
direction, and the law of the norm of such a vector depends on the mean only through its norm.

## Main definitions

* `TauCeti.Probability.besselBridgeKernel k s u`: the transition kernel, from time `s` to time `u`,
  of the Bessel bridge of dimension `k` from `0` to `0` on `[0, 1]`.

## Main results

* `TauCeti.Probability.besselBridgeKernel_comp`: the Chapman–Kolmogorov identity.
* `ProbabilityTheory.iIndepFun.map_prodMk_nnNorm_brownianBridge`: the Markov property of the norm
  of a vector of independent Brownian bridges.
* `ProbabilityTheory.iIndepFun.indepFun_toLp_brownianBridge_sub_past`,
  `ProbabilityTheory.iIndepFun.hasLaw_toLp_brownianBridge_sub`: the Markov property of the vector.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XI, §3.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti

namespace Probability

/-- **The transition kernel of the Bessel bridge** of dimension `k` from `0` to `0` on `[0, 1]`,
from time `s` to time `u`. Started at `r`, it is the law at time `(u - s) (1 - u) / (1 - s)` of the
Bessel process of dimension `k` started at `(1 - u) / (1 - s) * r`. It is used for `s ≤ u`. For
`s = 1` the quotients are zero, and the kernel is the point mass at `0`. For `u < s` the truncated
time difference is zero, and the kernel is the point mass at `(1 - u) / (1 - s) * r`. -/
noncomputable def besselBridgeKernel (k : ℝ≥0) (s u : I) : Kernel ℝ≥0 ℝ≥0 :=
  (besselTransitionKernel k ((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s))).comap
    (fun r ↦ toNNReal (σ u) / toNNReal (σ s) * r) (by fun_prop)

/-- The law `besselBridgeKernel k s u r` is a law of the Bessel transition kernels. -/
theorem besselBridgeKernel_apply (k : ℝ≥0) (s u : I) (r : ℝ≥0) :
    besselBridgeKernel k s u r =
      besselTransitionKernel k ((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s))
        (toNNReal (σ u) / toNNReal (σ s) * r) := by
  rw [besselBridgeKernel, Kernel.comap_apply]

instance (k : ℝ≥0) (s u : I) : IsMarkovKernel (besselBridgeKernel k s u) := by
  unfold besselBridgeKernel
  infer_instance

/-- Over no time the Bessel bridge does not move, if this time is less than `1`. -/
theorem besselBridgeKernel_self (k : ℝ≥0) {s : I} (hs : s < 1) :
    besselBridgeKernel k s s = Kernel.id := by
  have h : toNNReal (σ s) ≠ 0 := by
    simpa [← NNReal.coe_ne_zero, sub_eq_zero] using (coe_lt_one.2 hs).ne'
  ext r : 1
  simp [besselBridgeKernel_apply, h]

/-- Started at time `1`, the kernel is the point mass at the origin, whatever the starting point. -/
@[simp]
theorem besselBridgeKernel_one_left (k : ℝ≥0) (u : I) (r : ℝ≥0) :
    besselBridgeKernel k 1 u r = Measure.dirac 0 := by
  simp [besselBridgeKernel_apply, Kernel.id_apply]

/-- The Bessel bridge is at the origin at time `1`. -/
@[simp]
theorem besselBridgeKernel_one_right (k : ℝ≥0) (s : I) (r : ℝ≥0) :
    besselBridgeKernel k s 1 r = Measure.dirac 0 := by
  simp [besselBridgeKernel_apply, Kernel.id_apply]

/-- **The Chapman–Kolmogorov identity** for the Bessel bridge: for `s ≤ t ≤ u`, moving from time `s`
to time `t` and then from time `t` to time `u` is the same as moving from time `s` to time `u`. -/
theorem besselBridgeKernel_comp (k : ℝ≥0) {s t u : I} (hst : s ≤ t) (htu : t ≤ u) :
    besselBridgeKernel k t u ∘ₖ besselBridgeKernel k s t = besselBridgeKernel k s u := by
  rcases eq_or_ne t 1 with rfl | ht
  · obtain rfl : u = 1 := top_unique htu
    ext r : 1
    rw [Kernel.comp_apply, besselBridgeKernel_one_right, Measure.dirac_bind (Kernel.measurable _),
      besselBridgeKernel_one_left]
  have ht' : (t : ℝ) < 1 := coe_lt_one.2 (lt_of_le_of_ne le_one' ht)
  have hs0 : 1 - (s : ℝ) ≠ 0 := (sub_pos.2 (lt_of_le_of_lt (Subtype.coe_le_coe.2 hst) ht')).ne'
  have ht0 : 1 - (t : ℝ) ≠ 0 := (sub_pos.2 ht').ne'
  -- The two linear rescalings compose, and the variances add after the second rescaling.
  have hc (r : ℝ≥0) : toNNReal (σ u) / toNNReal (σ t) * (toNNReal (σ t) / toNNReal (σ s) * r) =
      toNNReal (σ u) / toNNReal (σ s) * r := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_div, coe_toNNReal, coe_symm_eq]
    field_simp
  have hv : (toNNReal (σ u) / toNNReal (σ t)) ^ 2 *
        ((toNNReal t - toNNReal s) * toNNReal (σ t) / toNNReal (σ s)) +
      (toNNReal u - toNNReal t) * toNNReal (σ u) / toNNReal (σ t) =
        (toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_sub (toNNReal_le_toNNReal.2 hst), NNReal.coe_sub (toNNReal_le_toNNReal.2 htu),
      NNReal.coe_sub (toNNReal_le_toNNReal.2 (hst.trans htu)), coe_toNNReal, coe_symm_eq]
    field_simp
    ring
  ext r : 1
  rw [besselBridgeKernel_apply, besselBridgeKernel, ← Kernel.comp_map _ _ (by fun_prop),
    Kernel.comp_apply, Kernel.map_apply _ (by fun_prop), besselBridgeKernel_apply,
    map_mul_besselTransitionKernel, ← Kernel.comp_apply, besselTransitionKernel_comp, hc, hv]

end Probability

open Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {b : ι → Ω → C(I, ℝ)} {P : Measure Ω} {s u : I}

/-- **The Markov property of a vector of independent Brownian bridges**: for `s ≤ u`, the residual
`b u - (1 - u) / (1 - s) • b s` is independent of the path up to time `s`. -/
theorem _root_.ProbabilityTheory.iIndepFun.indepFun_toLp_brownianBridge_sub_past
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) (hsu : s ≤ u) :
    IndepFun (fun ω ↦ (WithLp.toLp 2 fun i ↦ b i ω u - (1 - u) / (1 - s) * b i ω s :
        EuclideanSpace ℝ ι))
      (fun ω (r : Iic s) ↦ (WithLp.toLp 2 fun i ↦ b i ω r : EuclideanSpace ℝ ι)) P := by
  have hpath (t : I) : Measurable fun x : C(I, ℝ) ↦ x t := ContinuousMap.measurable_eval t
  have h := iIndepFun.indepFun_pi_of_indepFun
    (X := fun i ω ↦ b i ω u - (1 - u) / (1 - s) * b i ω s) (Y := fun i ω (r : Iic s) ↦ b i ω r)
    (fun i ↦ ((hb i).hasLaw_sub_mul hsu).aemeasurable)
    (fun i ↦ (Measurable.of_eval fun r : Iic s ↦ hpath r).comp_aemeasurable (hb i).aemeasurable)
    (hindep.comp (fun _ x ↦ (x u - (1 - u) / (1 - s) * x s, fun r : Iic s ↦ x r)) fun _ ↦
      ((hpath u).sub ((hpath s).const_mul _)).prodMk (.of_eval fun r ↦ hpath r))
    fun i ↦ (hb i).indepFun_sub_mul_past hsu
  exact h.comp (φ := WithLp.toLp 2) (ψ := fun (y : ι → Iic s → ℝ) r ↦
    (WithLp.toLp 2 fun i ↦ y i r : EuclideanSpace ℝ ι)) (by fun_prop) (by fun_prop)

/-- For independent Brownian bridges and `s ≤ u`, the vector `b u - (1 - u) / (1 - s) • b s`
has the law of `√v` times a standard Gaussian vector, where `v = (u - s) (1 - u) / (1 - s)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_toLp_brownianBridge_sub [Fintype ι]
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) (hsu : s ≤ u) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ b i ω u - (1 - u) / (1 - s) * b i ω s :
        EuclideanSpace ℝ ι))
      ((stdGaussian (EuclideanSpace ℝ ι)).map fun z ↦
        √(((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) : ℝ≥0) : ℝ) • z) P := by
  have hpath (t : I) : Measurable fun x : C(I, ℝ) ↦ x t := ContinuousMap.measurable_eval t
  have h := (hindep.comp (fun _ x ↦ x u - (1 - u) / (1 - s) * x s) fun _ ↦
    (hpath u).sub ((hpath s).const_mul _)).hasLaw_pi fun i ↦ (hb i).hasLaw_sub_mul hsu
  rw [← EuclideanSpace.map_toLp_pi_gaussianReal_zero]
  exact (hasLaw_map (by fun_prop)).fun_comp h

/-- **The Markov property of the Bessel bridge.** Let `b i`, for `i` in a finite type with `d`
elements, be independent Brownian bridges, and let `s ≤ u`. Given the Euclidean norms of
`(b i r)ᵢ` at the times `r ≤ s`, the norm at time `u` has the law `besselBridgeKernel d s u`
started at the norm at time `s`. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_prodMk_nnNorm_brownianBridge [Fintype ι]
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) (hsu : s ≤ u) :
    P.map (fun ω ↦ (fun r : Iic s ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω r : EuclideanSpace ℝ ι)‖₊,
        ‖(WithLp.toLp 2 fun i ↦ b i ω u : EuclideanSpace ℝ ι)‖₊)) =
      P.map (fun ω (r : Iic s) ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω r : EuclideanSpace ℝ ι)‖₊) ⊗ₘ
        (besselBridgeKernel (Fintype.card ι) s u).comap (fun x ↦ x ⟨s, le_rfl⟩)
          (measurable_pi_apply _) := by
  have := hindep.isProbabilityMeasure
  let c : ℝ := (1 - u) / (1 - s)
  let W : Ω → Iic s → EuclideanSpace ℝ ι := fun ω r ↦ WithLp.toLp 2 fun i ↦ b i ω r
  let Z : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ b i ω u - c * b i ω s
  let κ : Kernel (Iic s → ℝ≥0) ℝ≥0 :=
    (besselBridgeKernel (Fintype.card ι) s u).comap (fun x ↦ x ⟨s, le_rfl⟩) (measurable_pi_apply _)
  have hW : AEMeasurable W P :=
    (by fun_prop : Measurable fun (x : ι → I → ℝ) (r : Iic s) ↦
      (WithLp.toLp 2 fun i ↦ x i r : EuclideanSpace ℝ ι)).comp_aemeasurable <|
        .of_eval fun i ↦ ContinuousMap.measurable_coeFun.comp_aemeasurable (hb i).aemeasurable
  have hZ := hindep.hasLaw_toLp_brownianBridge_sub hb hsu
  have hnorm : Measurable fun (w : Iic s → EuclideanSpace ℝ ι) r ↦ ‖w r‖₊ := by fun_prop
  -- The value at time `u` is the sum of `c • b s` and the residual.
  have hu (ω : Ω) : c • W ω ⟨s, le_rfl⟩ + Z ω = WithLp.toLp 2 fun i ↦ b i ω u := by
    ext i
    simp [W, Z]
  have hstep : P.map (fun ω ↦ (W ω, ‖c • W ω ⟨s, le_rfl⟩ + Z ω‖₊)) =
      P.map W ⊗ₘ κ.comap (fun w r ↦ ‖w r‖₊) hnorm :=
    (hindep.indepFun_toLp_brownianBridge_sub_past hb hsu).symm.map_prodMk_eq_compProd_of_map hW hZ _
      (fun w z ↦ ‖c • w ⟨s, le_rfl⟩ + z‖₊) (by fun_prop) fun w ↦ by
        have hc : ‖c‖₊ = toNNReal (σ u) / toNNReal (σ s) := by
          ext
          rw [coe_nnNorm, Real.norm_of_nonneg (div_nonneg (one_sub_nonneg u) (one_sub_nonneg s))]
          simp
        rw [map_nnNorm_add_map_sqrt_smul_stdGaussian, finrank_euclideanSpace, nnNorm_smul, hc,
          Kernel.comap_apply, Kernel.comap_apply, besselBridgeKernel_apply]
  simp only [hu] at hstep
  have h := Measure.map_prodMap_compProd_comap (P.map W) κ hnorm
  rw [← hstep, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hW.prodMk ?_),
    AEMeasurable.map_map_of_aemeasurable hnorm.aemeasurable hW] at h
  · exact h
  · simp only [← hu]
    have := hZ.aemeasurable
    fun_prop

end TauCeti
