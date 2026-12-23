/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.LocalExtr.Touching
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.ParallelTrace
import TauCeti.Topology.Order.LocalExtr

/-!
# Directional upper supports for squared distance

The energy of an exponential variation of a minimizing geodesic gives an
upper support for squared distance along the varied endpoint. Its first and
second derivatives are the boundary term and index form of the variation.
The endpoint may lie in the cut locus.

For a `C²` function touching distance from below away from the pole, such a support
determines the derivative in its given direction and bounds the Hessian in that
direction. These directional inequalities are the input to distance Laplacian comparison.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold intervalIntegral

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {γ : ℝ → M} {s : Set ℝ}

variable (I) in
/-- An upper support for squared distance from `p` along the exponential curve at `x`
in direction `w`, with first and second derivatives `d` and `B` at zero. -/
structure IsSqDistUpperSupport (p x : M) (w : TangentSpace I x) (q : ℝ → ℝ)
    (d B : ℝ) : Prop where
  /-- The support touches squared distance at the starting point. -/
  eq_at_zero : q 0 = dist p x ^ 2
  /-- The support bounds squared distance above near zero. -/
  eventually_le : ∀ᶠ z in 𝓝 (0 : ℝ), dist p (riemannianExp I M x (z • w)) ^ 2 ≤ q z
  /-- The support is differentiable near zero. -/
  eventually_differentiableAt : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ q z
  /-- The first derivative at zero. -/
  hasDerivAt : HasDerivAt q d 0
  /-- The second derivative at zero. -/
  hasDerivAt_deriv : HasDerivAt (deriv q) B 0

/-- Suppose a `C²` function `f` touches distance to `p` from below at `x ≠ p`.
If a squared-distance upper support in direction `w` has first derivative
`2 * dist p x * inner ℝ w T` and second derivative `B`, then the derivative of `f`
in direction `w` is `inner ℝ w T`, and
`2 * dist p x * hessian I f x w w + 2 * inner ℝ w T ^ 2 ≤ B`. -/
theorem IsSqDistUpperSupport.mvfderiv_eq_and_hessian_le_of_touching_dist_from_below
    {p x : M} {f : M → ℝ}
    {w T : TangentSpace I x} {q : ℝ → ℝ} {B : ℝ} (hpx : p ≠ x)
    (hq : IsSqDistUpperSupport I p x w q (2 * dist p x * inner ℝ w T) B)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (heq : f x = dist p x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ dist p y) :
    mvfderiv I f x w = inner ℝ w T ∧
      2 * dist p x * hessian I f x w w + 2 * inner ℝ w T ^ 2 ≤ B := by
  let c (t : ℝ) := riemannianExp I M x (t • w)
  let u (t : ℝ) := f (c t) ^ 2
  have hc0 : c 0 = x := by simp [c]
  have hc : Tendsto c (𝓝 0) (𝓝 x) := by
    rw [← hc0]
    exact (contMDiffAt_riemannianExp_smul_zero x w).continuousAt.tendsto
  have hr : 0 < dist p x := dist_pos.mpr hpx
  have hnonneg : ∀ᶠ y in 𝓝 x, 0 ≤ f y :=
    (hf.continuousAt.eventually (lt_mem_nhds (heq.symm ▸ hr))).mono fun _ hy ↦ hy.le
  have hcontact : u ≤ᶠ[𝓝 0] q := by
    filter_upwards [hq.eventually_le, hc.eventually hle, hc.eventually hnonneg] with t ht hft hn
    exact (pow_le_pow_left₀ hn hft 2).trans ht
  have hu0 : u 0 = q 0 := by simp only [u, hc0, heq, hq.eq_at_zero]
  have hmin : IsLocalMin (q - u) 0 := isLocalMin_sub_of_eventuallyLE hu0 hcontact
  have hf₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y ^ 2) x := hf.pow 2
  have hu₁ : HasDerivAt u (2 * dist p x * mvfderiv I f x w) 0 := by
    simpa only [u, c, hc0, heq, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hasDerivAt_comp_riemannianExp_smul (hf.mdifferentiableAt two_ne_zero) w).fun_pow 2
  have hfirst := hu₁.hasFDerivAt.eq_of_eventuallyLE hq.hasDerivAt.hasFDerivAt hcontact hu0
  have heq' : mvfderiv I f x w = inner ℝ w T := by
    apply (mul_right_inj' (mul_ne_zero two_ne_zero hr.ne')).mp
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hfirst
  have hu₂ := hasDerivAt_deriv_comp_riemannianExp hf₂ w
  have hdu : deriv (q - u) =ᶠ[𝓝 0] deriv q - deriv u := by
    filter_upwards [hq.eventually_differentiableAt,
      eventually_differentiableAt_comp_riemannianExp_smul (hf₂.of_le (by norm_num)) w] with t ht hu
    exact (ht.hasDerivAt.sub hu.hasDerivAt).deriv
  have hsecond := deriv_deriv_nonneg_of_isLocalMin
    (hq.hasDerivAt.sub hu₁).continuousAt hmin
  rw [((hq.hasDerivAt_deriv.sub hu₂).congr_of_eventuallyEq hdu).deriv,
    hessian_sq hf, heq, heq'] at hsecond
  exact ⟨heq', by nlinarith only [hsecond]⟩

variable [IsRiemannianManifold I M]

private theorem eventually_sq_dist_le_energy_exponentialVariation {a b : ℝ} (hab : a < b)
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b)) :
    ∀ᶠ z in 𝓝 (0 : ℝ),
      dist (exponentialVariation I γ V z a) (exponentialVariation I γ V z b) ^ 2 ≤
        2 * (b - a) * energy I (exponentialVariation I γ V z) a b := by
  let F := exponentialVariation I γ V
  obtain ⟨γ', V', hV', _, hExp⟩ := exists_contMDiffAt_exponentialVariation_eqOn γ V hV
  let F' := exponentialVariation I γ' V'
  have hF (t : ℝ) (ht : t ∈ uIcc a b) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F' z.1 z.2) (0, t) :=
    contMDiffAt_exponentialVariation_zero γ' V' ((hV' t ht).of_le (by norm_num))
  obtain ⟨U, W, hU, _, h0, hW, hsmooth⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF
  filter_upwards [hU.mem_nhds h0] with z hz
  have hzcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F' z) W :=
    hsmooth.comp (contDiff_prodMk_right z).contMDiff.contMDiffOn fun t ht ↦ ⟨hz, ht⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have he := TauCeti.IsRiemannianManifold.dist_le_sqrt_two_mul_energy hzcurve hab.le
    (by simpa only [uIcc_of_le hab.le] using hW)
  have henergy : energy I (F z) a b = energy I (F' z) a b :=
    congrFun (energy_exponentialVariation_eq_of_eqOn hExp) z
  have hleft : F' z a = F z a := hExp z left_mem_uIcc
  have hright : F' z b = F z b := hExp z right_mem_uIcc
  rw [hleft, hright, ← henergy] at he
  have hq : 0 ≤ 2 * (b - a) * energy I (F z) a b :=
    mul_nonneg (by linarith) (energy_nonneg (I := I) (F z) hab.le)
  exact (Real.le_sqrt dist_nonneg hq).mp he

namespace IsGeodesicCurveOn

/-- Varying the terminal endpoint of a minimizing segment that is a geodesic on an open
neighborhood and has unit speed on the segment gives a directional upper support for squared
distance, with derivatives measured by the terminal velocity and the index form. -/
theorem exists_sq_dist_upper_support (hγ : IsGeodesicCurveOn I γ s) (hs : IsOpen s)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ s)
    (hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ a) (γ b) = b - a) {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b))
    (hVa : V a = 0) :
    ∃ q : ℝ → ℝ, IsSqDistUpperSupport I (γ a) (γ b) (V b) q
      (2 * (b - a) * inner ℝ (V b) (curveVelocity I γ b))
      (2 * (b - a) * indexForm I γ V V a b) := by
  let F := exponentialVariation I γ V
  let e := fun z ↦ energy I (F z) a b
  let q := fun z ↦ 2 * (b - a) * e z
  have hb := right_mem_Icc.mpr hab.le
  have hvel : curveVelocityWithin I γ (uIcc a b) b = curveVelocity I γ b := by
    have huniq := (uniqueDiffOn_Icc hab _ hb).uniqueMDiffWithinAt
    have hγb := (hγ.contMDiffOn b (hsub hb)).contMDiffAt (hs.mem_nhds (hsub hb))
    rw [curveVelocityWithin_apply, curveVelocity_apply, uIcc_of_le hab.le,
      mfderivWithin_eq_mfderiv huniq (hγb.mdifferentiableAt (by simp))]
  have hacc : (∫ t in a..b, inner ℝ (V t) (acceleration (leviCivitaConnection I M) γ t)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    simp only [((isGeodesicCurveOn_iff_of_isOpen hs).mp hγ).2 t (hsub ht), inner_zero_right]
  have hd : HasDerivAt e (inner ℝ (V b) (curveVelocity I γ b)) 0 := by
    simpa only [hvel, hVa, hacc, inner_zero_left, sub_zero] using
      hasDerivAt_energy_exponentialVariation (a := a) (b := b)
        (hV.of_le (by norm_num))
  have hd' : HasDerivAt (deriv e) (indexForm I γ V V a b) 0 :=
    hasDerivAt_deriv_energy_exponentialVariation hV
  refine ⟨q, ⟨?_, ?_, ?_, hd.const_mul _, ?_⟩⟩
  · dsimp only [q, e, F]
    rw [hdist, exponentialVariation_zero, energy_eq_of_norm_curveVelocity_eq_one hab.le hspeed]
    ring
  · simpa only [q, e, F, exponentialVariation_apply, hVa, smul_zero, riemannianExp_zero] using
      eventually_sq_dist_le_energy_exponentialVariation hab hV
  · exact (eventually_differentiableAt_energy_exponentialVariation
      (a := a) (b := b) (hV.of_le (by norm_num))).mono fun _ hz ↦ hz.const_mul _
  · have hEq : deriv q = fun z ↦ 2 * (b - a) * deriv e z :=
      deriv_const_mul_field' (2 * (b - a))
    rw [hEq]
    exact hd'.const_mul _

/-- A basis of terminal directions has squared-distance upper supports with a common velocity.
The trace of their second derivatives is `2 * (b - a)` times the integral of
`card ι * (φ′)² - φ² * Ric(γ′, γ′)`. -/
theorem exists_sq_dist_upper_support_basis {ι : Type*} [Fintype ι]
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsOpen s) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ s) (hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ a) (γ b) = b - a)
    (d : OrthonormalBasis ι ℝ (TangentSpace I (γ b))) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (uIcc a b)) (hφa : φ a = 0) (hφb : φ b = 1) :
    ∃ (q : ι → ℝ → ℝ) (A : ι → ℝ),
      (∀ i, IsSqDistUpperSupport I (γ a) (γ b) (d i) (q i)
        (2 * (b - a) * inner ℝ (d i) (curveVelocity I γ b)) (A i)) ∧
      ∑ i, A i = 2 * (b - a) * (∫ t in a..b, (Fintype.card ι : ℝ) * deriv φ t ^ 2 -
        φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
  obtain ⟨P, hPb, hP, hbasis⟩ := hγ.exists_parallel_orthonormalBasis
    (by rwa [hs.interior_eq]) (right_mem_Icc.mpr hab.le) d
  let V (i : ι) (t : ℝ) := φ t • P i t
  have hPlift (i : ι) : ContMDiffOn 𝓘(ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (P i t)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    exact ((hP i t ht).1.of_le (by simp)).contMDiffWithinAt
  have hV (i : ι) : ContMDiffOn 𝓘(ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V i t)) (uIcc a b) :=
    hφ.contMDiffOn.smul_totalSpace (hPlift i)
  have hsome (i : ι) := hγ.exists_sq_dist_upper_support hs hab hsub hspeed hdist (hV i)
    (by simp [V, hφa])
  choose q hq using hsome
  have hVb (i : ι) : V i b = d i := by simp [V, hφb, hPb]
  refine ⟨q, (fun i ↦ 2 * (b - a) * indexForm I γ (V i) (V i) a b), ?_, ?_⟩
  · intro i
    simpa only [hVb] using hq i
  · simp only [← Finset.mul_sum, V]
    have hmem {t : ℝ} (ht : t ∈ uIoo a b) : t ∈ Icc a b := by
      rw [← uIcc_of_le hab.le]
      exact uIoo_subset_uIcc_self ht
    rw [sum_indexForm_smul_parallel_eq_integral_ricci
      (fun i ↦ (hPlift i).of_le (by norm_num))
      (fun i t ht ↦ (hP i t (hmem ht)).2) (fun t ht ↦ hbasis t (hmem ht))
      (hφ.of_le (by norm_num))]

end IsGeodesicCurveOn

end TauCeti.Manifold
