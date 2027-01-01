/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.Convergence.Bilinear
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Integrating a variable bilinear form in two directional derivatives

Let `v` and `w` be compactly supported `C¹` maps on a finite-dimensional real space `E` and let `B`
be a `C¹` family of bilinear forms pairing their targets, with values in a normed space. For
constant directions `p` and `q` the antisymmetric combination `B(∂_p v, ∂_q w) - B(∂_q v, ∂_p w)` is
a divergence up to terms with only one derivative of `w`:

`∫ (B(∂_p v, ∂_q w) - B(∂_q v, ∂_p w)) = ∫ ((∂_q B)(v, ∂_p w) - (∂_p B)(v, ∂_q w))`.

For `w` of class `C²` this is the vanishing of the integrals of `∂_p (B(v, ∂_q w))` and
`∂_q (B(v, ∂_p w))`, in whose difference the second derivatives of `w` cancel. The identity has
only first derivatives of `w`, so it passes to `C¹` maps by smoothing.

If `B` is skew and `w = v`, the left side is `2 ∫ B(∂_p v, ∂_q v)`. So although the integrand is
quadratic in the derivative of `v`, its integral is bounded by `∫ ‖v‖ ‖Dv‖`, also when `p` and `q`
are `C¹` vector fields. This is how the commutator of a symmetric and a skew first-order operator is
seen to be of first order, and how the cross terms in the energy of a Dirac operator are
controlled.

## Main results

* `TauCeti.integral_bilinear_fderiv_sub_swap`: the integral identity for constant directions.
* `IsCompact.exists_norm_integral_bilinear_fderiv_le_of_skew`: for skew `B` and vector fields `p`,
  `q`, `‖∫ B(∂_p v, ∂_q v)‖ ≤ C ∫ ‖v‖ ‖Dv‖`, uniformly for `v` supported in a compact set.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §17.2 (integration by parts in Carleman estimates).
-/

public section

open MeasureTheory Filter Module Set
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

section Bilinear

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The integrands of this file: a bilinear form in a continuous map and in a directional derivative
of a compactly supported `C¹` map is integrable. -/
private theorem integrable_clm_apply_apply_fderiv_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts μ] {C : E → F →L[ℝ] G →L[ℝ] W} (hC : Continuous C) {f : E → F}
    {k : E → G} (hf : Continuous f) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (r : E) :
    Integrable (fun x ↦ C x (f x) (fderiv ℝ k x r)) μ :=
  ((hC.clm_apply hf).clm_apply ((hk.continuous_fderiv one_ne_zero).clm_apply
    continuous_const)).integrable_of_hasCompactSupport
    (.intro hkc.isCompact fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx])

/-- The identity `integral_bilinear_fderiv_sub_swap` for `w` of class `C²`. -/
private theorem integral_bilinear_fderiv_sub_swap_of_contDiff_two {B : E → F →L[ℝ] G →L[ℝ] W}
    (hB : ContDiff ℝ 1 B) {v : E → F} {w : E → G} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (p q : E) :
    ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ w x q) - B x (fderiv ℝ v x q) (fderiv ℝ w x p)) ∂μ =
      ∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ w x p) - fderiv ℝ B x p (v x) (fderiv ℝ w x q)) ∂μ := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hdw (r : E) : ContDiff ℝ 1 fun x ↦ fderiv ℝ w x r := hw.fderiv_apply_const (by norm_num) r
  have hf (r : E) : ContDiff ℝ 1 fun x ↦ B x (v x) (fderiv ℝ w x r) :=
    (hB.clm_apply hv).clm_apply (hdw r)
  have hfc (r : E) : HasCompactSupport fun x ↦ B x (v x) (fderiv ℝ w x r) :=
    hvc.mono_of_eq_zero fun x hx ↦ by simp [hx]
  have hderiv (r s x : E) : fderiv ℝ (fun x ↦ B x (v x) (fderiv ℝ w x r)) x s =
      fderiv ℝ B x s (v x) (fderiv ℝ w x r) + B x (fderiv ℝ v x s) (fderiv ℝ w x r) +
        B x (v x) (fderiv ℝ (fderiv ℝ w) x s r) := by
    have h1 := (hB.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (hv.differentiable one_ne_zero x).hasFDerivAt
    have h3 := ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    rw [((h1.clm_apply h2).clm_apply (h3.clm_apply (hasFDerivAt_const r x))).fderiv]
    simp [add_comm]
  have hint (r s : E) := (integrable_fderiv_apply_of_hasCompactSupport (μ := μ) (hf r) (hfc r) s)
  have h0 := integral_sub (hint q p) (hint p q)
  rw [integral_fderiv_apply_eq_zero_of_hasCompactSupport (hf q) (hfc q) p,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (hf p) (hfc p) q, sub_zero] at h0
  have hsymm (x : E) : fderiv ℝ (fderiv ℝ w) x p q = fderiv ℝ (fderiv ℝ w) x q p :=
    (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq p q
  have hint' {C : E → F →L[ℝ] G →L[ℝ] W} (hC : Continuous C) {f : E → F} (hf : Continuous f) :=
    integrable_clm_apply_apply_fderiv_of_hasCompactSupport (μ := μ) hC hf hw1 hwc
  rw [← sub_eq_zero, ← integral_sub, ← h0]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hderiv, hsymm x]
    abel
  · exact (hint' hB.continuous (hv.continuous_fderiv_apply_const one_ne_zero p) q).sub
      (hint' hB.continuous (hv.continuous_fderiv_apply_const one_ne_zero q) p)
  · exact (hint' (hB.continuous_fderiv_apply_const one_ne_zero q) hv.continuous p).sub
      (hint' (hB.continuous_fderiv_apply_const one_ne_zero p) hv.continuous q)

variable [CompleteSpace G]

/-- The identity `integral_bilinear_fderiv_sub_swap` for a globally `C¹` family of forms. -/
private theorem integral_bilinear_fderiv_sub_swap_of_contDiff {B : E → F →L[ℝ] G →L[ℝ] W}
    (hB : ContDiff ℝ 1 B) {v : E → F} {w : E → G} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (p q : E) :
    ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ w x q) - B x (fderiv ℝ v x q) (fderiv ℝ w x p)) ∂μ =
      ∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ w x p) - fderiv ℝ B x p (v x) (fderiv ℝ w x q)) ∂μ := by
  obtain ⟨g, K, hK, -, hg, -, hg1⟩ :=
    hw.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv hwc isOpen_univ (subset_univ _)
  have hdir (r : E) : TendstoUniformly (fun n x ↦ fderiv ℝ (g n) x r)
      (fun x ↦ fderiv ℝ w x r) atTop :=
    (ContinuousLinearMap.apply ℝ G r).uniformContinuous.comp_tendstoUniformly hg1
  have hgn (n : ℕ) : ContDiff ℝ 1 (g n) := (hg n).1.of_le (by simp)
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hg n).2
  have hB' := hB.continuous_fderiv_apply_const one_ne_zero
  have hint {k : E → G} (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
      {C : E → F →L[ℝ] G →L[ℝ] W} (hC : Continuous C) {f : E → F} (hf : Continuous f) :=
    integrable_clm_apply_apply_fderiv_of_hasCompactSupport (μ := μ) hC hf hk hkc
  -- The first argument of each integrand vanishes off the support of `v`.
  have hlim {C : E → F →L[ℝ] G →L[ℝ] W} (hC : Continuous C) {f : E → F} (hf : Continuous f)
      (hf0 : ∀ x ∉ tsupport v, f x = 0) (r : E) :
      Tendsto (fun n ↦ ∫ x, C x (f x) (fderiv ℝ (g n) x r) ∂μ) atTop
        (𝓝 (∫ x, C x (f x) (fderiv ℝ w x r) ∂μ)) :=
    hvc.isCompact.tendsto_integral_bilinear_of_tendstoUniformlyOn (f := fun _ ↦ f)
      (isClosed_tsupport v).measurableSet hC.continuousOn (.of_forall fun _ ↦ hf.continuousOn)
      (.of_forall fun n ↦ ((hgn n).continuous_fderiv_apply_const one_ne_zero r).continuousOn)
      (.of_forall fun _ ↦ hf0) hf0 (tendstoUniformlyOn_const _ _ _) (hdir r).tendstoUniformlyOn
  have hdv (r : E) := hv.continuous_fderiv_apply_const one_ne_zero r
  have hdv0 (r : E) (x) (hx : x ∉ tsupport v) : fderiv ℝ v x r = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hv0 (x) (hx : x ∉ tsupport v) : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hL := (hlim hB.continuous (hdv p) (hdv0 p) q).sub (hlim hB.continuous (hdv q) (hdv0 q) p)
  have hR := (hlim (hB' q) hv.continuous hv0 p).sub (hlim (hB' p) hv.continuous hv0 q)
  rw [integral_sub (hint hw hwc hB.continuous (hdv p) q) (hint hw hwc hB.continuous (hdv q) p),
    integral_sub (hint hw hwc (hB' q) hv.continuous p) (hint hw hwc (hB' p) hv.continuous q)]
  refine tendsto_nhds_unique hL (hR.congr fun n ↦ ?_)
  have h := integral_bilinear_fderiv_sub_swap_of_contDiff_two (μ := μ) hB hv hvc
    ((hg n).1.of_le (by norm_cast)) (hgc n) p q
  rwa [integral_sub (hint (hgn n) (hgc n) hB.continuous (hdv p) q)
      (hint (hgn n) (hgc n) hB.continuous (hdv q) p),
    integral_sub (hint (hgn n) (hgc n) (hB' q) hv.continuous p)
      (hint (hgn n) (hgc n) (hB' p) hv.continuous q), eq_comm] at h

/-- **The antisymmetric part of a variable bilinear form in two directional derivatives.** Let `v`
and `w` be compactly supported `C¹` maps and `B` a family of bilinear forms which is `C¹` at the
points of the support of `v`. For all directions `p`, `q`,

`∫ (B(∂_p v, ∂_q w) - B(∂_q v, ∂_p w)) = ∫ ((∂_q B)(v, ∂_p w) - (∂_p B)(v, ∂_q w))`. -/
theorem integral_bilinear_fderiv_sub_swap {B : E → F →L[ℝ] G →L[ℝ] W} {v : E → F} {w : E → G}
    (hB : ∀ x ∈ tsupport v, ContDiffAt ℝ 1 B x) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (p q : E) :
    ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ w x q) - B x (fderiv ℝ v x q) (fderiv ℝ w x p)) ∂μ =
      ∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ w x p) - fderiv ℝ B x p (v x) (fderiv ℝ w x q)) ∂μ := by
  obtain ⟨B', hB', -, hBB'⟩ := hvc.isCompact.exists_contDiff_eventuallyEq 1 hB
  convert integral_bilinear_fderiv_sub_swap_of_contDiff (μ := μ) hB' hv hvc hw hwc p q
    using 3 with x x
  · by_cases hx : x ∈ tsupport v
    · rw [(hBB' x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  · by_cases hx : x ∈ tsupport v
    · rw [(hBB' x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]

variable [CompleteSpace F]

/-- The skew estimate for constant directions. -/
private theorem exists_norm_integral_bilinear_fderiv_const_le {B : E → F →L[ℝ] F →L[ℝ] W}
    (hB : ContDiff ℝ 1 B) {K : Set E} (hK : IsCompact K)
    (hskew : ∀ x ∈ K, ∀ a b, B x a b = -B x b a) (p q : E) :
    ∃ C, ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ‖∫ x, B x (fderiv ℝ v x p) (fderiv ℝ v x q) ∂μ‖ ≤ C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  choose C hC using fun r : E ↦ hK.exists_bound_of_continuousOn (f := fun x ↦ fderiv ℝ B x r)
    (hB.continuous_fderiv_apply_const one_ne_zero r).continuousOn
  refine ⟨(C q * ‖p‖ + C p * ‖q‖) / 2, fun v hv hvK ↦ ?_⟩
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hz (x) (hx : x ∉ K) : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hvK h)
  have h := integral_bilinear_fderiv_sub_swap (μ := μ) (fun _ _ ↦ hB.contDiffAt) hv hvc hv hvc p q
  have h2 : ∫ x, (B x (fderiv ℝ v x p) (fderiv ℝ v x q) -
      B x (fderiv ℝ v x q) (fderiv ℝ v x p)) ∂μ =
      (2 : ℝ) • ∫ x, B x (fderiv ℝ v x p) (fderiv ℝ v x q) ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp only [hskew x hx (fderiv ℝ v x q) (fderiv ℝ v x p), sub_neg_eq_add, two_smul]
    · simp [hz x hx]
  have hbound : ‖∫ x, (fderiv ℝ B x q (v x) (fderiv ℝ v x p) -
      fderiv ℝ B x p (v x) (fderiv ℝ v x q)) ∂μ‖ ≤
      ∫ x, (C q * ‖p‖ + C p * ‖q‖) * (‖v x‖ * ‖fderiv ℝ v x‖) ∂μ := by
    have hint : Integrable (fun x ↦ ‖v x‖ * ‖fderiv ℝ v x‖) μ :=
      (hv.continuous.norm.mul
        (hv.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hz x hx])
    refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have hterm (r s : E) : ‖fderiv ℝ B x r (v x) (fderiv ℝ v x s)‖ ≤
          C r * ‖s‖ * (‖v x‖ * ‖fderiv ℝ v x‖) := by
        calc _ ≤ ‖fderiv ℝ B x r‖ * ‖v x‖ * ‖fderiv ℝ v x s‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ C r * ‖v x‖ * (‖fderiv ℝ v x‖ * ‖s‖) := by
            have := (norm_nonneg _).trans (hC r x hx)
            gcongr
            · exact hC r x hx
            · exact ContinuousLinearMap.le_opNorm _ _
          _ = _ := by ring
      refine (norm_sub_le _ _).trans ((add_le_add (hterm q p) (hterm p q)).trans_eq (by ring))
    · simp [hz x hx]
  rw [← h, h2, integral_const_mul, norm_smul, Real.norm_two] at hbound
  linarith

/-- The skew estimate for globally `C¹` forms and vector fields. -/
private theorem exists_norm_integral_bilinear_fderiv_le_of_skew_of_contDiff
    {B : E → F →L[ℝ] F →L[ℝ] W} (hB : ContDiff ℝ 1 B) {K : Set E} (hK : IsCompact K)
    (hskew : ∀ x ∈ K, ∀ a b, B x a b = -B x b a) {p q : E → E} (hp : ContDiff ℝ 1 p)
    (hq : ContDiff ℝ 1 q) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ‖∫ x, B x (fderiv ℝ v x (p x)) (fderiv ℝ v x (q x)) ∂μ‖ ≤
        C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  let b := finBasis ℝ E
  have hcoord (k : Fin (finrank ℝ E)) {r : E → E} (hr : ContDiff ℝ 1 r) :
      ContDiff ℝ 1 fun x ↦ b.coord k (r x) :=
    (LinearMap.toContinuousLinearMap (b.coord k)).contDiff.comp hr
  let Bkl (k l : Fin (finrank ℝ E)) (x : E) : F →L[ℝ] F →L[ℝ] W :=
    (b.coord k (p x) * b.coord l (q x)) • B x
  -- Instance search does not match the scalar action on iterated continuous linear maps with that
  -- of the normed space structure, so the instance `ContDiff.smul` needs is supplied by hand.
  have : IsBoundedSMul ℝ (F →L[ℝ] F →L[ℝ] W) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := F →L[ℝ] F →L[ℝ] W)
  have hBkl (k l) : ContDiff ℝ 1 (Bkl k l) := ((hcoord k hp).mul (hcoord l hq)).smul hB
  choose C hC using fun k l ↦ exists_norm_integral_bilinear_fderiv_const_le (μ := μ) (hBkl k l) hK
    (fun x hx a c ↦ by simp [Bkl, hskew x hx a c]) (b k) (b l)
  refine ⟨∑ k, ∑ l, |C k l|, by positivity, fun v hv hvK ↦ ?_⟩
  have hexp (x : E) : B x (fderiv ℝ v x (p x)) (fderiv ℝ v x (q x)) =
      ∑ k, ∑ l, Bkl k l x (fderiv ℝ v x (b k)) (fderiv ℝ v x (b l)) := by
    conv_lhs => rw [← b.sum_repr (p x), ← b.sum_repr (q x)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      Bkl, Basis.coord_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hint (k l) := integrable_clm_apply_apply_fderiv_of_hasCompactSupport (μ := μ)
    (hBkl k l).continuous (hv.continuous_fderiv_apply_const one_ne_zero (b k)) hv
    (hK.of_isClosed_subset (isClosed_tsupport v) hvK) (b l)
  have hJ : 0 ≤ ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := integral_nonneg fun x ↦ by positivity
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [integral_finsetSum _ fun l _ ↦ hint k l, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
    (hC k l v hv hvK).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hJ))

/-- **A skew form in two directional derivatives integrates to a first-order quantity.** Let `K` be
a compact subset of an open set `U`, let `B` be a `C¹` family of bilinear forms on `U` which is skew
at the points of `K`, and let `p` and `q` be `C¹` vector fields on `U`. Then there is a constant `C`
with `‖∫ B(∂_p v, ∂_q v)‖ ≤ C ∫ ‖v‖ ‖Dv‖` for every `C¹` map `v` supported in `K`. -/
theorem _root_.IsCompact.exists_norm_integral_bilinear_fderiv_le_of_skew
    {B : E → F →L[ℝ] F →L[ℝ] W} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hB : ContDiffOn ℝ 1 B U) (hskew : ∀ x ∈ K, ∀ a b, B x a b = -B x b a) {p q : E → E}
    (hp : ContDiffOn ℝ 1 p U) (hq : ContDiffOn ℝ 1 q U) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ‖∫ x, B x (fderiv ℝ v x (p x)) (fderiv ℝ v x (q x)) ∂μ‖ ≤
        C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  obtain ⟨B', hB', -, -, -, hBB'⟩ :=
    hB.exists_contDiff_eventuallyEq_on_isCompact (n := 1) hK hU hKU
  obtain ⟨p', hp', -, -, -, hpp'⟩ :=
    hp.exists_contDiff_eventuallyEq_on_isCompact (n := 1) hK hU hKU
  obtain ⟨q', hq', -, -, -, hqq'⟩ :=
    hq.exists_contDiff_eventuallyEq_on_isCompact (n := 1) hK hU hKU
  obtain ⟨C, hC, hle⟩ := exists_norm_integral_bilinear_fderiv_le_of_skew_of_contDiff (μ := μ) hB' hK
    (fun x hx a b ↦ by rw [(hBB' x hx).eq_of_nhds, hskew x hx]) hp' hq'
  refine ⟨C, hC, fun v hv hvK ↦ ?_⟩
  convert hle v hv hvK using 4 with x
  by_cases hx : x ∈ K
  · rw [(hBB' x hx).eq_of_nhds, (hpp' x hx).eq_of_nhds, (hqq' x hx).eq_of_nhds]
  · simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hvK h)]

end Bilinear

end TauCeti
