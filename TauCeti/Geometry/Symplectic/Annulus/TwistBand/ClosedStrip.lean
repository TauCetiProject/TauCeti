/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.TwistBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Band generating functions of twist maps preserving area on the closed strip

Let `F = (X, Y)` be a twist map of a strip `ℝ × J` over an open interval `J ⊇ [0, 1]`, `C³` there
and mapping the line `y = 0` into itself, which preserves the area form `dx ∧ dy` only on the
closed strip `ℝ × [0, 1]`. Such maps arise as lifts of area-preserving diffeomorphisms of the
closed annulus `(ℝ / ℤ) × [0, 1]`, extended across the two boundary circles to an open collar by
a smooth extension which need not preserve area outside the closed strip; for instance the twist
factors of an area-preserving isotopy of the closed annulus
(`TauCeti.det_fderiv_stripTwistChain`). Write `G(x, y) = (x, X(x, y))` for the twist coordinates,
`W = G(ℝ × [0, 1])` for the closed band and `S'` for the band generating function of `F` over
`J` (`TauCeti.stripBandGeneratingFunction`). It generates `F` on the closed strip
(`TauCeti.isStripGenerating_stripBandGeneratingFunction` with `I = [0, 1]`), and this file adds
the second-order information needed to treat the closed band as an isolating block.

* **The Hessian on the closed band.** At every point `G(x, y)` with `y ∈ [0, 1]`, including the
  boundary graphs `y = 0` and `y = 1`, the second derivative of `S'` is
  `d²S'(v, w) = (X_x v₁ w₁ - v₁ w₂ - v₂ w₁ + Y_y v₂ w₂) / X_y`
  (`TauCeti.fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure`). On the open strip
  this is `TauCeti.fderiv_fderiv_stripBandGeneratingFunction_apply`; it extends to the boundary
  because `S'` is `C²` on the open band over `J` and both sides are continuous. The general
  statement holds over the closure of the interior of any interval `I ∋ 0` on which `F`
  preserves area. In particular the mixed derivative on the closed band is
  `∂₁ ∂₂ S' = -1 / X_y`
  (`TauCeti.fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero_of_mem_Icc`).
* **An isolating neighbourhood of the closed band.** The source momentum
  `y(z) = -∂₁ S'(z)` (`TauCeti.stripGeneratingSource`) is `y` at the point `G(x, y)` of `W`, and
  by the Hessian formula it increases at unit rate in `y` across both boundary graphs. So there is
  an open neighbourhood `U` of `W` inside the open band on which the source momentum lies in
  `[0, 1]` only over `W` itself
  (`TauCeti.exists_isOpen_superset_mem_of_stripGeneratingSource_snd_mem_Icc`). This is the
  neighbourhood on which the generating function of a twist factor is `C²` in the isolating-block
  hypotheses of the cyclic action, as in
  `TauCeti.exists_periodic_prodMap_coe_ne_of_stripClosingDefect`.
* **The faces of the closed band.** Over the closed strip the source momentum at `G(x, y)` is `y`
  (`TauCeti.stripGeneratingSource_snd_stripTwistCoord_of_mem_Icc`). On a boundary graph
  `X = X(x, c)` of a line `y = c`, `c ∈ [0, 1]`, which `F` maps into itself, the second derivatives
  satisfy `B'(x) d²S'(v, (0, 1)) = -d²S'(v, (1, 0))` with `B(x) = X(x, c)`
  (`TauCeti.deriv_mul_fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_of_mem_Icc`), the
  face identity of the exit-time theorem `TauCeti.exitTime_globalFlow_coe_eq_zero_iff`. As for
  the other statements of this file, `F` only needs to preserve area on the closed strip.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Filter Function Set Metric
open scoped Topology

namespace TauCeti

variable {F : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ}

/-! ### The Hessian on the closure -/

/-- Where `F` is `C³` on the strip `ℝ × J` over an open interval `J ∋ 0` and twists there, the
second derivative of the band generating function over `J`, read at the twist coordinates, is
continuous at every point of the strip. -/
private theorem continuousAt_fderiv_fderiv_stripBandGeneratingFunction_stripTwistCoord
    (hJ : IsOpen J) (hJc : J.OrdConnected) (h0 : 0 ∈ J)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 F q)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' J) :
    ContinuousAt (fun r ↦ fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J
      (stripGeneratingFunction F))) (stripTwistCoord F r)) q := by
  have hS := contDiffAt_stripBandGeneratingFunction (n := 2) hJ hJc h0
    (fun r hr ↦ (hF r hr).of_le (by norm_num)) htwist hq
  exact ((hS.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    |>.comp (contDiffAt_stripTwistCoord (hF q hq)).continuousAt

/-- **The Hessian of the band generating function on the closure.** On a strip `ℝ × J` over an
open interval `J`, let `F = (X, Y)` be `C³` and twist, and let `I ⊆ J` be an interval containing
`0` on which `F` preserves area, with `F` mapping the line `y = 0` into itself. Then at every point
`(x, X(x, y))` of the band with `y` in the closure of the interior of `I`, such as both boundary
lines `y = 0` and `y = 1` of `I = [0, 1]`, the second derivative of the band generating function
`S'` over `J` is

`d²S'(v, w) = (X_x v₁ w₁ - v₁ w₂ - v₂ w₁ + Y_y v₂ w₂) / X_y`,

the derivatives of `F` being taken at `(x, y)`. In particular the mixed derivative
`∂₁ ∂₂ S' = -1 / X_y` has the sign opposite to the twist there. -/
theorem fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure (hJ : IsOpen J)
    (hJc : J.OrdConnected) {I : Set ℝ} (hIJ : I ⊆ J) (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
    (hdet : ∀ q ∈ Prod.snd ⁻¹' I, (fderiv ℝ F q).det = 1)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hqJ : q ∈ Prod.snd ⁻¹' J) (hq : q.2 ∈ closure (interior I)) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
        (stripTwistCoord F q) v w =
      ((fderiv ℝ F q (1, 0)).1 * v.1 * w.1 - v.1 * w.2 - v.2 * w.1 +
        (fderiv ℝ F q (0, 1)).2 * v.2 * w.2) / (fderiv ℝ F q (0, 1)).1 := by
  -- Both sides are continuous on the strip over `J`, and they agree over the interior of `I`.
  have hl : ContinuousOn (fun r ↦ fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J
      (stripGeneratingFunction F))) (stripTwistCoord F r) v w) (Prod.snd ⁻¹' J) := fun r hr ↦
    ((continuousAt_fderiv_fderiv_stripBandGeneratingFunction_stripTwistCoord hJ hJc (hIJ h0) hF
      htwist hr).clm_apply continuousAt_const).clm_apply continuousAt_const |>.continuousWithinAt
  have hr : ContinuousOn (fun r ↦ ((fderiv ℝ F r (1, 0)).1 * v.1 * w.1 - v.1 * w.2 -
      v.2 * w.1 + (fderiv ℝ F r (0, 1)).2 * v.2 * w.2) / (fderiv ℝ F r (0, 1)).1)
      (Prod.snd ⁻¹' J) := fun r hr ↦ by
    have hD : ContinuousAt (fderiv ℝ F) r :=
      ((hF r hr).fderiv_right (m := 0) (by norm_num)).continuousAt
    have h10 := hD.clm_apply (continuousAt_const (y := ((1, 0) : ℝ × ℝ)))
    have h01 := hD.clm_apply (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))
    exact ((((h10.fst.mul_const _).mul_const _).sub continuousAt_const).sub continuousAt_const
      |>.add ((h01.snd.mul_const _).mul_const _)).div h01.fst (htwist r hr) |>.continuousWithinAt
  have hcl : closure (Prod.snd ⁻¹' interior I : Set (ℝ × ℝ)) =
      Prod.snd ⁻¹' closure (interior I) :=
    (isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd _).symm
  refine EqOn.of_subset_closure (s := Prod.snd ⁻¹' interior I)
    (fun r hr ↦ fderiv_fderiv_stripBandGeneratingFunction_apply hJ hJc hIJ hIc h0
      (fun r hr ↦ (hF r hr).of_le (by norm_num)) hY hdet htwist hr v w)
    (hl.mono inter_subset_left) (hr.mono inter_subset_left)
    (fun r hr ↦ ⟨hIJ (interior_subset (s := I) hr), subset_closure (s := interior I) hr⟩)
    (by rw [hcl]; exact inter_subset_right) ⟨hqJ, hq⟩

/-! ### An isolating neighbourhood of the closed band -/

section ClosedStrip

variable (hJ : IsOpen J) (hJc : J.OrdConnected) (h01 : Icc (0 : ℝ) 1 ⊆ J)
  (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
  (hdet : ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, (fderiv ℝ F q).det = 1)
  (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0)

include hJ hJc h01 hF hY hdet htwist

omit hF in
/-- Over the closed strip the source momentum of the band generating function is the height:
`y(G(x, y)) = y` for `y ∈ [0, 1]`. Here `F` need only be `C²` on the closed strip. -/
theorem stripGeneratingSource_snd_stripTwistCoord_of_mem_Icc
    (hF₂ : ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F q) {p : ℝ × ℝ}
    (hp : p ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1) :
    (stripGeneratingSource (stripBandGeneratingFunction F J (stripGeneratingFunction F))
      (stripTwistCoord F p)).2 = p.2 := by
  have hgen := isStripGenerating_stripBandGeneratingFunction hJ hJc h01 ordConnected_Icc
    (left_mem_Icc.2 zero_le_one) hF₂ hY hdet htwist
  rw [stripTwistCoord_apply, stripGeneratingSource_eq_of_hasFDerivAt (hgen.hasFDerivAt p hp)]

omit h01 hY hdet in
/-- Along each vertical line in the strip over `J`, the source momentum `y(G(x, t))` has
derivative `-d²S'(G(x, t))((0, X_y), (1, 0))` in `t`. -/
private theorem hasDerivAt_stripGeneratingSource_snd_stripTwistCoord {x t : ℝ} (ht : t ∈ J)
    (h0 : 0 ∈ J) :
    HasDerivAt (fun s ↦ (stripGeneratingSource (stripBandGeneratingFunction F J
        (stripGeneratingFunction F)) (stripTwistCoord F (x, s))).2)
      (-fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
        (stripTwistCoord F (x, t)) (0, (fderiv ℝ F (x, t) (0, 1)).1) (1, 0)) t := by
  have hq : (x, t) ∈ Prod.snd ⁻¹' J := ht
  have hS := contDiffAt_stripBandGeneratingFunction (n := 2) hJ hJc h0
    (fun r hr ↦ (hF r hr).of_le (by norm_num)) htwist hq
  have hDS : DifferentiableAt ℝ
      (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
      (stripTwistCoord F (x, t)) :=
    (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- the vertical line through `(x, t)` in twist coordinates is `s ↦ (x, X(x, s))`
  have hX : HasDerivAt (fun s ↦ (F (x, s)).1) (fderiv ℝ F (x, t) (0, 1)).1 t :=
    hasDerivAt_fst_slice_right ((hF _ hq).differentiableAt three_ne_zero)
  have hG : HasDerivAt (fun s ↦ stripTwistCoord F (x, s)) (0, (fderiv ℝ F (x, t) (0, 1)).1) t := by
    simp only [stripTwistCoord_apply]
    exact HasDerivAt.prodMk (hasDerivAt_const t x) hX
  have h := ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hDS.hasFDerivAt.comp_hasDerivAt t hG)).neg
  simp only [stripGeneratingSource_snd]
  exact h

omit h01 hY hdet in
/-- The rate `-d²S'(G q)((0, X_y), (1, 0))` of the source momentum along vertical lines is
continuous on the strip over `J`. -/
private theorem continuousAt_neg_fderiv_fderiv_stripBandGeneratingFunction_apply {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' J) (h0 : 0 ∈ J) :
    ContinuousAt (fun r ↦ -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J
        (stripGeneratingFunction F))) (stripTwistCoord F r) (0, (fderiv ℝ F r (0, 1)).1) (1, 0))
      q := by
  have hD : ContinuousAt (fderiv ℝ F) q :=
    ((hF q hq).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hv : ContinuousAt (fun r ↦ ((0 : ℝ), (fderiv ℝ F r (0, 1)).1)) q :=
    continuousAt_const.prodMk (hD.clm_apply continuousAt_const).fst
  exact (((continuousAt_fderiv_fderiv_stripBandGeneratingFunction_stripTwistCoord hJ hJc h0 hF
    htwist hq).clm_apply hv).clm_apply continuousAt_const).neg

/-- On the closed strip the mixed second derivative of the band generating function is
`∂₁ ∂₂ S' = -1 / X_y`, by the Hessian formula on the closed band. -/
theorem fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero_of_mem_Icc
    {q : ℝ × ℝ} (hq : q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1) :
    fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
      (stripTwistCoord F q) (0, 1) (1, 0) = -(fderiv ℝ F q (0, 1)).1⁻¹ := by
  have hcl : q.2 ∈ closure (interior (Icc (0 : ℝ) 1)) := by
    rwa [closure_interior_Icc zero_ne_one]
  rw [fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure hJ hJc h01 ordConnected_Icc
    (left_mem_Icc.2 zero_le_one) hF hY hdet htwist (h01 hq) hcl]
  simp [neg_div]

/-- On the closed strip the source momentum increases at unit rate along vertical lines:
`-d²S'(G q)((0, X_y), (1, 0)) = 1`, by the Hessian formula on the closed band. -/
private theorem neg_fderiv_fderiv_stripBandGeneratingFunction_apply_eq_one {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1) :
    -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
      (stripTwistCoord F q) (0, (fderiv ℝ F q (0, 1)).1) (1, 0) = 1 := by
  have hv : ((0 : ℝ), (fderiv ℝ F q (0, 1)).1) = (fderiv ℝ F q (0, 1)).1 • ((0 : ℝ), (1 : ℝ)) := by
    simp
  rw [hv, map_smul, smul_apply, smul_eq_mul,
    fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_one_zero_of_mem_Icc hJ hJc h01 hF hY
      hdet htwist hq]
  field_simp [htwist q (h01 hq)]

omit h01 hY hdet in
/-- Where the rate of the source momentum is positive along a vertical segment in the strip over
`J`, the source momentum is strictly increasing along it. -/
private theorem strictMonoOn_stripGeneratingSource_snd_stripTwistCoord (h0 : 0 ∈ J) {x a b : ℝ}
    (hab : ∀ t ∈ Icc a b, t ∈ J ∧ 0 < -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J
        (stripGeneratingFunction F))) (stripTwistCoord F (x, t))
          (0, (fderiv ℝ F (x, t) (0, 1)).1) (1, 0)) :
    StrictMonoOn (fun s ↦ (stripGeneratingSource (stripBandGeneratingFunction F J
        (stripGeneratingFunction F)) (stripTwistCoord F (x, s))).2) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivAt_stripGeneratingSource_snd_stripTwistCoord hJ hJc hF htwist (x := x) (hab t ht).1 h0
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  exact (hab t (interior_subset ht)).2

/-- Near every point of the closed strip, a point of the strip over `J` whose source momentum lies
in `[0, 1]` lies in the closed strip. Below the closed strip the source momentum is negative, above
it it exceeds `1`, because it increases strictly along short vertical segments. -/
private theorem setOf_mem_imp_mem_Icc_mem_nhds {p : ℝ × ℝ}
    (hp : p ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1) :
    {q : ℝ × ℝ | q.2 ∈ J ∧ ((stripGeneratingSource (stripBandGeneratingFunction F J
      (stripGeneratingFunction F)) (stripTwistCoord F q)).2 ∈ Icc (0 : ℝ) 1 →
        q.2 ∈ Icc (0 : ℝ) 1)} ∈ 𝓝 p := by
  have h0 : (0 : ℝ) ∈ J := h01 (left_mem_Icc.2 zero_le_one)
  have hpJ : p ∈ Prod.snd ⁻¹' J := h01 hp
  -- a ball around `p` in the strip over `J` on which the rate is positive
  have hpos := (continuousAt_neg_fderiv_fderiv_stripBandGeneratingFunction_apply hJ hJc hF htwist
    hpJ h0).eventually (lt_mem_nhds (zero_lt_one.trans_eq
      (neg_fderiv_fderiv_stripBandGeneratingFunction_apply_eq_one hJ hJc h01 hF hY hdet htwist
        hp).symm))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hpos.and ((hJ.preimage continuous_snd).mem_nhds hpJ))
  refine Metric.mem_nhds_iff.2 ⟨r, hr, fun q hq ↦ ⟨(hball hq).2, fun hσ ↦ ?_⟩⟩
  rw [← ball_prod_same, mem_prod, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hq
  -- the vertical segment from `q` to a height `c` between `q.2` and `p.2` stays in the ball
  have hseg {a b : ℝ} (ha : p.2 - r < a) (hb : b < p.2 + r) :
      ∀ t ∈ Icc a b, t ∈ J ∧ 0 < -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J
        (stripGeneratingFunction F))) (stripTwistCoord F (q.1, t))
          (0, (fderiv ℝ F (q.1, t) (0, 1)).1) (1, 0) := fun t ht ↦
    have h := hball (show (q.1, t) ∈ ball p r by
      rw [← ball_prod_same, mem_prod, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
      exact ⟨hq.1, by linarith [ht.1], by linarith [ht.2]⟩)
    ⟨h.2, h.1⟩
  have hc (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
      (stripGeneratingSource (stripBandGeneratingFunction F J (stripGeneratingFunction F))
        (stripTwistCoord F (q.1, c))).2 = c :=
    stripGeneratingSource_snd_stripTwistCoord_of_mem_Icc hJ hJc h01 hY hdet htwist
      (fun r hr ↦ (hF r (h01 hr)).of_le (by norm_num)) hc
  by_contra hq2
  rcases not_and_or.1 hq2 with hq2 | hq2 <;> rw [not_le] at hq2
  · -- below the strip: the source momentum at `q` is below its value `0` at `(q.1, 0)`
    have hlt := strictMonoOn_stripGeneratingSource_snd_stripTwistCoord hJ hJc hF htwist h0
      (hseg (a := q.2) (b := 0) hq.2.1 (by linarith [hp.1, hq.2.2])) (left_mem_Icc.2 hq2.le)
      (right_mem_Icc.2 hq2.le) hq2
    dsimp only at hlt
    rw [hc 0 (left_mem_Icc.2 zero_le_one)] at hlt
    exact absurd hσ.1 (not_le.2 hlt)
  · -- above the strip: the source momentum at `q` is above its value `1` at `(q.1, 1)`
    have hlt := strictMonoOn_stripGeneratingSource_snd_stripTwistCoord hJ hJc hF htwist h0
      (hseg (a := 1) (b := q.2) (by linarith [hp.2, hq.2.1]) hq.2.2) (left_mem_Icc.2 hq2.le)
      (right_mem_Icc.2 hq2.le) hq2
    dsimp only at hlt
    rw [hc 1 (right_mem_Icc.2 zero_le_one)] at hlt
    exact absurd hσ.2 (not_le.2 hlt)

/-- **An isolating neighbourhood of the closed band.** On a strip `ℝ × J` over an open interval
`J ⊇ [0, 1]`, let `F` be `C³` and twist, map the line `y = 0` into itself and preserve area on
the closed strip `ℝ × [0, 1]`. Then the closed band `W = G(ℝ × [0, 1])` of twist coordinates has
an open neighbourhood `U` inside the open band `G(ℝ × J)` such that every point of `U` whose
source momentum `-∂₁ S'` for the band generating function `S'` over `J` lies in `[0, 1]` belongs
to `W`. On `U` the band generating function is `C²`
(`TauCeti.contDiffAt_stripBandGeneratingFunction`). -/
theorem exists_isOpen_superset_mem_of_stripGeneratingSource_snd_mem_Icc :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ stripTwistCoord F '' (Prod.snd ⁻¹' Icc 0 1) ⊆ U ∧
      U ⊆ stripTwistCoord F '' (Prod.snd ⁻¹' J) ∧
      ∀ z ∈ U, (stripGeneratingSource (stripBandGeneratingFunction F J
        (stripGeneratingFunction F)) z).2 ∈ Icc (0 : ℝ) 1 →
          z ∈ stripTwistCoord F '' (Prod.snd ⁻¹' Icc 0 1) := by
  set A : Set (ℝ × ℝ) := {q | q.2 ∈ J ∧ ((stripGeneratingSource (stripBandGeneratingFunction F J
    (stripGeneratingFunction F)) (stripTwistCoord F q)).2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1)}
  have hAJ : interior A ⊆ Prod.snd ⁻¹' J := fun q hq ↦ (interior_subset hq).1
  refine ⟨stripTwistCoord F '' interior A, ?_, image_mono fun p hp ↦ mem_interior_iff_mem_nhds.2
    (setOf_mem_imp_mem_Icc_mem_nhds hJ hJc h01 hF hY hdet htwist hp), image_mono hAJ, ?_⟩
  · exact ((isLocalDiffeomorphOn_stripTwistCoord (n := 3) (by norm_num) hJ hF
      htwist).isLocalHomeomorphOn.mono hAJ).isOpen_image isOpen_interior
  · rintro _ ⟨q, hq, rfl⟩ hσ
    exact mem_image_of_mem _ ((interior_subset hq).2 hσ)

/-- **The momenta on a face of the closed band.** On a strip `ℝ × J` over an open interval
`J ⊇ [0, 1]`, let `F` be `C³` and twist, map the line `y = 0` into itself and preserve area on
the closed strip `ℝ × [0, 1]`, and let it map the line `y = c` into itself for a height
`c ∈ [0, 1]`, such as `c = 0` or `c = 1` for a lift of an annulus map. At the point `(x, B(x))` of
the boundary graph `B(x) = X(x, c)`, the differentials of the input momentum `y = -∂₁ S'` and of
the output momentum `Y = ∂₂ S'` of the band generating function `S'` over `J` are proportional,
`B'(x) dY = dy`. Unlike
`TauCeti.deriv_mul_fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one`, this only asks `F`
to preserve area on the closed strip. -/
theorem deriv_mul_fderiv_fderiv_stripBandGeneratingFunction_apply_zero_one_of_mem_Icc {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hface : ∀ s, (F (s, c)).2 = c) (x : ℝ) (v : ℝ × ℝ) :
    deriv (fun s ↦ (F (s, c)).1) x *
        fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
          (stripTwistCoord F (x, c)) v (0, 1) =
      -fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
        (stripTwistCoord F (x, c)) v (1, 0) := by
  have hq : (x, c) ∈ Prod.snd ⁻¹' J := h01 hc
  have hd := (hF _ hq).differentiableAt three_ne_zero
  have hXY := (fderiv_apply_one_zero_fst_mul_fderiv_apply_zero_one_snd_eq_det hd hface).trans
    (hdet _ (mem_preimage.2 hc))
  have hcl : c ∈ closure (interior (Icc (0 : ℝ) 1)) := by
    rwa [closure_interior_Icc zero_ne_one]
  have htw := htwist _ hq
  rw [(hasDerivAt_fst_slice_left hd).deriv,
    fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure hJ hJc h01 ordConnected_Icc
      (left_mem_Icc.2 zero_le_one) hF hY hdet htwist hq hcl,
    fderiv_fderiv_stripBandGeneratingFunction_apply_of_mem_closure hJ hJc h01 ordConnected_Icc
      (left_mem_Icc.2 zero_le_one) hF hY hdet htwist hq hcl]
  field_simp
  linear_combination v.2 * hXY

end ClosedStrip

end TauCeti
