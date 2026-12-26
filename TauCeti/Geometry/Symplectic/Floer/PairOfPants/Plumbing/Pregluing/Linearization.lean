/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Patching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses along the pre-glued composition

Composing two pair-of-pants products counts the configurations at the ends of the one-dimensional
moduli spaces of Floer solutions on the plumbed four-punctured sphere: a pair of pants `u'` on `S' =
ℂ ∖ {0, 1}` whose output converges to an orbit `x`, and a pair of pants `u` on `S` whose input `q`
converges to the same orbit. The Newton iteration that corrects the pre-glued composition `w_R =
preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`) to a solution on the plumbed
sphere of neck length `2R`, in its cylindrical metric `ρ_R (ds² + dt²)`
(`TauCeti.Floer.movingEndsWeight`), needs a right inverse of the linearized operator `D_{w_R} :
W^{1,p}_0 → Lᵖ(ρ_R ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not
depend on `R`. This file constructs it from right inverses of `D_u` and `D_{u'}` on `W^{1,p}_0(S)`,
which exist when `u` and `u'` are regular.

Neither piece is a cylinder, and the plumbed sphere changes with `R`, so the gluing estimate for a
cylinder glued into an end of a fixed domain does not apply. Instead the plumbed sphere is patched
from the two pairs of pants
(`TauCeti.ConformalSobolev.exists_pos_forall_exists_rightInverse_jetOperator_of_isPatch`):

* **The receiving pair of pants** `S` is a patch by the identity, for the cutoff which is `1` below
  the height `R` of the end `q` and `0` beyond `3R / 2`.
* **The inserted pair of pants** `S'` is a patch by the plumbing map `ψ(w) = c_q + f w`, a homothety
  since the plumbing factor `f` is real, for the cutoff which is `0` below the height `R / 2` and
  `1` beyond `R`.
* **The metrics** are comparable over the supports of the cutoffs up to the factor `6`, uniformly in
  `R` (`TauCeti.Floer.movingEndsWeight_plumbingMap_le_mul_cylindricalWeight`,
  `TauCeti.Floer.movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div`).
* **The cutoffs** are functions of the height of slope `O(1 / R)` (`TauCeti.slowCutoff`), and the
  height has derivative at most `1` in the cylindrical metric.
* **The operators** match over the supports of the cutoffs up to an error tending to `0` as
  `R → ∞`: there the data of the plumbed sphere are those of the pieces, and the coefficients along
  `w_R` are close to those along `u` and `u' ∘ ψ⁻¹`
  (`eventually_forall_norm_floerConformalJetCoeff_preglueComposition_sub_le`, in the namespace
  `TauCeti.SymplecticForm`).

The result holds for every exponent `1 ≤ p`; the Newton iteration uses it for `2 < p < ∞`. The
target is a symplectic vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`: if the
  linearized operators along `u` and `u'` have bounded right inverses, then for every large `R` the
  linearized operator along the pre-glued composition has a right inverse of norm at most a constant
  independent of `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit and the associativity
  of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped ENNReal Topology

namespace TauCeti

namespace Floer

variable {q r : Puncture} {L R d : ℝ} {z : ℝ × ℝ} {χ : ℝ → ℝ}

/-- The plumbing factor is real. -/
private theorem ofReal_re_plumbingFactor (q : Puncture) (L : ℝ) :
    ((q.plumbingFactor L).re : ℂ) = q.plumbingFactor L := by
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im, plumbingFactor_eq_mul_ofReal]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, q.endScale = b := by
    cases q
    exacts [⟨1 / 2, by simp⟩, ⟨-(1 / 2), by simp⟩, ⟨2, by simp⟩]
  rw [hb, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- The plumbing factor, as a real number, is not zero. -/
private theorem re_plumbingFactor_ne_zero (q : Puncture) (L : ℝ) : (q.plumbingFactor L).re ≠ 0 :=
  fun h ↦ q.plumbingFactor_ne_zero L (by rw [← ofReal_re_plumbingFactor, h, Complex.ofReal_zero])

/-- The inverse plumbing map is a homothety of the plane. -/
private theorem realChart_sub_endCenter_div_eq_smul (q : Puncture) (L : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z =
      (q.plumbingFactor L).re⁻¹ • (z - Complex.equivRealProdCLM q.endCenter) := by
  rw [realChart_apply, ← ofReal_re_plumbingFactor q L, div_eq_inv_mul, ← Complex.ofReal_inv,
    ← Complex.real_smul, map_smul, map_sub, ContinuousLinearEquiv.apply_symm_apply,
    Complex.ofReal_re]

/-- The derivative of the plumbing map in the direction `∂_s` is the real number `f`. -/
private theorem fderiv_realChart_plumbingMap_stdComplexLineReal (q : Puncture) (L : ℝ)
    (w : ℝ × ℝ) :
    fderiv ℝ (realChart (q.plumbingMap L)) w stdComplexLineReal = ((q.plumbingFactor L).re, 0) := by
  rw [TauCeti.Complex.fderiv_realChart_apply (q.hasDerivAt_plumbingMap L _),
    equivRealProdCLM_symm_stdComplexLineReal, mul_one, ← ofReal_re_plumbingFactor q L]
  ext <;> simp

/-! ### The cutoffs of the two pieces -/

/-- A function of the height of the end `q` with slope at most `d` has derivative at most `d` in the
cylindrical metric of the plumbed sphere. -/
private theorem abs_fderiv_comp_fst_positiveEndCoord_le (r : Puncture) (hχ : ContDiff ℝ 1 χ)
    (hd : ∀ s, |deriv χ s| ≤ d) (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    |fderiv ℝ (fun z ↦ χ (positiveEndCoord q z).1) z (1, 0)| ≤
        d * √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z) ∧
      |fderiv ℝ (fun z ↦ χ (positiveEndCoord q z).1) z (0, 1)| ≤
        d * √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z) := by
  set Φ := positiveEndBandChart q
  set ζ := endBandCoord q z
  have hzζ : Φ.chart ζ = z := by
    rw [positiveEndBandChart_chart, positiveEndChart_endBandCoord q hz]
  have hcomp : (fun ζ : ℝ × ℝ ↦ χ ζ.1) ∘ Φ.bandCoord = fun z ↦ χ (positiveEndCoord q z).1 := by
    funext y
    simp [Φ, endBandCoord_apply]
  have hdiff : DifferentiableAt ℝ (fun z ↦ χ (positiveEndCoord q z).1) z :=
    (hχ.differentiable one_ne_zero _).comp z
      ((contDiffAt_fst_positiveEndCoord q (n := 1) hz).differentiableAt one_ne_zero)
  have hξ (v : ℝ × ℝ) : fderiv ℝ (fun ζ : ℝ × ℝ ↦ χ ζ.1) ζ v = v.1 * deriv χ ζ.1 := by
    have h := ((hχ.differentiable one_ne_zero ζ.1).hasDerivAt.hasFDerivAt.comp ζ
      (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
    simp only [Function.comp_def] at h
    rw [h]
    simp
  obtain ⟨h₁, h₂⟩ := Φ.fderiv_comp_bandCoord_chart (ξ := fun ζ : ℝ × ℝ ↦ χ ζ.1) (fun _ _ ↦ rfl)
    (ζ := ζ) (by rw [hcomp, hzζ]; exact hdiff)
  have hr := Φ.scale_pos ζ
  have hs : 1 ≤ Φ.scale ζ *
      √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z) := by
    have h := two_mul_pi_le_positiveEndChartScale_mul_sqrt_movingEndsWeight q L r ζ
    rw [← positiveEndBandChart_scale, ← positiveEndBandChart_chart, hzζ] at h
    linarith [Real.two_le_pi]
  -- Both partial derivatives are the slope times a component of a vector of length `r`, over `r²`.
  have key {a : ℝ} (ha : |a| ≤ Φ.scale ζ) : |(Φ.scale ζ ^ 2)⁻¹ * (a * deriv χ ζ.1)| ≤
      d * √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z) := by
    have hd₀ : 0 ≤ d := (abs_nonneg _).trans (hd 0)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc |a| * |deriv χ ζ.1| ≤ Φ.scale ζ * d := mul_le_mul ha (hd _) (abs_nonneg _) hr.le
      _ ≤ Φ.scale ζ * d * (Φ.scale ζ *
            √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z)) :=
          le_mul_of_one_le_right (by positivity) hs
      _ = _ := by ring
  rw [hcomp, hzζ] at h₁ h₂
  rw [h₁, h₂, hξ, hξ]
  simp only [smul_eq_mul, one_mul, zero_mul, mul_zero, sub_zero, add_zero]
  exact ⟨key (Φ.abs_fst_fderiv_chart_le ζ), key (Φ.abs_snd_fderiv_chart_le ζ)⟩

/-- Where a function `χ` of the height vanishes for heights off a closed set `S`, the height of a
point of its support other than the center of the end lies in `S`. -/
private theorem fst_positiveEndCoord_mem_of_mem_tsupport {S : Set ℝ} (hS : IsClosed S)
    (hχ : ∀ s ∉ S, χ s = 0) (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : z ∈ tsupport fun z ↦ χ (positiveEndCoord q z).1) : (positiveEndCoord q z).1 ∈ S := by
  by_contra hzS
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ h
  filter_upwards [(contDiffAt_fst_positiveEndCoord q (n := 0) hz).continuousAt
    (hS.isOpen_compl.mem_nhds hzS)] with y hy
  exact hχ _ hy

/-- A point of the plumbed sphere is a point of the receiving pair of pants other than `ψ(1)`. -/
private theorem forall_ne_iff (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) :
    (∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] i) ↔
      z ∈ thricePuncturedSphereReal ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1 := by
  rw [mem_thricePuncturedSphereReal_iff, ← plumbedCenters_def]
  exact Set.ext_iff.1 (setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr L) z

/-- A point of the plumbed sphere is not the center of the end `q`. -/
private theorem ne_endCenter_of_forall_ne (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
    ![q.endCenter, q.plumbingMap L 1, r.endCenter] i) :
    Complex.equivRealProdCLM.symm z ≠ q.endCenter := by simpa using hz 0

/-- The slowly varying cutoffs have slopes tending to `0`. -/
private theorem eventually_forall_abs_deriv_slowCutoff_le (hd : 0 < d) :
    ∀ᶠ R in atTop, ∀ s, |deriv (slowCutoff R) s| ≤ d := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hslope : Tendsto (fun R : ℝ ↦ 2 / R * L) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const L
  filter_upwards [(tendsto_order.1 hslope).2 d hd, eventually_gt_atTop 0] with R hdR hR s
  exact (abs_deriv_slowCutoff_le hR hL s).trans hdR.le

/-- Every point lies on exactly one side of the height `R` of the end `q`. -/
private theorem existsUnique_mem_cons_lt_le (q : Puncture) (R : ℝ) (z : ℝ × ℝ) :
    ∃! i : Fin 2, z ∈ (![{z | (positiveEndCoord q z).1 < R}, {z | R ≤ (positiveEndCoord q z).1}] :
      Fin 2 → Set (ℝ × ℝ)) i := by
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · exact ⟨0, h, Fin.forall_fin_two.2 ⟨fun _ ↦ rfl, fun h' ↦ absurd h (not_lt.2 h')⟩⟩
  · exact ⟨1, h, Fin.forall_fin_two.2 ⟨fun h' ↦ absurd h' (not_lt.2 h), fun _ ↦ rfl⟩⟩

/-- On the support of the cutoff of the receiving pair of pants the height is at most `3R / 2`. -/
private theorem fst_positiveEndCoord_le_of_mem_tsupport (hR : 0 < R)
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : z ∈ tsupport fun z ↦ slowCutoff R (2 * R - (positiveEndCoord q z).1)) :
    (positiveEndCoord q z).1 ≤ 3 * R / 2 :=
  fst_positiveEndCoord_mem_of_mem_tsupport (χ := fun s ↦ slowCutoff R (2 * R - s)) isClosed_Iic
    (fun s hs ↦ slowCutoff_eq_zero hR (by rw [mem_Iic, not_le] at hs; linarith)) hz h

/-- On the support of the cutoff of the inserted pair of pants the height is at least `R / 2`. -/
private theorem le_fst_positiveEndCoord_of_mem_tsupport (hR : 0 < R)
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : z ∈ tsupport fun z ↦ slowCutoff R (positiveEndCoord q z).1) :
    R / 2 ≤ (positiveEndCoord q z).1 :=
  fst_positiveEndCoord_mem_of_mem_tsupport (χ := slowCutoff R) isClosed_Ici
    (fun s hs ↦ slowCutoff_eq_zero hR (by rw [mem_Ici, not_le] at hs; exact hs.le)) hz h

/-- **The receiving pair of pants is a patch of the plumbed sphere**, for a cutoff which is `1`
below the height `R` of the end `q` and `0` beyond the height `3R / 2`. -/
private theorem isPatch_receiving (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hR : 0 < R)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) :
    IsPatch {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      thricePuncturedSphereReal cylindricalWeight 1 0
      (fun z ↦ slowCutoff R (2 * R - (positiveEndCoord q z).1))
      {z | (positiveEndCoord q z).1 < R} 6 d := by
  have hθ (z : ℝ × ℝ) : (1 : ℝ)⁻¹ • (z - 0) = z := by simp
  have hχ : ContDiff ℝ 2 fun s ↦ slowCutoff R (2 * R - s) :=
    (contDiff_slowCutoff R).comp (contDiff_const.sub contDiff_id)
  have hne {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :=
    ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  constructor
  · exact one_ne_zero
  · intro z hz _
    rw [hθ]
    exact ((forall_ne_iff hq hrq hr).1 hz).1
  · simp only [hθ]
    exact fun z hz ↦ (hχ.contDiffAt.comp z
      (contDiffAt_fst_positiveEndCoord q (hne hz))).contDiffWithinAt
  · intro z hzβ hz
    rw [hθ] at hz
    refine (forall_ne_iff hq hrq hr).2 ⟨hz, fun hψ ↦ ?_⟩
    -- The point `ψ(1)` lies beyond the height `2R` of the end `q`.
    have h := re_endCoord_inf_sub_endCenter_div q (2 * R) (hne hz)
    rw [hψ, plumbingMap_sub_endCenter_div_plumbingFactor, ← hψ] at h
    have h1 : ¬ (0 : ℝ) < -(inf.endCoord 1).re := by
      rw [lt_neg_re_endCoord_inf_iff one_ne_zero]
      norm_num
    have h2 := fst_positiveEndCoord_le_of_mem_tsupport hR (hne hz) hzβ
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h2
    linarith
  · exact fun z _ ↦ abs_slowCutoff_le_one R _
  · exact measurableSet_lt (measurable_positiveEndCoord q).fst measurable_const
  · exact fun z _ hz ↦ slowCutoff_eq_one hR.le (by rw [mem_ofPred_eq] at hz; linarith)
  · intro z hz hzβ
    have hzS := ((forall_ne_iff hq hrq hr).1 hz).1
    rw [hθ, one_pow, inv_one, one_mul]
    exact movingEndsWeight_plumbingMap_le_mul_cylindricalWeight hq hrq hr hzS
      ((fst_positiveEndCoord_le_of_mem_tsupport hR (hne hzS) hzβ).trans (by linarith))
  · intro z _ _
    rw [hθ, one_pow, inv_one, one_mul]
    linarith [cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr (2 * R) z,
      movingEndsWeight_pos ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z]
  · intro z hz _
    refine abs_fderiv_comp_fst_positiveEndCoord_le (χ := fun s ↦ slowCutoff R (2 * R - s)) r
      (hχ.of_le one_le_two) (fun s ↦ ?_) (hne ((forall_ne_iff hq hrq hr).1 hz).1)
    rw [deriv_comp_const_sub, abs_neg]
    exact hd _

/-- The points of the plane over the inserted pair of pants are those other than `c_q` and `ψ(1)`.
-/
private theorem realChart_sub_endCenter_div_mem_iff (q : Puncture) (L : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z ∈ thricePuncturedSphereReal ↔
      Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1 := by
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
  refine and_congr ?_ (not_congr (sub_endCenter_div_plumbingFactor_eq_one_iff q L))
  simp [q.plumbingFactor_ne_zero, sub_eq_zero]

/-- **The inserted pair of pants is a patch of the plumbed sphere**, through the inverse plumbing
map, for a cutoff which is `0` below the height `R / 2` of the end `q` and `1` beyond the height
`R`. -/
private theorem isPatch_inserted (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hR : 0 < R)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) :
    IsPatch {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      thricePuncturedSphereReal cylindricalWeight (q.plumbingFactor (2 * R)).re
      (Complex.equivRealProdCLM q.endCenter)
      (fun z ↦ slowCutoff R (positiveEndCoord q z).1) {z | R ≤ (positiveEndCoord q z).1} 6 d := by
  set f := q.plumbingFactor (2 * R)
  have hf := re_plumbingFactor_ne_zero q (2 * R)
  have hθ (z : ℝ × ℝ) : f.re⁻¹ • (z - Complex.equivRealProdCLM q.endCenter) =
      realChart (fun w ↦ (w - q.endCenter) / f) z :=
    (realChart_sub_endCenter_div_eq_smul q _ z).symm
  have hf2 : f.re ^ 2 = ‖f‖ ^ 2 := by
    calc f.re ^ 2 = ‖(f.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = ‖f‖ ^ 2 := by rw [ofReal_re_plumbingFactor]
  have hmem (z : ℝ × ℝ) : realChart (fun w ↦ (w - q.endCenter) / f) z ∈ thricePuncturedSphereReal ↔
      Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (2 * R) 1 :=
    realChart_sub_endCenter_div_mem_iff q (2 * R) z
  constructor
  · exact hf
  · intro z hz _
    rw [hθ, hmem]
    exact ⟨ne_endCenter_of_forall_ne hz, by simpa using hz 1⟩
  · simp only [hθ, hmem]
    exact fun z hz ↦ ((contDiff_slowCutoff R).contDiffAt.comp z
      (contDiffAt_fst_positiveEndCoord q hz.1)).contDiffWithinAt
  · intro z hzβ hz
    rw [hθ, hmem] at hz
    -- The other input of the receiving pair of pants is at height at most `0`.
    refine Fin.forall_fin_succ.2 ⟨by simpa using hz.1, Fin.forall_fin_two.2
      ⟨by simpa using hz.2, ?_⟩⟩
    intro hzr
    have hzr' : Complex.equivRealProdCLM.symm z = r.endCenter := by simpa using hzr
    have h2 := le_fst_positiveEndCoord_of_mem_tsupport hR hz.1 hzβ
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h2
    have := re_endCoord_nonpos_of_le_norm_sub_endCenter hq
      (w := Complex.equivRealProdCLM.symm z) (by
        rw [hzr', norm_endCenter_sub_endCenter hr hq hrq.symm]; norm_num)
    linarith
  · exact fun z _ ↦ abs_slowCutoff_le_one R _
  · exact measurableSet_le measurable_const (measurable_positiveEndCoord q).fst
  · exact fun z _ hz ↦ slowCutoff_eq_one hR.le hz
  · intro z hz hzβ
    rw [hθ, hf2]
    have h := movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div hq hrq hr
      (2 * R) (ne_endCenter_of_forall_ne hz) ((half_pos hR).le.trans
        (le_fst_positiveEndCoord_of_mem_tsupport hR (ne_endCenter_of_forall_ne hz) hzβ))
    have hpos := movingEndsWeight_pos ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z
    linarith
  · intro z _ _
    rw [hθ, hf2, inv_mul_le_iff₀ (by rw [← hf2]; positivity)]
    have h := cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight q (2 * R) r z
    have hpos := movingEndsWeight_pos ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact fun z hz _ ↦ abs_fderiv_comp_fst_positiveEndCoord_le r
      ((contDiff_slowCutoff R).of_le one_le_two) hd (ne_endCenter_of_forall_ne hz)

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q r : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-! ### The coefficient fields on the two pieces -/

/-- The mismatch of the coefficient fields of two linearized Floer operators on a patch, from the
closeness of their leading and zeroth-order coefficients. -/
private theorem norm_floerConformalJetCoeff_apply_sub_patchRatio_smul_le (ω : SymplecticForm V)
    {ρ ρ₁ : ℝ × ℝ → ℝ} {a : ℝ} {c z : ℝ × ℝ} (hρ₁ : 0 < ρ₁ (a⁻¹ • (z - c)))
    {J J₁ : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks₁ Kt₁ : ℝ × ℝ → V → ℝ} {w w₁ : ℝ × ℝ → V} {C ε : ℝ}
    (hε : 0 ≤ ε) (hκ : |patchRatio ρ ρ₁ a c z| ≤ C)
    (hJ : ‖J z (w z) - J₁ (a⁻¹ • (z - c)) (w₁ (a⁻¹ • (z - c)))‖ ≤ ε)
    (hC : (√(ρ z))⁻¹ * ‖ω.floerLinearizationCoeff J Ks Kt w z -
      a⁻¹ • ω.floerLinearizationCoeff J₁ Ks₁ Kt₁ w₁ (a⁻¹ • (z - c))‖ ≤ ε) (y : V × V × V) :
    ‖ω.floerConformalJetCoeff ρ J Ks Kt w z
        (y.1, patchRatio ρ ρ₁ a c z • y.2.1, patchRatio ρ ρ₁ a c z • y.2.2) -
      patchRatio ρ ρ₁ a c z • ω.floerConformalJetCoeff ρ₁ J₁ Ks₁ Kt₁ w₁ (a⁻¹ • (z - c)) y‖ ≤
        (C + 1) * ε * ‖y‖ := by
  set κ := patchRatio ρ ρ₁ a c z with hκd
  set θ := a⁻¹ • (z - c)
  have hs : √(ρ₁ θ) ≠ 0 := (Real.sqrt_pos.2 hρ₁).ne'
  have hκρ : κ * (√(ρ₁ θ))⁻¹ = (√(ρ z))⁻¹ * a⁻¹ := by
    rw [hκd, patchRatio_def, div_eq_mul_inv, mul_right_comm, mul_inv_cancel_right₀ hs, mul_comm]
  have he : ω.floerConformalJetCoeff ρ J Ks Kt w z (y.1, κ • y.2.1, κ • y.2.2) -
      κ • ω.floerConformalJetCoeff ρ₁ J₁ Ks₁ Kt₁ w₁ θ y =
        κ • (J z (w z) - J₁ θ (w₁ θ)) y.2.2 +
          (√(ρ z))⁻¹ • (ω.floerLinearizationCoeff J Ks Kt w z -
            a⁻¹ • ω.floerLinearizationCoeff J₁ Ks₁ Kt₁ w₁ θ) y.1 := by
    rw [floerConformalJetCoeff_apply, floerConformalJetCoeff_apply, smul_add, smul_add,
      smul_smul κ, hκρ, sub_apply, sub_apply, smul_apply, map_smul, smul_sub, smul_sub, smul_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), add_mul,
    add_mul, one_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul hκ ((le_opNorm _ _).trans (mul_le_mul hJ
      ((_root_.norm_snd_le _).trans (_root_.norm_snd_le _)) (norm_nonneg _) hε)) (norm_nonneg _)
        ((abs_nonneg _).trans hκ)
  · calc _ ≤ (√(ρ z))⁻¹ * (‖ω.floerLinearizationCoeff J Ks Kt w z -
            a⁻¹ • ω.floerLinearizationCoeff J₁ Ks₁ Kt₁ w₁ θ‖ * ‖y.1‖) := by
          gcongr
          exact le_opNorm _ _
      _ ≤ ε * ‖y‖ := by
          rw [← mul_assoc]
          exact mul_le_mul hC (_root_.norm_fst_le y) (norm_nonneg _) hε

omit [FiniteDimensional ℝ V] in
/-- The components of the plumbed perturbation at a point of the plumbed sphere are `C²` functions
of the target point. -/
private theorem contDiff_plumbedPerturbation_target (hq : q ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) {L : ℝ} (hL : 4 < L) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) (v : ℂ) :
    ContDiff ℝ 2 fun y ↦
      plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) y v :=
  contDiff_iff_contDiffAt.2 fun y ↦ (contDiffAt_uncurry_plumbedPerturbation hq hHa hHb
    hHas hHbs hab hL hz y v).comp y (contDiffAt_const.prodMk contDiffAt_id)

/-- **The zeroth-order coefficient of the inserted pair of pants.** At a point `z` of the plumbed
sphere of height at least `2` on the end `q`, the zeroth-order coefficient of the linearized
operator of the data of the plumbed sphere along `u' ∘ ψ⁻¹` is `f⁻¹` times that of the data of the
inserted pair of pants along `u'` at `ψ⁻¹(z)`, for the real plumbing factor `f`. -/
private theorem floerLinearizationCoeff_comp_realChart_eq (ω : SymplecticForm V)
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J Ja : ℝ × ℝ → V → AlmostComplexStructure V} {R : ℝ} (hR : 2 < R)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i)
    (h : 2 ≤ (positiveEndCoord q z).1) :
    ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z =
      (q.plumbingFactor (2 * R)).re⁻¹ •
        ω.floerLinearizationCoeff (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) u'
          (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z) := by
  set g := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R) with hg
  set ψ := realChart (q.plumbingMap (2 * R))
  have hψg : ψ (g z) = z := rightInverse_realChart_plumbingMap q (2 * R) z
  have hzS := (forall_ne_iff hq hrq hr).1 hz
  have hzq := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hzS.1) q
  have hgz : Complex.equivRealProdCLM.symm (g z) =
      (Complex.equivRealProdCLM.symm z - q.endCenter) / q.plumbingFactor (2 * R) :=
    equivRealProdCLM_symm_realChart _ z
  have hgS : g z ∈ thricePuncturedSphereReal :=
    (realChart_sub_endCenter_div_mem_iff q (2 * R) z).2 ⟨hzq, hzS.2⟩
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  have hψ' := q.hasDerivAt_plumbingMap (2 * R)
  have hgd : DifferentiableAt ℝ (u' ∘ g) (ψ (g z)) := by
    rw [hψg]
    exact ((hu'.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hgS)).differentiableAt
      one_ne_zero).comp z ((TauCeti.Complex.contDiff_realChart (n := 1)
        (by fun_prop)).differentiable one_ne_zero _)
  have hK (v : ℂ) := contDiff_plumbedPerturbation_target hq hHa hHb hHas hHbs hab
    (L := 2 * R) (by linarith) (hψg.symm ▸ hzS) v
  have hpull := ω.floerLinearizationCoeff_perturbationPullback_eq_sub (φ := ψ) (w := g z) (J := J)
    (Ks := fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
      Complex.I) (u := u' ∘ g) (TauCeti.Complex.hasFDerivAt_realChart (hψ' _)).differentiableAt
    (isComplexLinearMap_fderiv_realChart (hψ' _)) hgd
    (.of_forall fun y ↦ (hK 1).differentiable two_ne_zero y)
    (.of_forall fun y ↦ (hK Complex.I).differentiable two_ne_zero y)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hK 1)).differentiable one_ne_zero _)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hK Complex.I)).differentiable one_ne_zero _)
  rw [fderiv_realChart_plumbingMap_stdComplexLineReal] at hpull
  simp only [zero_smul, sub_zero, hψg] at hpull
  -- The pulled-back data are those of the inserted pair of pants.
  have hre := re_endCoord_inf_sub_endCenter_div q (2 * R) hzq
  rw [← hgz] at hre
  have hKa (v : ℝ × ℝ) : perturbationPullback ψ
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x Complex.I)
      v (g z) = fun y ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm (g z)) y
        (Complex.equivRealProdCLM.symm v) := by
    funext y
    exact perturbationPullback_realChart_plumbedPerturbation hq hab
      (mem_thricePuncturedSphereReal_iff.1 hgS).1 (by rw [endSign_inf, hre]; linarith) y v
  have hu'g : (u' ∘ g) ∘ ψ = u' :=
    funext fun w ↦ congrArg u' (leftInverse_realChart_plumbingMap q (2 * R) w)
  have hJg := hJa (g z) (mem_thricePuncturedSphereReal_iff.1 hgS).1 (by rw [hre]; linarith)
  rw [hu'g, ω.floerLinearizationCoeff_congr_data u'
    (J' := fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
    (by funext y; rw [hJg]) (by rw [hKa, equivRealProdCLM_symm_stdComplexLineReal])
    (by rw [hKa, equivRealProdCLM_symm_stdComplexLineImag])] at hpull
  rw [hpull, inv_smul_smul₀ (re_plumbingFactor_ne_zero q (2 * R))]

/-- Closeness of two coefficient fields for the cylindrical weight gives closeness of the leading
coefficients, and of the zeroth-order coefficients in the metric of the plumbed sphere, whose weight
is larger. -/
private theorem norm_sub_le_and_mul_norm_sub_le (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (L : ℝ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w w' : ℝ × ℝ → V} {z : ℝ × ℝ} {ε : ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt w z -
      ω.floerConformalJetCoeff cylindricalWeight J Ks Kt w' z‖ ≤ ε) :
    ‖J z (w z) - J z (w' z)‖ ≤ ε ∧
      (√(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z))⁻¹ *
        ‖ω.floerLinearizationCoeff J Ks Kt w z - ω.floerLinearizationCoeff J Ks Kt w' z‖ ≤ ε := by
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def] at h
  refine ⟨(norm_sub_le_norm_firstOrderJetCoeff_sub _ _ _ _).trans h, ?_⟩
  have h' := (norm_sub_le_norm_firstOrderJetCoeff_sub_right _ _ _ _).trans h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h'
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h'
  exact inv_anti₀ (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz))
    (Real.sqrt_le_sqrt (cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr L z))

/-- Up to the height `2R - 2` of the end `q`, the zeroth-order coefficient of the linearized
operator of the data of the plumbed sphere is that of the data of the receiving pair of pants. -/
private theorem floerLinearizationCoeff_plumbedPerturbation_eq (ω : SymplecticForm V)
    (hq : q ≠ inf) (hab : Hb q = Ha inf) {J Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R : ℝ}
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    {z : ℝ × ℝ} (h : (positiveEndCoord q z).1 ≤ 2 * R - 2) (w : ℝ × ℝ → V) :
    ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) w z =
      ω.floerLinearizationCoeff (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        w z := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  refine ω.floerLinearizationCoeff_congr_data w ?_ ?_ ?_ <;> funext y
  · rw [hJb z h]
  · rw [plumbedPerturbation_of_re_endCoord_le hq hab h]
  · rw [plumbedPerturbation_of_re_endCoord_le hq hab h]

/-- **The mismatch on the receiving pair of pants.** On the support of the cutoff of the receiving
pair of pants, the coefficient field of the plumbed sphere along the pre-glued composition and that
of the receiving pair of pants along `u` match up to `7 ε`, if the coefficient fields of the data of
the receiving pair of pants along the two maps are within `ε`. -/
private theorem norm_floerConformalJetCoeff_receiving_sub_le (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    {J Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R δ ε : ℝ} (hR : 0 < R)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ δ)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i)
    (hzβ : z ∈ tsupport fun z ↦ slowCutoff R (2 * R - (positiveEndCoord q z).1))
    (h : (positiveEndCoord q z).1 ≤ 2 * R - 2)
    (hN : ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueComposition q x u u' R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z‖ ≤ ε) (y : V × V × V) :
    ‖ω.floerConformalJetCoeff
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) (preglueComposition q x u u' R) z
          (y.1, patchRatio (movingEndsWeight
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight 1 0 z • y.2.1,
            patchRatio (movingEndsWeight
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight 1 0 z •
                y.2.2) -
        patchRatio (movingEndsWeight
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight 1 0 z •
            ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
              u ((1 : ℝ)⁻¹ • (z - 0)) y‖ ≤ (6 + 1) * ε * ‖y‖ := by
  have hzS := ((forall_ne_iff hq hrq hr).1 hz).1
  have hθ : (1 : ℝ)⁻¹ • (z - 0) = z := by simp
  obtain ⟨h₁, h₂⟩ := norm_sub_le_and_mul_norm_sub_le ω hq hrq hr (2 * R) hzS hN
  have hκ := (isPatch_receiving hq hrq hr hR hd).abs_patchRatio_le
    (isWeight_movingEndsWeight _) isWeight_cylindricalWeight (by norm_num) hz hzβ
  have h' : (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 := by
    rwa [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  refine ω.norm_floerConformalJetCoeff_apply_sub_patchRatio_smul_le
    (by rw [hθ]; exact isWeight_cylindricalWeight.pos z hzS) ((norm_nonneg _).trans hN) hκ ?_ ?_ y
  · rw [hθ, hJb z h']
    exact h₁
  · rw [hθ, inv_one, one_smul, floerLinearizationCoeff_plumbedPerturbation_eq ω hq hab hJb h]
    exact h₂

/-- **The pre-glued composition and the inserted pair of pants.** At a point beyond the height
`R / 2` of the end `q`, the leading and zeroth-order coefficients of the linearized operators of the
data of the plumbed sphere along the pre-glued composition and along `u' ∘ ψ⁻¹` are close: either
the point is on the neck, where the data are those of the receiving pair of pants, or the two maps
agree near it. -/
private theorem norm_preglueComposition_sub_inserted_le (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    {J Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R ε : ℝ} (hR : 4 ≤ R)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hN : ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueComposition q x u u' R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z‖ ≤ ε) :
    ‖(J z (preglueComposition q x u u' R z)).toLinearMap.toContinuousLinearMap -
        (J z ((u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R))
          z)).toLinearMap.toContinuousLinearMap‖ ≤ ε ∧
      (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ *
        ‖ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
              Complex.I) (preglueComposition q x u u' R) z -
          ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
              Complex.I) 
            (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z‖ ≤ ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hN
  rcases le_or_gt (positiveEndCoord q z).1 (R + 1) with h₁ | h₁
  · have h' : (positiveEndCoord q z).1 ≤ 2 * R - 2 := by linarith
    obtain ⟨h₂, h₃⟩ := norm_sub_le_and_mul_norm_sub_le ω hq hrq hr (2 * R) hz hN
    rw [floerLinearizationCoeff_plumbedPerturbation_eq ω hq hab hJb h',
      floerLinearizationCoeff_plumbedPerturbation_eq ω hq hab hJb h',
      hJb z (by rwa [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h')]
    exact ⟨h₂, h₃⟩
  · have he := preglueComposition_eventuallyEq_of_add_one_lt (x := x) (u := u) (u' := u') hq
      (by linarith) (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) h₁
    rw [he.eq_of_nhds, ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ he, sub_self,
      sub_self, norm_zero, mul_zero]
    exact ⟨hε, hε⟩

/-- **The mismatch on the inserted pair of pants.** On the support of the cutoff of the inserted
pair of pants, the coefficient field of the plumbed sphere along the pre-glued composition and that
of the inserted pair of pants along `u'` match up to `7 ε`, if the coefficient fields of the data of
the receiving pair of pants along the pre-glued composition and along `u' ∘ ψ⁻¹` are within `ε`. -/
private theorem norm_floerConformalJetCoeff_inserted_sub_le (ω : SymplecticForm V) (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {R δ ε : ℝ} (hR : 4 ≤ R)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ δ)
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i)
    (hzβ : z ∈ tsupport fun z ↦ slowCutoff R (positiveEndCoord q z).1)
    (hN : ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueComposition q x u u' R) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u' ∘ realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z‖ ≤ ε)
    (y : V × V × V) :
    ‖ω.floerConformalJetCoeff
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) (preglueComposition q x u u' R) z
          (y.1, patchRatio (movingEndsWeight
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight
                (q.plumbingFactor (2 * R)).re (Complex.equivRealProdCLM q.endCenter) z • y.2.1,
            patchRatio (movingEndsWeight
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight
                (q.plumbingFactor (2 * R)).re (Complex.equivRealProdCLM q.endCenter) z • y.2.2) -
        patchRatio (movingEndsWeight
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) cylindricalWeight
            (q.plumbingFactor (2 * R)).re (Complex.equivRealProdCLM q.endCenter) z •
            ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
              u' ((q.plumbingFactor (2 * R)).re⁻¹ •
                (z - Complex.equivRealProdCLM q.endCenter)) y‖ ≤ (6 + 1) * ε * ‖y‖ := by
  have hR0 : 0 < R := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans hN
  have hzS := ((forall_ne_iff hq hrq hr).1 hz).1
  have hzq := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hzS) q
  have h := le_fst_positiveEndCoord_of_mem_tsupport hR0 hzq hzβ
  have hP := isPatch_inserted hq hrq hr hR0 hd
  have hκ := hP.abs_patchRatio_le (isWeight_movingEndsWeight _) isWeight_cylindricalWeight
    (by norm_num) hz hzβ
  have hgS := hP.mem z hz hzβ
  rw [← realChart_sub_endCenter_div_eq_smul] at hgS
  set g := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R) with hg
  -- At `ψ⁻¹(z)` the structures of the inserted pair of pants are those of the plumbed sphere.
  have hJg : Ja (g z) = J z := by
    have hre : (q.endCoord (Complex.equivRealProdCLM.symm z)).re = (positiveEndCoord q z).1 := by
      rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
    rw [← hJa (g z) (mem_thricePuncturedSphereReal_iff.1 hgS).1 (by
      rw [hg, equivRealProdCLM_symm_realChart, re_endCoord_inf_sub_endCenter_div q _ hzq, hre]
      linarith)]
    exact congrArg J (rightInverse_realChart_plumbingMap q (2 * R) z)
  have hC := floerLinearizationCoeff_comp_realChart_eq ω hq hrq hr hab hHa hHb hHas hHbs
    (by linarith) hJa hu' hz (by linarith)
  obtain ⟨h₁, h₂⟩ := norm_preglueComposition_sub_inserted_le ω hq hrq hr hab hR hJb hzS hN
  rw [hC] at h₂
  refine ω.norm_floerConformalJetCoeff_apply_sub_patchRatio_smul_le ?_ hε hκ ?_ ?_ y
  · rw [← realChart_sub_endCenter_div_eq_smul]
    exact isWeight_cylindricalWeight.pos _ hgS
  · rw [← realChart_sub_endCenter_div_eq_smul, hJg]
    exact h₁
  · rw [← realChart_sub_endCenter_div_eq_smul]
    exact h₂

/-- The coefficient field of the linearized operator of the data of the plumbed sphere along a `C¹`
map is almost everywhere strongly measurable for the area of the plumbed sphere. -/
private theorem aestronglyMeasurable_floerConformalJetCoeff_plumbedPerturbation
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J : ℝ × ℝ → V → V →L[ℝ] V} {R : ℝ} (hR : 2 < R) {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}) :
    AEStronglyMeasurable (ω.floerConformalJetCoeff
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) J
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I) w)
      (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) := by
  have hW := isWeight_movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]
  have hK (v : ℂ) (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i) (y : V) :=
    contDiffAt_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab (by linarith : 4 < 2 * R)
      (z := z) ((forall_ne_iff hq hrq hr).1 hz) y v
  exact ((ω.continuousOn_floerConformalJetCoeff hW hJ (fun z hz ↦ hK 1 z hz _)
    (fun z hz ↦ hK Complex.I z hz _) hw).aestronglyMeasurable hW.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous

/-- A field essentially bounded on `U` is almost everywhere bounded for the area of a weight. -/
private theorem exists_ae_areaMeasure_norm_le {E : Type*} [NormedAddCommGroup E]
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {M : ℝ × ℝ → E} (hM : MemLp M ∞ (volume.restrict U)) :
    ∃ B, 0 ≤ B ∧ ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ B :=
  ⟨_, lpNorm_nonneg, areaMeasure_absolutelyContinuous.ae_le (ae_le_lpNorm_exponent_top hM)⟩

/-! ### Uniformly bounded right inverses -/

/-- **Uniformly bounded right inverses along the pre-glued composition.** Let `q` and `r` be the two
inputs of a pair of pants. Let `u` be a Floer pair of pants for the pair-of-pants data of
Hamiltonians `H_b` and structures `J_b`, and `u'` one for `H_a` and `J_a`, both of class `C¹` on `S
= ℂ ∖ {0, 1}`, for `C²` Hamiltonians of period one, such that the input `q` of `u` and the output of
`u'` carry the same Hamiltonian `H_b(q) = H_a(∞)` and converge in `C¹` to the same orbit `x` at an
exponential rate `κ > 0`, with `J_b` and `J_a` equal to a `C¹` period-one family `J_e(t)` far out on
these ends. Let `J_R` be structures on the plumbed sphere of neck length `2R` which are `J_b` on the
receiving part and pull back to `J_a` on the inserted part, of class `C¹` along the pre-glued
composition `w_R = preglueComposition q x u u' R`, and let the coefficients of the linearized
operators along `u` and `u'` be essentially bounded.

If the linearized operators `D_u` and `D_{u'}` from `W^{1,p}_0(S)` to `Lᵖ(S, ρ ds dt)`, for the
cylindrical metric of `S` and `1 ≤ p`, have bounded right inverses, then there is a constant `C₁`
such that for every large `R` the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)` of `J_R`
and the plumbed perturbation `K_R = plumbedPerturbation H_a H_b q (2R)`, on the plumbed sphere `ℂ ∖
{c_q, ψ(1), c_r}` with its cylindrical weight `ρ_R` (`TauCeti.Floer.movingEndsWeight`), has a right
inverse of norm at most `C₁`. For `2 < p < ∞` these are the right inverses which the Newton
iteration of gluing takes as its hypothesis
(`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueComposition`). -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 2 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 2 (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hJ : ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ContDiffAt ℝ 1 (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (z, preglueComposition q x u u' R z))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
          (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I) u') ∞
          (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
          Qu = ContinuousLinearMap.id ℝ _)
    (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u').comp Qu' = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  simp only [floerConformalW1pOperator_def] at hQu hQu' ⊢
  have hac := areaMeasure_absolutelyContinuous (U := thricePuncturedSphereReal)
    (ρ := cylindricalWeight)
  obtain ⟨B, hB₀, hB⟩ := exists_ae_areaMeasure_norm_le (ρ := cylindricalWeight) hM
  obtain ⟨B', -, hB'⟩ := exists_ae_areaMeasure_norm_le (ρ := cylindricalWeight) hM'
  -- The tolerance of the patching theorem for the two pieces.
  obtain ⟨δ, hδ, C₁, hpatch⟩ := exists_pos_forall_exists_rightInverse_jetOperator_of_isPatch V V
    (Fin 2) p (C := 6) (by norm_num) (B := max B B') (K := max ‖Qu‖ ‖Qu'‖)
    (hB₀.trans (le_max_left _ _)) (Qu.opNorm_nonneg.trans (le_max_left _ _))
  refine ⟨C₁, ?_⟩
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueComposition_sub_le ω hq hab
    hHb (hHbs q) hJe hJep hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x
    (by positivity : 0 < δ / 7), hJ, eventually_forall_abs_deriv_slowCutoff_le hδ,
    eventually_ge_atTop 4, eventually_contDiffOn_preglueComposition hq hrq hr (n := 1)
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHbs q).of_le one_le_two) hx) hxp
      hu hu'] with R hN hJR hd hR hw
  have hR0 : 0 < R := by linarith
  have hW := isWeight_movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]
  have hmeas := aestronglyMeasurable_floerConformalJetCoeff_plumbedPerturbation ω hq hrq hr hab
    hHa hHb hHas hHbs (by linarith) hJR hw
  have hae := ae_areaMeasure_mem (ρ := movingEndsWeight
    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) hW.isOpen.measurableSet
  have h7 (y : V × V × V) : (6 + 1) * (δ / 7) * ‖y‖ = δ * ‖y‖ := by ring
  refine hpatch hW (U₁ := fun _ ↦ thricePuncturedSphereReal)
    (ρ₁ := fun _ ↦ cylindricalWeight) (fun _ ↦ isWeight_cylindricalWeight)
    (a := ![1, (q.plumbingFactor (2 * R)).re]) (c := ![0, Complex.equivRealProdCLM q.endCenter])
    (β := ![fun z ↦ slowCutoff R (2 * R - (positiveEndCoord q z).1),
      fun z ↦ slowCutoff R (positiveEndCoord q z).1])
    (A := ![{z | (positiveEndCoord q z).1 < R}, {z | R ≤ (positiveEndCoord q z).1}])
    (Fin.forall_fin_two.2 ⟨isPatch_receiving hq hrq hr hR0 hd, isPatch_inserted hq hrq hr hR0 hd⟩)
    (fun z _ ↦ existsUnique_mem_cons_lt_le q R z) hmeas (M₁ := ![_, _])
    (Fin.forall_fin_two.2 ⟨MemLp.mono_ac_top hM hac, MemLp.mono_ac_top hM' hac⟩)
    (Fin.forall_fin_two.2 ⟨hB.mono fun z hz ↦ hz.trans (le_max_left _ _),
      hB'.mono fun z hz ↦ hz.trans (le_max_right _ _)⟩)
    (Fin.forall_fin_two.2 ⟨hae.mono fun z hz hzβ y ↦ ?_, hae.mono fun z hz hzβ y ↦ ?_⟩)
    (Q := fun i ↦ ![Qu, Qu'] i) (Fin.forall_fin_two.2 ⟨hQu, hQu'⟩)
    (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩)
  · have h := fst_positiveEndCoord_le_of_mem_tsupport hR0 (ne_endCenter_of_forall_ne hz) hzβ
    rw [← h7]
    exact norm_floerConformalJetCoeff_receiving_sub_le ω hq hrq hr hab hR0 hd (hJb R) hz hzβ
      (by linarith) ((hN z (ne_endCenter_of_forall_ne hz)).1 h) y
  · have h := le_fst_positiveEndCoord_of_mem_tsupport hR0 (ne_endCenter_of_forall_ne hz) hzβ
    rw [← h7]
    exact norm_floerConformalJetCoeff_inserted_sub_le ω hq hrq hr hab hHa hHb hHas hHbs hR hd
      (hJb R) (hJa R) hu' hz hzβ ((hN z (ne_endCenter_of_forall_ne hz)).2 h) y

end SymplecticForm

end TauCeti
