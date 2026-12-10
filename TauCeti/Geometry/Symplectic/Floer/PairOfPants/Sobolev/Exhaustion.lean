/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the pair of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, with its cylindrical
metric `ρ (ds² + dt²)` for the cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight`, the
smooth cutoffs `χ_T = TauCeti.Floer.truncationCutoff T`, which truncate the three ends at height
`T`, exhaust `S` with derivatives bounded in the metric, uniformly in `T`. The signed longitudinal
coordinate `±s_q` of an end is `∓ log ‖w - c_q‖ / (2π)` up to a constant, for the center `c_q` of
the end, so its derivative has length at most `1 / (π ‖w - c_q‖)`, and `‖w - c_q‖⁻² ≤ ρ`: in the
metric it has length at most `1 / π`
(`TauCeti.Floer.norm_fderiv_fst_positiveEndCoord_le`). For `T > 0` a point lies beyond the height
`T` on at most one end, near which `χ_T` is `1 - β(±s_q - T)` for the smooth transition function
`β`; elsewhere `χ_T` has a local maximum `1`. So `‖dχ_T‖ ≤ L √ρ / π` for any bound `L` of `β'`
(`TauCeti.Floer.norm_fderiv_truncationCutoff_le`), and `χ_T = 1` near each point of `S` for all
large `T` (`TauCeti.Floer.eventually_truncationCutoff_eventuallyEq_one`).

Consequently a map that is `C²` on `S` and whose orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in `Lᵖ(S, ρ ds dt)`, `1 ≤ p < ∞`, defines an element of
`W^{1,p}_0(S)` (`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cylindricalWeight`), although it need not
vanish near the punctures: the difference of two maps with the same asymptotic orbits, such as a
Floer pair of pants and a pre-glued map near it, is of this kind.

## Main results

* `TauCeti.Floer.norm_fderiv_fst_positiveEndCoord_le`: the derivative of the signed longitudinal
  coordinate of an end is bounded in the cylindrical metric.
* `TauCeti.Floer.norm_fderiv_truncationCutoff_le`: the truncation cutoffs have derivatives bounded
  in the cylindrical metric, uniformly in the height.
* `TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cylindricalWeight`: the class of an `Lᵖ` orthonormal
  jet of a map that is `C²` on `S` lies in `W^{1,p}_0(S)`.
* `TauCeti.Floer.exists_tendsto_norm_and_eventually_ae_eq_orthonormalJet`: maps whose orthonormal
  jets tend to zero in `Lᵖ` give elements of `W^{1,p}_0(S)` whose norms tend to zero.
-/

public section

open Set Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere Puncture Real
open scoped ENNReal

namespace TauCeti.Floer

/-- **The longitudinal coordinate of an end in the cylindrical metric.** At a point `z` of `S`,
the derivative of the signed longitudinal coordinate `±s_q` of the end `q` has norm at most
`√ρ(z) / π` for the cylindrical weight `ρ`: in the cylindrical metric it has length at most
`1 / π`. -/
theorem norm_fderiv_fst_positiveEndCoord_le (q : Puncture) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ‖fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z‖ ≤ √(cylindricalWeight z) / π := by
  set E : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  set v := Complex.equivRealProdCLM.symm z - q.endCenter
  have hb : q.endScale ≠ 0 := by cases q <;> norm_num
  have hv : v ≠ 0 := sub_ne_zero.2 (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- Near `z`, `±s_q = -(±1 / (4π)) (log ‖w - c_q‖² - log ‖b_q‖²)`.
  have hfun : (fun w ↦ (positiveEndCoord q w).1) =ᶠ[𝓝 z] fun w ↦
      -(q.endSign / (4 * π)) * (Real.log (‖Complex.equivRealProdCLM.symm w - q.endCenter‖ ^ 2) -
        Real.log (‖q.endScale‖ ^ 2)) := by
    filter_upwards [((Complex.equivRealProdCLM.symm.continuous.sub
      continuous_const).continuousAt (x := z)).eventually_ne hv] with w hw
    have hw' : Complex.equivRealProdCLM.symm w - q.endCenter ≠ 0 := hw
    rw [fst_positiveEndCoord, re_endCoord, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hw') (norm_ne_zero_iff.2 hb), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hd := ((((Complex.equivRealProdCLM.symm.hasFDerivAt (x := z)).sub_const
    q.endCenter).norm_sq.log (pow_ne_zero 2 hv0.ne')).sub_const
      (Real.log (‖q.endScale‖ ^ 2))).const_mul (-(q.endSign / (4 * π)))
  rw [hfun.fderiv_eq, hd.fderiv]
  have hE : ‖E‖ ≤ 2 := E.opNorm_le_bound zero_le_two norm_equivRealProdCLM_symm_le_two_mul
  have hsign : |q.endSign| = 1 := by cases q <;> simp
  -- The derivative has norm at most `1 / (π ‖w - c_q‖)`.
  have hle : ‖(-(q.endSign / (4 * π))) • ((‖v‖ ^ 2)⁻¹ •
      ((2 : ℕ) • (innerSL ℝ v).comp E))‖ ≤ 1 / (π * ‖v‖) := by
    have h2 : ‖(innerSL ℝ v).comp E + (innerSL ℝ v).comp E‖ ≤ 2 * (‖v‖ * 2) := by
      have h1 : ‖(innerSL ℝ v).comp E‖ ≤ ‖v‖ * 2 :=
        ((innerSL ℝ v).opNorm_comp_le E).trans
          (by rw [innerSL_apply_norm]; exact mul_le_mul_of_nonneg_left hE hv0.le)
      exact (norm_add_le _ _).trans (by linarith)
    rw [two_nsmul, norm_smul, norm_smul, norm_neg, norm_div, Real.norm_eq_abs, hsign,
      norm_of_nonneg (by positivity), norm_inv, norm_of_nonneg (by positivity)]
    calc 1 / (4 * π) * ((‖v‖ ^ 2)⁻¹ * ‖(innerSL ℝ v).comp E + (innerSL ℝ v).comp E‖)
        ≤ 1 / (4 * π) * ((‖v‖ ^ 2)⁻¹ * (2 * (‖v‖ * 2))) := by gcongr
      _ = 1 / (π * ‖v‖) := by field_simp; ring
  refine hle.trans ?_
  -- And `‖w - c_q‖⁻² ≤ ρ(z)`.
  have hρ : (‖v‖ ^ 2)⁻¹ ≤ cylindricalWeight z := inv_norm_sub_endCenter_sq_le_cylindricalWeight q z
  have hsq : 1 / ‖v‖ ≤ √(cylindricalWeight z) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ‖v‖), one_div, inv_pow]
    exact Real.sqrt_le_sqrt hρ
  calc 1 / (π * ‖v‖) = 1 / ‖v‖ / π := by rw [div_div, mul_comm]
    _ ≤ √(cylindricalWeight z) / π := by gcongr

/-- Near a point beyond the height `T > 0` of the end `q`, the truncation cutoff is the factor of
that end: the point lies beyond the height `0` on no other end. -/
private theorem truncationCutoff_eventuallyEq_truncationCutoffFactor {T : ℝ} (hT : 0 < T)
    {q : Puncture} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hq : T < (positiveEndCoord q z).1) :
    truncationCutoff T =ᶠ[𝓝 z] truncationCutoffFactor q T := by
  have hother : ∀ᶠ y in 𝓝 z, ∀ r, r ≠ q → truncationCutoffFactor r T y = 1 := by
    refine eventually_all.2 fun r ↦ ?_
    by_cases hr : r = q
    · exact Eventually.of_forall fun _ h ↦ absurd hr h
    · filter_upwards [truncationCutoffFactor_eventuallyEq_one
        (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
        ((fst_positiveEndCoord_nonpos_of_ne (Ne.symm hr) (hT.trans hq)).trans_lt hT)]
        with y hy _
      exact hy
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz, hother] with y hy hy'
  rw [truncationCutoff_eq_prod hy, Finset.prod_eq_single q (fun r _ hr ↦ hy' r hr)
    (fun h ↦ absurd (Finset.mem_univ q) h)]

/-- **The truncation cutoffs in the cylindrical metric.** If `L` bounds the derivative of the smooth
transition function, then for every height `T > 0` the derivative of the truncation cutoff `χ_T` at
a point `z` of `S` has norm at most `L √ρ(z) / π` for the cylindrical weight `ρ`. -/
theorem norm_fderiv_truncationCutoff_le {L : ℝ} (hL : ∀ τ, ‖deriv smoothTransition τ‖ ≤ L)
    {T : ℝ} (hT : 0 < T) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ‖fderiv ℝ (truncationCutoff T) z‖ ≤ L / π * √(cylindricalWeight z) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  by_cases h : ∃ q, T < (positiveEndCoord q z).1
  · -- Beyond the height `T` of an end, `χ_T` is `1 - β(±s_q - T)`.
    obtain ⟨q, hq⟩ := h
    have hd := (HasFDerivAt.smoothTransition (((contDiffAt_fst_positiveEndCoord_of_mem q hz
      (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.sub_const T)).const_sub 1
    rw [(truncationCutoff_eventuallyEq_truncationCutoffFactor hT hz hq).fderiv_eq,
      show truncationCutoffFactor q T = fun y ↦ 1 - smoothTransition ((positiveEndCoord q y).1 - T)
        from funext (truncationCutoffFactor_apply q T), hd.fderiv, norm_neg, norm_smul]
    calc ‖deriv smoothTransition ((positiveEndCoord q z).1 - T)‖ *
          ‖fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z‖
        ≤ L * (√(cylindricalWeight z) / π) :=
          mul_le_mul (hL _) (norm_fderiv_fst_positiveEndCoord_le q hz) (norm_nonneg _) hL0
      _ = L / π * √(cylindricalWeight z) := by ring
  · -- Up to the height `T` on every end, `χ_T` has a local maximum `1`.
    simp only [not_exists, not_lt] at h
    have hmax : IsLocalMax (truncationCutoff T) z :=
      Eventually.of_forall fun y ↦ (truncationCutoff_mem_Icc T y).2.trans_eq
        (truncationCutoff_eq_one_of_forall_le hz h).symm
    rw [hmax.fderiv_eq_zero, norm_zero]
    positivity

/-- **The truncation cutoffs exhaust `S`.** Near each point of `S`, the truncation cutoff `χ_T` is
`1` for all large heights `T`. -/
theorem eventually_truncationCutoff_eventuallyEq_one {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ∀ᶠ T in atTop, truncationCutoff T =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [eventually_all.2 fun q ↦ eventually_gt_atTop (positiveEndCoord q z).1]
    with T hT
  have hz' := mem_thricePuncturedSphereReal_iff.1 hz
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz, eventually_all.2 fun q ↦
    truncationCutoffFactor_eventuallyEq_one (ne_endCenter hz' q) (hT q)] with y hy hy'
  rw [truncationCutoff_eq_prod hy]
  exact Finset.prod_eq_one fun q _ ↦ hy' q

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the pair of pants.** Let `1 ≤ p < ∞`.
If `ξ` is `C²` on `S` and its orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the
cylindrical weight `ρ` lies in `Lᵖ(S, ρ ds dt)`, then the class of that jet lies in
`W^{1,p}_0(S, V)` of the cylindrical metric, although `ξ` need not vanish near the punctures. -/
theorem toLp_orthonormalJet_mem_W1p_cylindricalWeight {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 2 ξ thricePuncturedSphereReal)
    (hj : MemLp (ConformalSobolev.orthonormalJet cylindricalWeight ξ) p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) :
    hj.toLp (ConformalSobolev.orthonormalJet cylindricalWeight ξ) ∈
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p := by
  obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
  exact ConformalSobolev.toLp_orthonormalJet_mem_W1p isWeight_cylindricalWeight hpt
    (β := fun n ↦ truncationCutoff (n + 1)) (fun n ↦ contDiff_truncationCutoff _)
    (fun n ↦ hasCompactSupport_truncationCutoff _)
    (fun n _ hz ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff hz)
    (fun n z ↦ truncationCutoff_mem_Icc _ z)
    (fun n z hz ↦ norm_fderiv_truncationCutoff_le hL (by positivity) hz)
    (fun z hz ↦ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
      (eventually_truncationCutoff_eventuallyEq_one hz)) hξ hj

/-- **Maps whose orthonormal jets tend to zero are small in `W^{1,p}_0` of the pair of pants.** Let
`1 ≤ p < ∞`, and let `f k` be maps, eventually `C²` on `S`, whose orthonormal jets for the
cylindrical weight eventually lie in `Lᵖ(S, ρ ds dt)`, with `Lᵖ` norms tending to zero. Then there
are elements `ξ_k` of `W^{1,p}_0(S, V)` whose norms tend to zero and which, eventually, are the
classes of the orthonormal jets of the `f k`. -/
theorem exists_tendsto_norm_and_eventually_ae_eq_orthonormalJet {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {f : ι → ℝ × ℝ → V}
    (hf : ∀ᶠ k in l, ContDiffOn ℝ 2 (f k) thricePuncturedSphereReal)
    (hj : ∀ᶠ k in l, MemLp (ConformalSobolev.orthonormalJet cylindricalWeight (f k)) p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hlim : Tendsto (fun k ↦ eLpNorm (ConformalSobolev.orthonormalJet cylindricalWeight (f k)) p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ ξ : ι → ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      Tendsto (fun k ↦ ‖ξ k‖) l (𝓝 0) ∧
      ∀ᶠ k in l, (ξ k : Lp (V × V × V) p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
        =ᵐ[ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight]
        ConformalSobolev.orthonormalJet cylindricalWeight (f k) := by
  classical
  set ξ : ι → ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p := fun k ↦
    if h : ContDiffOn ℝ 2 (f k) thricePuncturedSphereReal ∧
        MemLp (ConformalSobolev.orthonormalJet cylindricalWeight (f k)) p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) then
      ⟨h.2.toLp _, toLp_orthonormalJet_mem_W1p_cylindricalWeight hpt h.1 h.2⟩
    else 0 with hξ
  have hgood := hf.and hj
  -- Eventually `ξ_k` is the class of the jet, whose norm is the `Lᵖ` norm of the jet.
  have hk (k : ι) (hk : ContDiffOn ℝ 2 (f k) thricePuncturedSphereReal ∧
      MemLp (ConformalSobolev.orthonormalJet cylindricalWeight (f k)) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) :
      (ξ k : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) =
        hk.2.toLp _ := by
    simp only [hξ, hk, and_self, ↓reduceDIte]
  refine ⟨ξ, ?_, hgood.mono fun k h ↦ (hk k h).symm ▸ h.2.coeFn_toLp⟩
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at h0
  refine h0.congr' (hgood.mono fun k h ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Submodule.norm_coe (ξ k), hk k h]
  exact (Lp.norm_toLp _ h.2).symm

end TauCeti.Floer
