/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.Conformal.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of an exhausted domain

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, the conformal factor of the metric
`ρ (ds² + dt²)`. The Sobolev space `W^{1,p}_0(U, V)` of the metric
(`TauCeti.ConformalSobolev.W1p`) is the closure, in `Lᵖ(U, ρ ds dt)`, of the orthonormal jets
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the compactly supported `C²` test sections. A map that is
`C²` on `U` with an `Lᵖ` orthonormal jet need not be compactly supported in `U`, so it is not a test
section; this file shows that it nevertheless lies in `W^{1,p}_0(U, V)` whenever `U` is exhausted
by cutoffs of bounded gradient in the metric, as surfaces with cylindrical ends are.

Suppose `χ n` are `C²` cutoffs with values in `[0, 1]`, compactly supported in `U`, each equal to
`1` near every point of `U` for all large `n`, whose gradients in the metric are bounded uniformly:
`ρ^(-1/2) ‖dχ_n‖ ≤ B` on `U`. Then for `1 ≤ p < ∞` and every map `ξ` that is `C²` on `U` with
orthonormal jet in `Lᵖ(U, ρ ds dt)`, the class of that jet lies in `W^{1,p}_0(U, V)`
(`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).

The proof cuts `ξ` off: each `χ_n ξ` is a test section, and its orthonormal jet differs from that
of `ξ` by the coefficient field of `χ_n - 1` (`TauCeti.ConformalSobolev.cutoffCoeff`) applied to
the orthonormal jet of `ξ`: `(χ_n - 1)` times the jet of `ξ` plus the terms `ρ^(-1/2) ∂χ_n ξ`.
So the jets of the `χ_n ξ` differ from that of `ξ` by at most `3 max(1, B)` times its norm, and at
every point of `U` they eventually agree with it. By dominated convergence they converge to it in
`Lᵖ`, and `W^{1,p}_0(U, V)` is closed. This is the conformal counterpart of
`TauCeti.CylinderSobolev.toLp_jet_mem_W1p` on the cylinder, where the cutoffs depend on `s` alone.

On the plane minus finitely many points `c i`, with a weight satisfying `ρ^(-1/2) ≤ 1 + |w|` and
`ρ^(-1/2) ≤ |w - c i|`, such cutoffs exist: the cutoffs of
`TauCeti.exists_cutoff_puncturedPlaneHeight`, equal to `1` where the height
`|w| + ∑ i 2 / |w - c i|` is small, composed with the smooth transition `Real.smoothTransition`,
which places their values in `[0, 1]` and multiplies their gradients by at most a constant. So
the membership holds there
(`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_puncturedPlane`), for instance on the
pair of pants and on the spheres with moving input ends with their cylindrical weights.

Consequently, if maps `f k` have orthonormal jets in `W^{1,p}_0(U, V)` whose `Lᵖ` norms tend to
zero, then for every `r > 0` their jets are eventually elements of `W^{1,p}_0(U, V)` of norm at most
`r` (`Filter.Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le`), the form of the
smallness hypothesis of the gluing theorems.

## Main results

* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`: on a domain exhausted by
  cutoffs of bounded gradient in the metric, every `C²` map with an `Lᵖ` orthonormal jet lies in
  `W^{1,p}_0`.
* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_puncturedPlane`: the same on the plane
  minus finitely many points, for a weight whose metric is at least cylindrical near the points and
  near `∞`.
* `Filter.Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le`: maps whose
  orthonormal jets lie in `W^{1,p}_0` and tend to zero in `Lᵖ` are eventually small in `W^{1,p}_0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At a point where `ρ > 0`, the orthonormal jet of `χ ξ` differs from that of `ξ` by the
coefficient field of `χ - 1` applied to the orthonormal jet of `ξ`, so by at most `3 max(1, B)`
times its norm, when `0 ≤ χ ≤ 1` and `ρ^(-1/2) ‖dχ‖ ≤ B` there. -/
private theorem norm_orthonormalJet_smul_sub_le {χ : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hχd : DifferentiableAt ℝ χ z) (hξd : DifferentiableAt ℝ ξ z) (hρ : 0 < ρ z)
    (hχ01 : χ z ∈ Icc (0 : ℝ) 1) {B : ℝ} (hB : (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ B) :
    ‖orthonormalJet ρ (fun w ↦ χ w • ξ w) z - orthonormalJet ρ ξ z‖ ≤
      3 * max 1 B * ‖orthonormalJet ρ ξ z‖ := by
  have hs := Real.sqrt_pos.2 hρ
  have heq : orthonormalJet ρ (fun w ↦ χ w • ξ w) z - orthonormalJet ρ ξ z =
      cutoffCoeff V ρ (fun w ↦ χ w - 1) z (orthonormalJet ρ ξ z) := by
    rw [orthonormalJet_eq_inv_sqrt_smul_jet hρ, orthonormalJet_eq_inv_sqrt_smul_jet hρ,
      jet_smul_eq_cutoffCoeff hχd hξd hρ, ← map_smul, cutoffCoeff_apply, cutoffCoeff_apply,
      fderiv_sub_const]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sub, Prod.snd_sub, sub_smul,
      one_smul] <;> abel
  rw [heq]
  refine ((cutoffCoeff V ρ _ z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_cutoffCoeff_le ?_ ?_) (norm_nonneg _))
  · exact (abs_sub_le_iff.2 ⟨by linarith [hχ01.2], by linarith [hχ01.1]⟩).trans (le_max_left _ _)
  · rw [fderiv_sub_const, mul_comm]
    exact ((inv_mul_le_iff₀ hs).1 hB).trans (by gcongr; exact le_max_right _ _)

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of an exhausted domain.** Let `ρ` be a
weight on the open set `U` and `χ n` cutoffs of class `C²` with values in `[0, 1]`, compactly
supported in `U`, each equal to `1` near every point of `U` for all large `n`, with gradients in
the metric bounded uniformly: `ρ^(-1/2) ‖dχ_n‖ ≤ B` on `U`. For `1 ≤ p < ∞`, if a map `ξ` is `C²` on
`U` and its orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in `Lᵖ(U, ρ ds dt)`, then the
class of that jet lies in `W^{1,p}_0(U, V)`, although `ξ` need not be compactly supported in `U`. -/
theorem toLp_orthonormalJet_mem_W1p_of_exhaustion (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {χ : ℕ → ℝ × ℝ → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχU : ∀ n, tsupport (χ n) ⊆ U) (hχ01 : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) {B : ℝ}
    (hχB : ∀ n, ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖ ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ U) (hj : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ)) :
    hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ p := by
  have hmem (n : ℕ) : (fun z ↦ χ n z • ξ z) ∈ testSection V U :=
    smul_mem_testSection_of_contDiffOn hρ.isOpen (hχ n) (hχc n) (hχU n) hξ
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop)
    (f := fun n : ℕ ↦ jetLp p hρ ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n ↦ jetLp_mem_W1p p hρ _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have hB0 : 0 ≤ 3 * max 1 B := by positivity
  -- The jets of the cut-off maps differ from that of `ξ` by at most `3 max(1, B)` times its norm.
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
    (Eventually.of_forall fun n ↦ (memLp_orthonormalJet hρ (hmem n) p).aestronglyMeasurable)
    (hj.norm.const_mul (3 * max 1 B)) (Eventually.of_forall fun n ↦ ?_) ?_).congr fun n ↦
      eLpNorm_congr_ae (((coeFn_jetLp p hρ ⟨_, hmem n⟩).sub hj.coeFn_toLp).symm)
  · filter_upwards [hU] with z hz
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (mul_nonneg hB0 (norm_nonneg _))]
    exact norm_orthonormalJet_smul_sub_le ((hχ n).differentiable (by norm_num) z)
      ((hξ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt (by norm_num)) (hρ.pos z hz)
      (hχ01 n z) (hχB n z hz)
  -- At every point of `U` the cut-off maps eventually agree with `ξ` nearby.
  · filter_upwards [hU] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ1 z hz] with n hn
    have h : (fun w ↦ χ n w • ξ w) =ᶠ[𝓝 z] ξ := by
      filter_upwards [hn] with w hw
      rw [hw, one_smul]
    simp only [orthonormalJet_apply, h.fderiv_eq, h.eq_of_nhds]

/-- **Maps whose orthonormal jets tend to zero in `Lᵖ` are eventually small in `W^{1,p}_0`.** Let
`f k` be maps such that, eventually, the orthonormal jet of `f k` for the weight `ρ` has its class
in `W^{1,p}_0(U, V)` whenever it lies in `Lᵖ(U, ρ ds dt)`, as for `C²` maps on a domain exhausted by
cutoffs of bounded gradient when `1 ≤ p < ∞`
(`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`). If the jets eventually lie
in `Lᵖ(U, ρ ds dt)` with `Lᵖ` norms tending to zero, then for every `r > 0`, eventually the class of
the orthonormal jet of `f k` is an element of `W^{1,p}_0(U, V)` of norm at most `r`. -/
theorem _root_.Filter.Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le {ι : Type*}
    {l : Filter ι} {f : ι → ℝ × ℝ → V}
    (hmem : ∀ᶠ k in l, ∀ hk : MemLp (orthonormalJet ρ (f k)) p (areaMeasure U ρ),
      hk.toLp (orthonormalJet ρ (f k)) ∈ W1p V U ρ p)
    (hj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (f k)) p (areaMeasure U ρ))
    (htend : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (f k)) p (areaMeasure U ρ)) l (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ x : W1p V U ρ p,
      (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (f k) ∧
        ‖x‖ ≤ r := by
  filter_upwards [hmem, hj, htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hr))]
    with k hmk hk hkr
  refine ⟨⟨hk.toLp _, hmk hk⟩, hk.coeFn_toLp, ?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hr.le hkr.le

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the plane minus finitely many
points.** Let `U` be the plane minus finitely many points `c i`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, and `ρ` a weight on `U` with `ρ^(-1/2) ≤ 1 + |w|` everywhere and
`ρ^(-1/2) ≤ |w - c i|` away from `c i`, so that the metric `ρ |dw|²` is at least that of a cylinder
near every `c i` and near `∞`. For `1 ≤ p < ∞`, if a map `ξ` is `C²` on `U` and its orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in `Lᵖ(U, ρ ds dt)`, then the class of that jet lies in
`W^{1,p}_0(U, V)`. -/
theorem toLp_orthonormalJet_mem_W1p_of_puncturedPlane {ι : Type*} [Finite ι] {c : ι → ℂ}
    (hρw : IsWeight {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ρ)
    (hρ : ∀ z, (√(ρ z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖)
    (hρc : ∀ z i, Complex.equivRealProdCLM.symm z ≠ c i →
      (√(ρ z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖)
    (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hj : MemLp (orthonormalJet ρ ξ) p
      (areaMeasure {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ρ)) :
    hj.toLp (orthonormalJet ρ ξ) ∈
      W1p V {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ρ p := by
  classical
  have := Fintype.ofFinite ι
  -- The cutoffs of the plane minus the distinct points of the image of `c`.
  set s := Finset.univ.image c
  set c' : s → ℂ := Subtype.val
  have hU : {z : ℝ × ℝ | ∀ j : s, Complex.equivRealProdCLM.symm z ≠ c' j} =
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
    ext z
    simp [c', s]
  obtain ⟨M, hM⟩ := TauCeti.exists_cutoff_puncturedPlaneHeight (c := c') Subtype.val_injective hρ
    fun z ⟨w, hw⟩ hz ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hρc z i hz
  rw [hU] at hM
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  choose χ hχs hχc hχU hχ1 hχd using fun n : ℕ ↦ hN (n + N) le_add_self
  -- Composed with the smooth transition, they take values in `[0, 1]`.
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hheight := continuousOn_puncturedPlaneHeight c'
  rw [hU] at hheight
  refine toLp_orthonormalJet_mem_W1p_of_exhaustion hρw hpt
    (χ := fun n ↦ Real.smoothTransition ∘ χ n) (B := L * max M 0)
    (fun n ↦ Real.smoothTransition.contDiff.comp ((hχs n).of_le (by simp)))
    (fun n ↦ (hχc n).comp_left Real.smoothTransition.zero)
    (fun n ↦ (tsupport_comp_subset Real.smoothTransition.zero _).trans (hχU n))
    (fun n z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun z hz ↦ ?_) (fun n z hz ↦ ?_) hξ hj
  · -- Near a point of `U`, the cutoffs are eventually `1`, since the height is continuous there.
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (puncturedPlaneHeight c' z)] with n hn
    have hopen := hheight.isOpen_inter_preimage hρw.isOpen isOpen_Iio
      (t := Iio ((n + N : ℕ) : ℝ))
    refine eventuallyEq_of_mem (hopen.mem_nhds ⟨hz, ?_⟩) fun w hw ↦ ?_
    · exact mem_Iio.2 (hn.trans_le (by exact_mod_cast Nat.le_add_right n N))
    · simp only [Function.comp_apply, hχ1 n w hw.1 hw.2,
        Real.smoothTransition.one_of_one_le le_rfl]
  · -- The chain rule bounds the gradient by `L` times that of the cutoff.
    have hd := (((hχs n).differentiable (by simp)) z).hasFDerivAt.smoothTransition
    calc (√(ρ z))⁻¹ * ‖fderiv ℝ (Real.smoothTransition ∘ χ n) z‖ =
          ‖deriv Real.smoothTransition (χ n z)‖ * ((√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖) := by
          rw [Function.comp_def, hd.fderiv, norm_smul]
          ring
      _ ≤ L * max M 0 := mul_le_mul (hL _) ((hχd n z hz).trans
          (indicator_apply_le' (fun _ ↦ le_max_left _ _) fun _ ↦ le_max_right _ _))
          (by positivity) hL0

end TauCeti.ConformalSobolev
