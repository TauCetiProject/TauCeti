/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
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

The proof cuts `ξ` off: each `χ_n ξ` is a test section, and its orthonormal jet is the coefficient
field of `χ_n` (`TauCeti.ConformalSobolev.cutoffCoeff`) applied to the orthonormal jet of `ξ`:
`χ_n` times the jet of `ξ` plus the terms `ρ^(-1/2) ∂χ_n ξ`. So the jets of the `χ_n ξ` are bounded
by `3 max(1, B)` times the norm of that of `ξ`, and at every point of `U` they eventually agree with
it. By dominated convergence they converge to it in `Lᵖ`, and `W^{1,p}_0(U, V)` is closed. The
convergence does not use that the field is the jet of a `C²` map, and is stated for every field in
`Lᵖ` (`TauCeti.ConformalSobolev.toLp_mem_W1p_of_forall_cutoffCoeff`). This is the conformal
counterpart of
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
zero, then their jets are represented by sections that tend to zero in `W^{1,p}_0(U, V)`
(`Filter.Eventually.exists_tendsto_zero_ae_eq_orthonormalJet`). In particular, for every `r > 0`
they are eventually elements of `W^{1,p}_0(U, V)` of norm at most `r`
(`Filter.Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le`), the form of the smallness
hypothesis of the gluing theorems.

## Main results

* `TauCeti.ConformalSobolev.toLp_mem_W1p_of_forall_cutoffCoeff`: on a domain exhausted by cutoffs of
  bounded gradient in the metric, a field in `Lᵖ` lies in `W^{1,p}_0` if its cut-offs do.
* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`: on a domain exhausted by
  cutoffs of bounded gradient in the metric, every `C²` map with an `Lᵖ` orthonormal jet lies in
  `W^{1,p}_0`.
* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_puncturedPlane`: the same on the plane
  minus finitely many points, for a weight whose metric is at least cylindrical near the points and
  near `∞`.
* `Filter.Eventually.exists_tendsto_zero_ae_eq_orthonormalJet`: maps whose orthonormal jets lie in
  `W^{1,p}_0` and tend to zero in `Lᵖ` are represented by sections tending to zero in `W^{1,p}_0`.
* `Filter.Eventually.eventually_exists_ae_eq_orthonormalJet_and_norm_le`: such maps are eventually
  small in `W^{1,p}_0`.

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

/-- **The exhaustion criterion for `W^{1,p}_0`.** Let `ρ` be a weight on the open set `U` and `χ n`
cutoffs of class `C¹` with values in `[0, 1]`, each equal to `1` near every point of `U` for all
large `n`, with gradients in the metric bounded uniformly: `‖dχ_n‖ ≤ B √ρ` on `U`. For
`1 ≤ p < ∞`, a field `f = (ξ, ξ_s, ξ_t)` in `Lᵖ(U, ρ ds dt)` lies in `W^{1,p}_0(U, V)` if all the
cut-off fields do, that is, the coefficient fields `TauCeti.ConformalSobolev.cutoffCoeff` of the
`χ n` applied to `f`. -/
theorem toLp_mem_W1p_of_forall_cutoffCoeff (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {f : ℝ × ℝ → V × V × V} (hfp : MemLp f p (areaMeasure U ρ)) {χ : ℕ → ℝ × ℝ → ℝ}
    (hχ : ∀ n, ContDiff ℝ 1 (χ n)) (hχ01 : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) {B : ℝ}
    (hχB : ∀ n, ∀ z ∈ U, ‖fderiv ℝ (χ n) z‖ ≤ B * √(ρ z))
    (hmem : ∀ n (h : MemLp (fun z ↦ cutoffCoeff V ρ (χ n) z (f z)) p (areaMeasure U ρ)),
      h.toLp _ ∈ W1p V U ρ p) :
    hfp.toLp f ∈ W1p V U ρ p := by
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  set B' := max 1 B
  have hbound (n : ℕ) : ∀ z ∈ U, ‖cutoffCoeff V ρ (χ n) z‖ ≤ 3 * B' :=
    fun z hz ↦ norm_cutoffCoeff_le
      ((abs_le.2 ⟨by linarith [(hχ01 n z).1], (hχ01 n z).2⟩).trans (le_max_left _ _))
      ((hχB n z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  -- The cut-off fields lie in `Lᵖ`, with norms at most `3 max(1, B)` times that of `f`.
  have hm (n : ℕ) : AEStronglyMeasurable (cutoffCoeff V ρ (χ n)) (areaMeasure U ρ) :=
    ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos (hχ n).continuous.continuousOn
      ((hχ n).continuous_fderiv one_ne_zero).continuousOn).aestronglyMeasurable
        hρ.isOpen.measurableSet).mono_ac areaMeasure_absolutelyContinuous
  have hmf (n : ℕ) : AEStronglyMeasurable (fun z ↦ cutoffCoeff V ρ (χ n) z (f z))
      (areaMeasure U ρ) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hm n).prodMk hfp.aestronglyMeasurable)
  have hLp (n : ℕ) : MemLp (fun z ↦ cutoffCoeff V ρ (χ n) z (f z)) p (areaMeasure U ρ) :=
    hfp.of_le_mul (c := 3 * B') (hmf n) (hU.mono fun z hz ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound n z hz) (norm_nonneg _))))
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop) (f := fun n : ℕ ↦ (hLp n).toLp _) ?_
    (Eventually.of_forall fun n ↦ hmem n (hLp n))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt (Eventually.of_forall hmf)
    (hfp.norm.const_mul (3 * B' + 1)) (Eventually.of_forall fun n ↦ hU.mono fun z hz ↦ ?_)
    (hU.mono fun z hz ↦ ?_)).congr fun n ↦
      eLpNorm_congr_ae (((hLp n).coeFn_toLp.sub hfp.coeFn_toLp).symm)
  · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (by positivity), add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound n z hz) (norm_nonneg _))) _)
  -- At every point of `U` the cut-off fields eventually agree with `f`.
  · refine tendsto_const_nhds.congr' ((hχ1 z hz).mono fun n hn ↦ ?_)
    dsimp only
    rw [cutoffCoeff_of_eventuallyEq hn]
    simp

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
  refine toLp_mem_W1p_of_forall_cutoffCoeff hρ hpt hj (fun n ↦ (hχ n).of_le one_le_two) hχ01 hχ1
    (fun n z hz ↦ ((inv_mul_le_iff₀ (Real.sqrt_pos.2 (hρ.pos z hz))).1 (hχB n z hz)).trans_eq
      (mul_comm _ _)) fun n h ↦ ?_
  -- The cut-off field is the orthonormal jet of the test section `χ_n ξ`.
  have hmem : (fun z ↦ χ n z • ξ z) ∈ testSection V U :=
    smul_mem_testSection_of_contDiffOn hρ.isOpen (hχ n) (hχc n) (hχU n) hξ
  have heq : h.toLp _ = jetLp p hρ ⟨_, hmem⟩ := by
    refine Lp.ext (h.coeFn_toLp.trans (EventuallyEq.trans ?_ (coeFn_jetLp p hρ ⟨_, hmem⟩).symm))
    filter_upwards [ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz
    have hz' := hρ.pos z hz
    rw [orthonormalJet_eq_inv_sqrt_smul_jet hz', orthonormalJet_eq_inv_sqrt_smul_jet hz',
      jet_smul_eq_cutoffCoeff ((hχ n).differentiable two_ne_zero z)
        ((hξ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt two_ne_zero) hz', map_smul]
  rw [heq]
  exact jetLp_mem_W1p p hρ _

/-- **Maps whose orthonormal jets tend to zero in `Lᵖ` represent sections tending to zero in
`W^{1,p}_0`.** Let `f k` be maps such that, eventually, the orthonormal jet of `f k` for the weight
`ρ` has its class in `W^{1,p}_0(U, V)` whenever it lies in `Lᵖ(U, ρ ds dt)`, as for `C²` maps on a
domain exhausted by cutoffs of bounded gradient when `1 ≤ p < ∞`
(`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`). If the jets eventually lie
in `Lᵖ(U, ρ ds dt)` with `Lᵖ` norms tending to zero, then there are sections
`δ k ∈ W^{1,p}_0(U, V)` tending to zero that eventually represent the orthonormal jet of `f k`. -/
theorem _root_.Filter.Eventually.exists_tendsto_zero_ae_eq_orthonormalJet {ι : Type*}
    {l : Filter ι} {f : ι → ℝ × ℝ → V}
    (hmem : ∀ᶠ k in l, ∀ hk : MemLp (orthonormalJet ρ (f k)) p (areaMeasure U ρ),
      hk.toLp (orthonormalJet ρ (f k)) ∈ W1p V U ρ p)
    (hj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (f k)) p (areaMeasure U ρ))
    (htend : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (f k)) p (areaMeasure U ρ)) l (𝓝 0)) :
    ∃ δ : ι → W1p V U ρ p, Tendsto δ l (𝓝 0) ∧
      ∀ᶠ k in l, (δ k : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
        orthonormalJet ρ (f k) := by
  have h : ∀ᶠ k in l, ∃ δ : W1p V U ρ p,
      (δ : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (f k) := by
    filter_upwards [hmem, hj] with k hmk hk
    exact ⟨⟨hk.toLp _, hmk hk⟩, hk.coeFn_toLp⟩
  obtain ⟨δ, hδ⟩ := skolem.1 h
  refine ⟨δ, tendsto_zero_iff_norm_tendsto_zero.2 ?_, hδ⟩
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' (hδ.mono fun k hk ↦ ?_)
  rw [Function.comp_apply, ← eLpNorm_congr_ae hk, ← Lp.norm_def, Submodule.norm_coe]

/-- **Maps whose orthonormal jets tend to zero in `Lᵖ` are eventually small in `W^{1,p}_0`.** Under
the hypotheses of `Filter.Eventually.exists_tendsto_zero_ae_eq_orthonormalJet`, for every `r > 0`,
eventually the class of the orthonormal jet of `f k` is an element of `W^{1,p}_0(U, V)` of norm at
most `r`. -/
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
  obtain ⟨δ, hδ, hδf⟩ := hmem.exists_tendsto_zero_ae_eq_orthonormalJet hj htend
  filter_upwards [hδf, hδ.norm.eventually_le_const (by simpa using hr)] with k hk hkr
  exact ⟨δ k, hk, hkr⟩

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
