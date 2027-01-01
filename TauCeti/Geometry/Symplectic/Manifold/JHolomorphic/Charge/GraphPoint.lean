/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LipschitzGraph
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LipschitzGraph
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Finite
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Minimal

/-!
# The support of a positive cohomology assignment is a Lipschitz graph near a dense set of points

Let `(Y, J)` be an almost complex four-manifold without boundary, and let `Z ⊆ Y` be a closed set of
locally finite two-dimensional Hausdorff measure carrying a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment`). In Taubes's reconstruction of a pseudoholomorphic curve
from the large-parameter limits of Seiberg–Witten solutions, this is all that is known about the
limit `Z` of the zero sets. This file shows that arbitrarily close to each point of `Z` there are
points of `Z` near which `Z` is the graph of a Lipschitz function of one complex variable.

Let `y ∈ Z`, and let `N` be a neighbourhood of `y`.

1. There is a family of `J`-holomorphic discs near `y` with arbitrary centres and varying
   directions, one of them centred at `y` and missing `Z` on a small circle
   (`TauCeti.exists_isCentredDiscFamily_and_countable`). The discs of the family meet `Z` in finite
   sets, when they miss it near their boundary
   (`TauCeti.PositiveCohomologyAssignment.exists_pos_forall_finite_preimage_of_chart`).
2. Near a disc of the family of minimal charge, centred at a point `y₁ ∈ Z ∩ N`, every disc centred
   on `Z` meets `Z` only at its centre, and every disc meets `Z`
   (`TauCeti.PositiveCohomologyAssignment.exists_forall_eq_zero_and_eventually_exists_mem`).
3. So `Z` is near `y₁` the graph of a Lipschitz function in affine coordinates of the chart at `y`
   (`TauCeti.IsCentredDiscFamily.exists_lipschitzOnWith_eventually_mem_iff`).
4. The change from the chart at `y` to the chart at `y₁` keeps this property, since its derivative
   is complex linear (`HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff`).

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_mem_exists_lipschitzOnWith_eventually_mem_iff`: in
  every neighbourhood of a point of `Z` there is a point `y₁ ∈ Z` near which `Z` is the graph of a
  Lipschitz function, in affine coordinates of the chart at `y₁` which are complex for `J` at `y₁`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Filter Function MeasureTheory Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold NNReal

namespace TauCeti

/-- A countable set of complex numbers misses arbitrarily small circles. -/
private theorem exists_pos_lt_forall_norm_eq_notMem {C : Set ℂ} (hC : C.Countable) {ε : ℝ}
    (hε : 0 < ε) : ∃ R > 0, R < ε ∧ ∀ z : ℂ, ‖z‖ = R → z ∉ C := by
  obtain ⟨R, hR, hRC⟩ := ((hC.image norm).dense_compl ℝ).exists_between hε
  exact ⟨R, hRC.1, hRC.2, fun z hz hzC ↦ hR ⟨z, hzC, hz⟩⟩

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} {y : Y}

namespace PositiveCohomologyAssignment

omit [I.Boundaryless] in
/-- If small `J`-holomorphic discs in the chart at `y`, with derivatives close to one nonzero
complex linear map `L`, meet `Z` in finite sets when they meet it in compact sets, so do the
concentric subdiscs of a `J`-holomorphic disc of radius `ε` with derivative close to `L`. -/
private theorem finite_preimage_of_forall_finite_preimage {r κ : ℝ}
    (H : ∀ (V : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z - extChartAt I y y‖ < r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J.inChart y (V z) (fderiv ℝ V z Complex.I) = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z - L‖ ≤ κ * ‖L‖) →
      ∀ σ : C(𝔻, Y), (∀ z : 𝔻, σ z = (extChartAt I y).symm (V z)) →
        IsCompact (σ ⁻¹' Z) → (σ ⁻¹' Z).Finite) {L : ℂ →L[ℝ] E} (hL : L ≠ 0)
    (hLJ : L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0) {ε : ℝ}
    (hε : ε * (‖L‖ + 1) ≤ r) {v : ℂ → E} (hv : ContDiffOn ℝ 1 v (ball 0 ε))
    (hvCR : ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ v z 1 + J.inChart y (v z) (fderiv ℝ v z Complex.I) = 0)
    (hvr : ∀ z ∈ ball (0 : ℂ) ε, v z ∈ ball (extChartAt I y y) r ∧
      ‖fderiv ℝ v z - L‖ < min 1 (κ * ‖L‖)) {R : ℝ} (hR : 0 < R) (hRε : R < ε) {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, σ z = (extChartAt I y).symm (v (R * z))) (hK : IsCompact (σ ⁻¹' Z)) :
    (σ ⁻¹' Z).Finite := by
  have hRz {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (R : ℂ) * z ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hR.le]
    exact (mul_le_of_le_one_right hR.le hz.le).trans_lt hRε
  have hd (z : ℂ) : fderiv ℝ (fun z ↦ v (R * z)) z = R • fderiv ℝ v (R * z) := by
    simpa only [Complex.real_smul] using fderiv_comp_smul (𝕜 := ℝ) (f := v) (c := R) (x := z)
  have hRn (T : ℂ →L[ℝ] E) : ‖R • T‖ = R * ‖T‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hlt (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) := lt_min_iff.1 (hvr _ (hRz hz)).2
  refine H (fun z ↦ v (R * z)) (R • L) (smul_ne_zero hR.ne' hL) ?_
    (hv.comp (by fun_prop) fun z hz ↦ hRz hz)
    (fun z hz ↦ mem_ball_iff_norm.1 (hvr _ (hRz hz)).1) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) σ hσ hK
  · simp only [smul_apply, map_smul, ← smul_add, hLJ, smul_zero]
  · have hR1 : R * (‖L‖ + 1) ≤ r := le_trans (by gcongr) hε
    rw [hd z, hRn]
    refine le_trans ?_ hR1
    gcongr
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ v (R * z)) L, (hlt z hz).1]
  · rw [hd z]
    simp only [smul_apply, map_smul, ← smul_add]
    rw [hvCR _ (hRz hz), smul_zero]
  · rw [hd z, ← smul_sub, hRn, hRn, mul_left_comm]
    gcongr
    exact (hlt z hz).2.le

/-- In the chart at `y`, there is a family of small `J`-holomorphic discs with varying centres and
directions, which meet `Z` in finite sets when they meet it in compact sets, and one of which passes
through `y` and meets `Z` countably often. -/
private theorem exists_isCentredDiscFamily_forall_finite [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {U : Set Y}
    (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {N : Set E}
    (hN : N ∈ 𝓝 (extChartAt I y y)) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E),
      IsCentredDiscFamily (J.inChart y) V O ε ∧ (extChartAt I y y, ξ) ∈ O ∧
      (∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ N) ∧
      {z ∈ ball (0 : ℂ) ε | (extChartAt I y).symm (V (extChartAt I y y, ξ) z) ∈ Z}.Countable ∧
      ∀ q ∈ O, ∀ R, 0 < R → R < ε → ∀ σ : C(𝔻, Y),
        (∀ z : 𝔻, σ z = (extChartAt I y).symm (V q (R * z))) → IsCompact (σ ⁻¹' Z) →
          (σ ⁻¹' Z).Finite := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set φ := extChartAt I y
  have hφt : φ.target ∈ 𝓝 (φ y) := extChartAt_target_mem_nhds y
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hφt (extChartAt_preimage_mem_nhds hU))
  have hZ' : μH[2] (φ.symm ⁻¹' Z ∩ ball (φ y) r) ≠ ⊤ :=
    ne_top_of_le_ne_top hZ (measure_mono fun x hx ↦ ⟨φ.symm x, ⟨hx.1, (hball hx.2).2⟩,
      φ.right_inv (hball hx.2).1⟩)
  obtain ⟨V, O, ε, ξ, hV, hξ, hcount⟩ := exists_isCentredDiscFamily_and_countable hE
    ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
    (by filter_upwards [hφt] with x hx using J.inChart_inChart y hx) hr hZ'
  obtain ⟨r₁, hr₁, κ, hκ, H⟩ := A.exists_pos_forall_finite_preimage_of_chart hE hZc hU hZ
  set L := fderiv ℝ (V (φ y, ξ)) 0
  have hL : L ≠ 0 := hV.fderiv_ne_zero _ hξ
  have hLJ : L 1 + J.inChart y (φ y) (L Complex.I) = 0 := by
    have h := hV.cauchyRiemann _ hξ 0 (mem_ball_self hV.pos)
    rwa [hV.apply_zero _ hξ] at h
  obtain ⟨O', -, ε', hε', hε'r, hξ', hV', hsub⟩ := hV.exists_forall_mem_and_norm_fderiv_sub_lt
    hξ (inter_mem hN (ball_mem_nhds _ hr₁)) (κ := min 1 (κ * ‖L‖)) (δ := r₁ / (‖L‖ + 1))
    (by positivity) (by positivity)
  refine ⟨V, O', ε', ξ, hV', hξ', fun q hq z hz ↦ (hsub q hq z hz).1.1,
    hcount.mono fun z hz ↦ And.intro (ball_subset_ball hε' hz.1) hz.2,
    fun q hq R hR hRε σ hσ hK ↦ ?_⟩
  exact finite_preimage_of_forall_finite_preimage H hL hLJ ((le_div_iff₀ (by positivity)).1 hε'r)
    (hV'.contDiffOn.comp (f := fun z ↦ (q, z)) (by fun_prop) fun z hz ↦ ⟨hq, hz⟩)
    (hV'.cauchyRiemann q hq) (fun z hz ↦ ⟨(hsub q hq z hz).1.2, (hsub q hq z hz).2⟩) hR hRε hσ hK

/-- The derivative of the change from the chart at `y` to the chart at `y₁`, at the point `y₁`, as a
linear isomorphism intertwining the almost complex structure read in the two charts. -/
private theorem exists_hasStrictFDerivAt_chart_transition {y₁ : Y}
    (hy₁ : y₁ ∈ (extChartAt I y).source) :
    ∃ T : E ≃L[ℝ] E, HasStrictFDerivAt (extChartAt I y₁ ∘ (extChartAt I y).symm) (T : E →L[ℝ] E)
        (extChartAt I y y₁) ∧
      ∀ v, J.inChart y₁ (extChartAt I y₁ y₁) (T v) = T (J.inChart y (extChartAt I y y₁) v) := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  have hy₁' : y₁ ∈ (extChartAt I y₁).source := mem_extChartAt_source y₁
  have hmem : extChartAt I y y₁ ∈ ((extChartAt I y).symm ≫ extChartAt I y₁).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨(extChartAt I y).map_source hy₁, by rwa [mem_preimage, (extChartAt I y).left_inv hy₁]⟩
  have hT := fderiv_extChartAt_comp_extChartAt_symm (I := I) y y₁ y₁
  have hC := contDiffWithinAt_ext_coord_change (I := I) (n := 1) y₁ y hmem
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hC
  have hd := (hC.differentiableAt one_ne_zero).hasFDerivAt
  rw [hT] at hd
  refine ⟨.ofContinuousLinearMap (tangentCoordChange I y y₁ y₁) (tangentCoordChange I y₁ y y₁)
    (ContinuousLinearMap.ext (tangentCoordChange_tangentCoordChange hy₁' hy₁))
    (ContinuousLinearMap.ext (tangentCoordChange_tangentCoordChange hy₁ hy₁')),
    hC.hasStrictFDerivAt hd one_ne_zero, fun v ↦ ?_⟩
  have h := congr($((J.eventually_fderiv_extChartAt_comp_extChartAt_symm_comp_inChart
    hy₁ hy₁').self_of_nhds) v)
  rw [hT, comp_apply, (extChartAt I y).left_inv hy₁] at h
  exact h.symm

/-- Being a Lipschitz graph near a point, in affine coordinates which are complex for `J` at this
point, does not depend on the chart: the property passes from the chart at `y` to the preferred
chart at the point. -/
private theorem exists_lipschitzOnWith_eventually_mem_iff_of_chart {x : E}
    (hx : x ∈ (extChartAt I y).target) {P : (ℂ × ℂ) ≃L[ℝ] E}
    (hP : ∀ p, J.inChart y x (P p) = P (Complex.I • p)) {F : ℂ → ℂ} {t : Set ℂ} {L : ℝ≥0}
    (ht : t ∈ 𝓝 0) (hF : LipschitzOnWith L F t) (hF0 : F 0 = 0)
    (hZ : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), (extChartAt I y).symm (x + P p) ∈ Z ↔ p.2 = F p.1) {y₁ : Y}
    (hy₁ : (extChartAt I y).symm x = y₁) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J.inChart y₁ (extChartAt I y₁ y₁) (P p) = P (Complex.I • p)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I y₁).symm (extChartAt I y₁ y₁ + P p) ∈ Z ↔ p.2 = F p.1 := by
  have hy₁s : y₁ ∈ (extChartAt I y).source := hy₁ ▸ (extChartAt I y).map_target hx
  have hxy : extChartAt I y y₁ = x := by rw [← hy₁, (extChartAt I y).right_inv hx]
  obtain ⟨T, hT, hTJ⟩ := exists_hasStrictFDerivAt_chart_transition (J := J) hy₁s
  rw [hxy] at hT hTJ
  set f : ℂ × ℂ → E := fun p ↦ extChartAt I y₁ ((extChartAt I y).symm (x + P p))
  have hf0 : f 0 = extChartAt I y₁ y₁ := by simp only [f, map_zero, add_zero, hy₁]
  have hf : HasStrictFDerivAt f ((P.trans T : (ℂ × ℂ) ≃L[ℝ] E) : ℂ × ℂ →L[ℝ] E) 0 :=
    HasStrictFDerivAt.comp (0 : ℂ × ℂ) (g := extChartAt I y₁ ∘ (extChartAt I y).symm)
      (g' := (T : E →L[ℝ] E)) (f := fun p ↦ x + P p)
      (by simpa only [map_zero, add_zero] using hT) (P.hasStrictFDerivAt.const_add x)
  have hc : Tendsto (fun p ↦ (extChartAt I y).symm (x + P p)) (𝓝 0) (𝓝 y₁) := by
    have h : Tendsto (fun p ↦ x + P p) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact hy₁ ▸ (continuousAt_extChartAt_symm'' hx).tendsto.comp h
  obtain ⟨F', t', L', ht', hF', hF0', h⟩ := hf.exists_lipschitzOnWith_eventually_mem_iff ht hF hF0
    (S := (extChartAt I y₁).symm ⁻¹' Z) (by
      filter_upwards [hZ, hc (extChartAt_source_mem_nhds (I := I) y₁)] with p hp hps
      rw [mem_preimage, (extChartAt I y₁).left_inv hps, hp])
  refine ⟨P.trans T, F', t', L', fun p ↦ ?_, ht', hF', hF0', by rwa [hf0] at h⟩
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, hTJ, hP]

/-- **The support of a positive cohomology assignment is a Lipschitz graph near points close to
every point.** Let `(Y, J)` be an almost complex four-manifold without boundary, let the closed set
`Z ⊆ Y` carry a positive cohomology assignment, and let `y ∈ Z` be a point near which `Z` has finite
two-dimensional Hausdorff measure, in a chart. Then every neighbourhood `N` of `y` contains a point
`y₁ ∈ Z` near which `Z` is the graph `{b = F a}` of a Lipschitz function `F : ℂ → ℂ`, with
`F 0 = 0`, in affine coordinates `(a, b) ↦ x₁ + P (a, b)` of the chart at `y₁`. Here `x₁` is the
image of `y₁` in the chart, and `P` is complex linear for `J` at `y₁`. -/
theorem exists_mem_exists_lipschitzOnWith_eventually_mem_iff [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hy : y ∈ Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    {N : Set Y} (hN : N ∈ 𝓝 y) :
    ∃ y₁ ∈ Z ∩ N, ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J.inChart y₁ (extChartAt I y₁ y₁) (P p) = P (Complex.I • p)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I y₁).symm (extChartAt I y₁ y₁ + P p) ∈ Z ↔ p.2 = F p.1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  set φ := extChartAt I y
  set N' : Set E := φ.target ∩ φ.symm ⁻¹' interior N
  obtain ⟨V, O, ε, ξ, hV, hξ, hVN, hcount, hfin⟩ :=
    A.exists_isCentredDiscFamily_forall_finite hE.ge hZc hU hZ (N := N') (inter_mem
      (extChartAt_target_mem_nhds y) (extChartAt_preimage_mem_nhds (interior_mem_nhds.2 hN)))
  obtain ⟨R₀, hR₀, hR₀ε, hR₀Z⟩ := exists_pos_lt_forall_norm_eq_notMem hcount hV.pos
  have hVφ (q) (hq : q ∈ O) (z) (hz : z ∈ ball (0 : ℂ) ε) : V q z ∈ φ.target := (hVN q hq z hz).1
  -- A disc `q₁` of the family of minimal charge.
  obtain ⟨q₁, hq₁, hq₁Z, R, hR, -, hiso, hmeet⟩ := A.exists_forall_eq_zero_and_eventually_exists_mem
    (D := fun q z ↦ φ.symm (V q z)) hZc hV.isOpen
    ((continuousOn_extChartAt_symm y).comp hV.contDiffOn.continuousOn fun q hq ↦
      hVφ q.1 hq.1 q.2 hq.2)
    (fun q hq ↦ isPseudoholomorphicOn_iff.2 fun z hz ↦
      (isPseudoholomorphicAt_extChartAt_symm_comp J y
        ((hV.contDiffOn.differentiableOn one_ne_zero).differentiableAt
          ((hV.isOpen.prod isOpen_ball).mem_nhds (show (q, z) ∈ _ from ⟨hq, hz⟩)) |>.comp z
            (f := fun z ↦ (q, z)) (by fun_prop))
        (hVφ q hq z hz) (hV.cauchyRiemann q hq z hz)).isPseudoholomorphicWithinAt)
    hfin hξ (by rw [hV.apply_zero _ hξ, extChartAt_to_inv]; exact hy) hR₀ hR₀ε
    fun z hz hzZ ↦ hR₀Z z hz ⟨mem_ball_zero_iff.2 (hz.trans_lt hR₀ε), hzZ⟩
  have h0 : V q₁ 0 = q₁.1 := hV.apply_zero q₁ hq₁
  have hq₁N : q₁.1 ∈ N' := h0 ▸ hVN q₁ hq₁ 0 (mem_ball_self hV.pos)
  have hq₁Z' : φ.symm q₁.1 ∈ Z := by rwa [← h0]
  -- Near the centre of this disc, `Z` is a Lipschitz graph in the chart at `y`.
  obtain ⟨P, F, t, L, hP, ht, hF, hF0, hFZ⟩ :=
    hV.exists_lipschitzOnWith_eventually_mem_iff hE hq₁ (J.inChart_inChart y hq₁N.1)
      (Z := φ.symm ⁻¹' Z) hq₁Z' hR hiso hmeet
  exact ⟨φ.symm q₁.1, ⟨hq₁Z', interior_subset hq₁N.2⟩,
    exists_lipschitzOnWith_eventually_mem_iff_of_chart hq₁N.1 hP ht hF hF0 hFZ rfl⟩

end PositiveCohomologyAssignment

end TauCeti
