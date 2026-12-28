/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import Mathlib.Analysis.Convex.Between
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.Simplex
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate

/-!
# An obstruction to bounded commuting projections on interval meshes

On the three cells $[-2,0]$, $[0,h]$, $[h,2]$ the continuous piecewise affine ramp from
zero to one across the middle cell is a Raviart–Thomas field. These ramps converge in
L² as $h$ tends to zero. A uniformly bounded projection fixing the ramps must therefore
send any sufficiently narrow fixed ramp close to the discrete ramp. The inverse estimate
on the two long cells forces the projected field to rise by almost one across the short
cell. Commutation with a uniformly bounded pressure operator would instead force this
difference to tend to zero.

This distinguishes shape regularity from control of adjacent lengths in dimension one
when applying bounded cochain projection results such as Ern and Guermond,
*Finite Elements I*, Theorem 23.12.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set Affine Filter
open scoped ENNReal Topology

namespace TauCeti.SimplicialMesh

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "P" => MvPolynomial (Fin 1) ℝ
local notation "pt" => (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : ℝ → E)

private def intervalCell (a b : ℝ) (hab : a < b) : Simplex ℝ E 1 :=
  ⟨![pt a, pt b], affineIndependent_of_ne ℝ fun e ↦
    hab.ne (congrArg (fun x : E ↦ x 0) e)⟩

private theorem mem_intervalCell {a b : ℝ} {hab : a < b} {x : E} :
    x ∈ (intervalCell a b hab).closedInterior ↔ a ≤ x 0 ∧ x 0 ≤ b := by
  let e := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv.toAffineEquiv
  rw [Simplex.mem_closedInterior_iff_wbtw, ← e.wbtw_map_iff]
  exact wbtw_iff_of_le hab.le

private theorem interior_intervalCell {a b : ℝ} {hab : a < b} {x : E}
    (hx : x ∈ (intervalCell a b hab).interior) : a < x 0 ∧ x 0 < b := by
  let e := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv.toAffineEquiv
  rw [Simplex.mem_interior_iff_sbtw, ← e.sbtw_map_iff] at hx
  have h := (wbtw_iff_of_le hab.le).mp hx.wbtw
  exact ⟨h.1.lt_of_ne hx.left_ne, h.2.lt_of_ne hx.right_ne.symm⟩

private theorem intervalCell_diam {a b : ℝ} (hab : a < b) :
    (intervalCell a b hab).cellDiam = b - a ∧
      (intervalCell a b hab).cellInball = b - a := by
  have hd : dist (pt a) (pt b) = b - a := by
    simp [dist_eq_norm', EuclideanSpace.norm_eq, Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  rw [Simplex.cellInball_def, Simplex.two_mul_inradius_eq_dist, Simplex.cellDiam_def,
    ← Simplex.convexHull_eq_closedInterior, convexHull_diam]
  simp [intervalCell, Matrix.range_cons, Metric.diam_pair, hd, dist_comm (pt b) (pt a)]

private theorem intervalCell_volume {a b : ℝ} (hab : a < b) :
    volume.real (intervalCell a b hab).closedInterior = b - a := by
  have h := (intervalCell a b hab).setIntegral_closedInterior_eq_dist_smul_intervalIntegral
    finrank_euclideanSpace_fin (fun _ ↦ (1 : ℝ))
  simpa [← Simplex.two_mul_inradius_eq_dist, ← Simplex.cellInball_def,
    (intervalCell_diam hab).2] using h

variable {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)

private def threeCells (hh : h ∈ Ioc (0 : ℝ) 1) : Fin 3 → Simplex ℝ E 1 :=
  ![intervalCell (-2) 0 (by norm_num), intervalCell 0 h hh.1,
    intervalCell h 2 (hh.2.trans_lt one_lt_two)]

private abbrev gradedMesh (hh : h ∈ Ioc (0 : ℝ) 1) : SimplicialMesh 1 where
  numCells := 3
  cell := threeCells hh
  disjoint_interior := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj ↦ ?_
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    all_goals
      norm_num [threeCells] at hi hj
      have hpos := hh.1
      have := interior_intervalCell hi
      have := interior_intervalCell hj
      grind
  conforming := by
    intro i j
    apply Subset.antisymm
    · intro x hx
      by_cases he : i = j
      · subst j
        rw [inter_self, Simplex.convexHull_eq_closedInterior]
        exact hx.1
      apply subset_convexHull
      fin_cases i <;> fin_cases j
      all_goals
        norm_num [threeCells, mem_intervalCell] at hx
        have hpos := hh.1
        have heq (t : ℝ) (ht : x 0 = t) : x = pt t := PiLp.ext fun l ↦ by fin_cases l; exact ht
        norm_num [threeCells, intervalCell, Matrix.range_cons]
        grind
    · rw [← Simplex.convexHull_eq_closedInterior, ← Simplex.convexHull_eq_closedInterior]
      exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

include hh

local notation "I" => intervalCell (-2) 2 (by norm_num)

private theorem gradedMesh_domain :
    (gradedMesh hh).domainOpens = (I).cellOpen := by
  have hd : (gradedMesh hh).domain = (I).closedInterior := by
    ext x
    rw [mem_domain, mem_intervalCell]
    simp [gradedMesh, threeCells, Fin.exists_fin_succ, mem_intervalCell]
    grind
  apply TopologicalSpace.Opens.ext
  rw [coe_domainOpens, hd, Simplex.coe_cellOpen]

private def rampField (h : ℝ) : Fin 3 → Fin 1 → P :=
  ![0, xMul (C h⁻¹), fun _ ↦ 1]

private theorem ramp_eval (i : Fin 3) {x : E} (hx : x ∈ (threeCells hh i).closedInterior) :
    polynomialEvalₗ (Fin 1) (rampField h i 0) x = ramp 0 h (x 0) := by
  have hpos := hh.1
  fin_cases i <;> norm_num [threeCells, mem_intervalCell] at hx
  · simp [rampField, ramp_eq_zero hpos.le hx.2]
  · rw [ramp_eq_div hpos (by simpa using hx)]
    simp [rampField, xMul_apply, polynomialEvalₗ_apply, div_eq_mul_inv]
  · rw [ramp_eq_one hpos (by simpa using hx.1)]
    simp [rampField, polynomialEvalₗ_apply]

private theorem ramp_mem (k : ℕ) : rampField h ∈ (gradedMesh hh).rtFamilies k := by
  rw [mem_rtFamilies]
  constructor
  · intro i
    fin_cases i
    · exact zero_mem _
    · exact xMul_mem_raviartThomas_of_totalDegree_le (by simp)
    · exact polyFieldsTotalDegreeLE_le_raviartThomas k (mem_polyFieldsTotalDegreeLE.mpr
        fun _ ↦ by simp [rampField])
  · intro i a j hn x hx
    have hi := ((gradedMesh hh).cell i).closedInterior_faceOpposite_subset_closedInterior a hx
    have hj := ((gradedMesh hh).neighbor_eq_some_iff_closedInterior_subset.mp hn).2 hx
    simp only [normalComp_def, Fin.sum_univ_one, ramp_eval hh i hi, ramp_eval hh j hj]

local notation "μ(" Ω ")" => volume.restrict (Ω : Set E)
local notation "V(" Ω ")" => Lp E 2 μ(Ω)
local notation "W(" Ω ")" => Lp ℝ 2 μ(Ω)
local notation "M" => gradedMesh hh
local notation "D" => domainOpens (gradedMesh hh)
local notation "ev" => polynomialEvalₗ (Fin 1)

private theorem ramp_ae :
    ∀ᵐ x ∂μ(D), (M).brokenPolyFieldToL2 (rampField h) x 0 = ramp 0 h (x 0) := by
  refine (M).ae_restrict_domainOpens_iff.mpr fun i ↦ ?_
  filter_upwards [(M).coeFn_brokenPolyFieldToL2 (rampField h) i,
    ae_restrict_mem ((M).cell i).isClosed_closedInterior.measurableSet] with x hx hxi
  exact (hx 0).trans (ramp_eval hh i hxi)

private theorem exists_ramp (Ω : TopologicalSpace.Opens E) (he : (M).domainOpens = Ω) :
    ∃ u : V(Ω), ∃ g : W(Ω), HasWeakDivergenceOn volume Ω u g ∧
      ∀ᵐ x ∂μ(Ω), u x 0 = ramp 0 h (x 0) := by
  subst Ω
  exact ⟨_, _, (M).hasWeakDivergenceOn_of_mem_rtFamilies (ramp_mem hh 0)
    ((M).coeFn_brokenPolyFieldToL2 _) ((M).coeFn_brokenPolyToLp 2 _), ramp_ae hh⟩

private theorem norm_sub_ramp_le {t : ℝ} (ht : 0 < t) (hle : h ≤ t)
    (u : V(D)) (hu : ∀ᵐ x ∂μ(D), u x 0 = ramp 0 t (x 0)) :
    ‖u - (M).brokenPolyFieldToL2 (rampField h)‖ ≤ √t := by
  let K := intervalCell 0 t ht
  let w := u - (M).brokenPolyFieldToL2 (rampField h)
  have hpos := hh.1
  have hw : ∀ᵐ x ∂μ(D),
      w x 0 = ramp 0 t (x 0) - ramp 0 h (x 0) := by
    filter_upwards [hu, ramp_ae hh, Lp.coeFn_sub u ((M).brokenPolyFieldToL2 (rampField h))]
      with x hx hr he
    simp only [w, he, Pi.sub_apply, PiLp.sub_apply, hx, hr]
  have hvol : volume.real K.closedInterior = t := by
    simpa only [sub_zero] using intervalCell_volume ht
  have hfin := K.isCompact_closedInterior.measure_lt_top (μ := volume)
  rw [Lp.norm_eq_lpNorm_of_ae_eq (Filter.EventuallyEq.rfl : ⇑w =ᵐ[μ(D)] ⇑w)]
  have hμ : μ(D) ≤ volume := Measure.restrict_le_self
  refine (lpNorm_le_of_ae_bound_of_ae_compl_eq_zero (f := ⇑w) (p := 2)
    (lt_of_le_of_lt (hμ K.closedInterior) hfin).ne
    ?_ zero_le_one ?_).trans ?_
  · filter_upwards [hw] with x hx hxK
    refine PiLp.ext fun l ↦ ?_
    fin_cases l
    rw [mem_intervalCell] at hxK
    rcases lt_or_ge (x 0) 0 with hneg | hnonneg
    · simpa [ramp_eq_zero ht.le hneg.le, ramp_eq_zero hpos.le hneg.le] using hx
    · have htx := le_of_not_ge fun he ↦ hxK ⟨hnonneg, he⟩
      simpa [ramp_eq_one ht (by simpa using htx : 0 + t ≤ x 0),
        ramp_eq_one hpos (by simpa using hle.trans htx : 0 + h ≤ x 0)] using hx
  · filter_upwards [hw] with x hx
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, hx, abs_le]
    grind [ramp_nonneg, ramp_le_one]
  · rw [← ENNReal.toReal_rpow, mul_one, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt ((ENNReal.toReal_mono hfin.ne
      (hμ K.closedInterior)).trans_eq hvol)

omit hh in
private theorem exists_outer_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
      (v : Fin 3 → Fin 1 → P), v ∈ (gradedMesh hh).rtFamilies k →
      ∀ i : Fin 3, i ≠ 1 → ∀ x ∈ (threeCells hh i).closedInterior,
      |ev (v i 0) x| ≤ A * ‖(gradedMesh hh).brokenPolyFieldToL2 v‖ := by
  obtain ⟨A, hA, hbound⟩ := exists_abs_apply_le_mul_lpNorm
    (d := 1) (k + 1) (p := 2) (by norm_num) 1
  refine ⟨A, hA, fun {h} hh v hv i hi x hx ↦ ?_⟩
  let K := threeCells hh i
  have hK : 1 ≤ K.cellDiam ∧ K.cellDiam ≤ 1 * K.cellInball := by
    fin_cases i <;> norm_num [K, threeCells, (intervalCell_diam _).1, (intervalCell_diam _).2] <;>
      grind
  have hp := mem_polyFieldsTotalDegreeLE.mp (raviartThomas_le_polyFieldsTotalDegreeLE_succ k
    (((gradedMesh hh).mem_rtFamilies.mp hv).1 i)) 0
  refine (hbound K hK.2 _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).mpr hp) x hx).trans ?_
  let u := (gradedMesh hh).brokenPolyFieldToL2 v
  have he := Lp.coeFn_piLpEquiv_apply (𝕜 := ℝ) u 0
  have hle := (gradedMesh hh).restrict_closedInterior_le i
  have hc := lpNorm_le_norm_of_ae_eq_of_le hle (g := Lp.piLpEquiv 2 ℝ _ _ u 0)
    (f := ev (v i 0)) (by
      filter_upwards [(gradedMesh hh).coeFn_brokenPolyFieldToL2 v i,
        he.filter_mono (ae_mono hle)] with y hy hy'
      exact (hy 0).symm.trans hy'.symm)
  refine mul_le_mul (mul_le_of_le_one_right hA
    (Real.rpow_le_one_of_one_le_of_nonpos hK.1 (by simp))) (hc.trans ?_) lpNorm_nonneg hA
  exact (PiLp.norm_apply_le _ _).trans_eq ((Lp.piLpEquiv 2 ℝ _ _).norm_map u)

private theorem abs_integral_div_le {k : ℕ} {v : Fin 3 → Fin 1 → P}
    (hv : v ∈ (M).rtFamilies k) {A : ℝ}
    (hA : ∀ i : Fin 3, i ≠ 1 → ∀ x ∈ (threeCells hh i).closedInterior, |ev (v i 0) x| ≤ A) :
    |∫ x in (intervalCell 0 h hh.1).closedInterior, ev (polyDivergence (v 1)) x| ≤ 2 * A := by
  let K := intervalCell 0 h hh.1
  let f : E → E := fun x ↦ WithLp.toLp 2 fun l ↦ ev (v 1 l) x
  have hf : ContDiff ℝ 1 f := contDiff_euclidean.mpr fun l ↦
    (v 1 l).contDiff_polynomialEvalₗ
  have he := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner finrank_euclideanSpace_fin
    (fun x _ ↦ hf.contDiffAt (x := x))
  simp only [f, trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner] at he
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (a : Fin 2) :
      |∫ x in (K.faceOpposite a).closedInterior, normalComp (v 1) (K.facetNormal a) x
        ∂μHE[0]| ≤ A := by
    let j : Fin 3 := if a = 0 then 2 else 0
    have hj : j ≠ 1 := by unfold j; split <;> decide
    have hs : (K.faceOpposite a).closedInterior ⊆ (threeCells hh j).closedInterior := by
      rw [Simplex.closedInterior_eq_singleton, singleton_subset_iff,
        Simplex.faceOpposite_point_eq_point_rev]
      fin_cases a <;> norm_num [j, threeCells, mem_intervalCell]
      all_goals simp [K, intervalCell, hh.2.trans one_le_two]
    have hn := ((M).neighbor_eq_some_iff_closedInterior_subset (i := 1) (a := a)).mpr ⟨hj, hs⟩
    have hx := (K.faceOpposite a).point_mem_closedInterior 0
    have hc : EqOn (normalComp (v 1) (K.facetNormal a)) (normalComp (v j) (K.facetNormal a))
        (K.faceOpposite a).closedInterior := ((M).mem_rtFamilies.mp hv).2 1 a j hn
    rw [setIntegral_congr_fun (K.faceOpposite a).isClosed_closedInterior.measurableSet hc]
    have hnorm : |K.facetNormal a 0| = 1 := by
      have hn := K.norm_facetNormal a
      rw [EuclideanSpace.norm_eq] at hn
      simpa [Real.sqrt_sq_eq_abs] using hn
    have ha := hA j hj _ (hs hx)
    simpa [Simplex.faceOpposite_point_eq_point_rev, normalComp_def, abs_mul, hnorm] using ha
  simpa [Fin.sum_univ_two, two_mul] using add_le_add (hb 0) (hb 1)

private theorem abs_integral_middle_le (g : W(D)) :
    |∫ x in (intervalCell 0 h hh.1).closedInterior, g x| ≤ √h * ‖g‖ := by
  let K := intervalCell 0 h hh.1
  let ν := volume.restrict K.closedInterior
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 K.isCompact_closedInterior.measure_lt_top.ne
  have hle : ν ≤ μ(D) := (M).restrict_closedInterior_le 1
  have hg := (Lp.memLp g).mono_measure hle
  have hb := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).integral_norm_mul_norm_le_lpNorm_mul_lpNorm hg
  have hv : ν.real univ = h := by
    simp only [ν, K, measureReal_restrict_apply_univ, intervalCell_volume, sub_zero]
  rw [lpNorm_const' (by norm_num) (by simp), hv, norm_one, one_mul, ENNReal.toReal_ofNat,
    ← one_div, ← Real.sqrt_eq_rpow] at hb
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_one, one_mul] using hb.trans (mul_le_mul_of_nonneg_left
    (lpNorm_le_norm_of_ae_eq_of_le hle (g := g) .rfl) (Real.sqrt_nonneg _))

private theorem integral_div_ramp :
    (∫ x in (intervalCell 0 h hh.1).closedInterior, ev (polyDivergence (rampField h 1)) x) = 1 := by
  have hpos := hh.1
  simp [rampField, polyDivergence_apply, xMul_apply, intervalCell_volume, hpos.ne']

private theorem one_le_of_mem_graph {k : ℕ} {u : V(D)} {g : W(D)}
    (hu : (u, g) ∈ (M).rtDivergenceGraph k) {A : ℝ}
    (hA : ∀ v ∈ (M).rtFamilies k, ∀ i : Fin 3, i ≠ 1 →
      ∀ x ∈ (threeCells hh i).closedInterior,
        |ev (v i 0) x| ≤ A * ‖(M).brokenPolyFieldToL2 v‖) :
    1 ≤ 2 * (A * ‖u - (M).brokenPolyFieldToL2 (rampField h)‖) + √h * ‖g‖ := by
  obtain ⟨v, hv, rfl, hvdiv⟩ := (M).mem_rtDivergenceGraph_iff.mp hu
  have hd := ((M).rtFamilies k).sub_mem hv (ramp_mem hh k)
  -- Estimate the divergence of the difference using its two exterior traces.
  have he := abs_integral_div_le hh hd (hA _ hd)
  have hi (p : P) : IntegrableOn (ev p) (intervalCell 0 h hh.1).closedInterior :=
    (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
      |>.integrableOn_compact (intervalCell 0 h hh.1).isCompact_closedInterior
  have hg : (∫ x in (intervalCell 0 h hh.1).closedInterior, ev (polyDivergence (v 1)) x) =
      ∫ x in (intervalCell 0 h hh.1).closedInterior, g x := by
    rw [← hvdiv]
    exact integral_congr_ae ((M).coeFn_brokenPolyToLp 2 (fun i ↦ polyDivergence (v i)) 1).symm
  rw [Pi.sub_apply, map_sub, map_sub, Pi.sub_def, integral_sub (hi _) (hi _), hg,
    integral_div_ramp hh, map_sub] at he
  linarith only [(abs_le.mp he).1, (le_abs_self _).trans (abs_integral_middle_le hh g)]

private theorem one_le_of_projection {k : ℕ} {A C t : ℝ} (ht : 0 < t) (hle : h ≤ t)
    (hA : 0 ≤ A) (hb : ∀ v ∈ (M).rtFamilies k, ∀ i : Fin 3, i ≠ 1 →
      ∀ x ∈ (threeCells hh i).closedInterior, |ev (v i 0) x| ≤ A * ‖(M).brokenPolyFieldToL2 v‖)
    {Ω : TopologicalSpace.Opens E} (he : D = Ω)
    (u : V(Ω)) (hu : ∀ᵐ x ∂μ(Ω), u x 0 = ramp 0 t (x 0))
    (g : W(Ω)) (hg : HasWeakDivergenceOn volume Ω u g)
    (J : V(D) →L[ℝ] V(D)) (hJ : LinearMap.IsProj ((M).rtFamiliesL2 k) J) (hC : ‖J‖ ≤ C)
    (hdiv : ∀ v : V(D), ∀ q : W(D), HasWeakDivergenceOn volume D v q →
      ∃ r : W(D), (J v, r) ∈ (M).rtDivergenceGraph k ∧ ‖r‖ ≤ C * ‖q‖) :
    1 ≤ 2 * (A * (C * √t)) + √h * (C * ‖g‖) := by
  subst Ω
  obtain ⟨r, hr, hr'⟩ := hdiv u g hg
  -- The projection fixes the narrow ramp, so only the difference of the ramps enters.
  have hj := J.le_opNorm (u - (M).brokenPolyFieldToL2 (rampField h))
  rw [map_sub, hJ.map_id _ ((M).brokenPolyFieldToL2_mem_rtFamiliesL2.mpr (ramp_mem hh k))] at hj
  have hc := (norm_nonneg J).trans hC
  exact (one_le_of_mem_graph hh hr hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hj.trans
      (mul_le_mul hC (norm_sub_ramp_le hh ht hle u hu) (norm_nonneg _) hc)) hA) two_pos.le)
    (mul_le_mul_of_nonneg_left hr' (Real.sqrt_nonneg _)))

omit hh in
/-- Shape regularity alone does not give uniformly L²-bounded commuting projections.
Even on a fixed bounded Lipschitz interval there is a family of shape constant one
on which, for every fixed degree, no uniformly L²-bounded flux projections can have
divergences bounded by a uniform multiple of the input divergence. This rules out
commutation even with bounded pressure operators that need not be projections. -/
theorem exists_isShapeRegular_not_exists_bounded_divergence_projection :
    ∃ Ω : TopologicalSpace.Opens E, Bornology.IsBounded (Ω : Set E) ∧
      (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin 0)) ∧
      ∃ T : ℕ → SimplicialMesh 1, (∀ n, (T n).domainOpens = Ω) ∧ IsShapeRegular T 1 ∧
      ∀ k : ℕ, ¬ ∃ C : ℝ, ∀ n, ∃ J : V((T n).domainOpens) →L[ℝ] V((T n).domainOpens),
        LinearMap.IsProj ((T n).rtFamiliesL2 k) J ∧ ‖J‖ ≤ C ∧
        ∀ u : V((T n).domainOpens), ∀ g : W((T n).domainOpens),
          HasWeakDivergenceOn volume (T n).domainOpens u g →
          ∃ r : W((T n).domainOpens), (J u, r) ∈ (T n).rtDivergenceGraph k ∧ ‖r‖ ≤ C * ‖g‖ := by
  let s (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hs (n) : s n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold s; positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  let T (n : ℕ) := gradedMesh (hs n)
  have hLip : ((I).cellOpen : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin 0)) := by
    rw [Simplex.coe_cellOpen]
    exact (I).isLipschitzDomain_interior_closedInterior finrank_euclideanSpace_fin
  refine ⟨(I).cellOpen, (I).isCompact_closedInterior.isBounded.subset
    (I).cellOpen_subset_closedInterior, hLip, T,
    fun n ↦ gradedMesh_domain (hs n), ?_, ?_⟩
  · rw [isShapeRegular_iff]
    intro n i
    rw [← Simplex.cellDiam_def, ← Simplex.cellInball_def]
    fin_cases i <;> norm_num [T, gradedMesh, threeCells, (intervalCell_diam _).1,
      (intervalCell_diam _).2]
  rintro k ⟨C, hC⟩
  obtain ⟨A, hA, hb⟩ := exists_outer_bound k
  have hlim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n ↦ √(s n)) atTop (𝓝 0) := by simpa using hlim.sqrt
  -- First let the middle cell shrink with a fixed comparison ramp, then narrow the ramp.
  have hfirst (m : ℕ) : 1 ≤ 2 * (A * (C * √(s m))) := by
    obtain ⟨u, g, hg, hu⟩ := exists_ramp (hs m) _ (gradedMesh_domain (hs m))
    have hlim' := (hl.mul_const (C * ‖g‖)).const_add (2 * (A * (C * √(s m))))
    simp only [zero_mul, add_zero] at hlim'
    refine ge_of_tendsto hlim' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (hs m).1)] with n hn
    obtain ⟨J, hJ, hbound, hd⟩ := hC n
    have he := gradedMesh_domain (hs n)
    exact one_le_of_projection (hs n) (hs m).1 hn.le hA (hb (hs n)) he u hu g hg J hJ hbound hd
  have hz := ge_of_tendsto' (((hl.const_mul C).const_mul A).const_mul 2) hfirst
  norm_num at hz

end TauCeti.SimplicialMesh
