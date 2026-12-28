/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.CellSeminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Smoothing cell averages by piecewise affine functions

A cellwise constant pressure can be smoothed by assigning to each interior vertex the value
on one incident cell and setting boundary vertices to zero. The choice of cell is fixed
independently of the pressure, so this gives a linear map into the Dirichlet Lagrange space.

On shape-regular meshes of dimension at least two with connected stars,
`TauCeti.SimplicialMesh.exists_cellAverageSmoothing` gives uniform L² stability and controls
both the gradient and the error divided by the local diameter by weighted jumps.
`TauCeti.SimplicialMesh.exists_l2Smoothing` applies this map to the means of an arbitrary
L² pressure. The weighted residual bound controls the cost of correcting the cell moments
by bubbles in pressure reconstruction for commuting Raviart–Thomas projections.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Proposition 11.6 (neighbouring cells) and Theorem 23.12 (commuting projections).
-/

public section

open MeasureTheory Metric Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

-- At every interior node take the coordinate projection of a fixed incident cell.
private theorem exists_nodalSelection :
    ∃ S : (Fin M.numCells → ℝ) →ₗ[ℝ] M.lagrangeSpace 1, ∀ m,
      EqOn (S m).val 0 (frontier M.domain) ∧
      ∀ x ∈ M.globalNodes 1, x ∉ frontier M.domain →
        ∃ j, x ∈ (M.cell j).closedInterior ∧ (S m).val x = m j := by
  classical
  choose j hj using fun x : M.globalNodes 1 ↦
    M.mem_domain.mp (M.globalNodes_subset_domain 1 one_pos x.property)
  let L : (Fin M.numCells → ℝ) →ₗ[ℝ] (M.globalNodes 1 → ℝ) :=
    LinearMap.pi fun x ↦ if x.val ∈ frontier M.domain then 0 else LinearMap.proj (j x)
  let S := (M.lagrangeNodesEquiv 1 one_pos).symm.toLinearMap.comp L
  refine ⟨S, fun m ↦ ?_⟩
  have he (x : M.globalNodes 1) :
      (S m).val x = if x.val ∈ frontier M.domain then 0 else m (j x) := by
    simp only [S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lagrangeNodesEquiv_symm_apply,
      L, LinearMap.pi_apply]
    split <;> rfl
  constructor
  · apply (M.eqOn_frontier_iff_eqOn_globalNodes one_pos (S m).property
      (M.lagrangeSpace 1).zero_mem).2
    intro x hx
    exact (he ⟨x, hx.1⟩).trans (ite_eq_left hx.2)
  · intro x hx h
    exact ⟨_, hj ⟨x, hx⟩, (he ⟨x, hx⟩).trans (ite_eq_right h)⟩

variable [NeZero d]

-- A boundary node uses an additional jump from a cell in the star to the exterior.
open scoped Classical in
private theorem abs_sub_le_sum_of_nodalSelection (hM : M.HasConnectedStars)
    {m w : Fin M.numCells → ℝ}
    (hj : ∀ j a, |m j - (M.neighbor j a).elim 0 m| ≤ w j)
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hb : x ∈ frontier M.domain → v = 0)
    (hv : x ∉ frontier M.domain → ∃ j, x ∈ (M.cell j).closedInterior ∧ v = m j)
    {i : Fin M.numCells} (hi : x ∈ (M.cell i).closedInterior) :
    |v - m i| ≤ ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
      3 * w j := by
  have hw (j) := (abs_nonneg _).trans (hj j 0)
  obtain ⟨j, hx, h⟩ : ∃ j, x ∈ (M.cell j).closedInterior ∧ |v - m j| ≤ w j := by
    by_cases h : x ∈ frontier M.domain
    · obtain ⟨j, a, ha, hx⟩ := M.exists_isBoundaryFacet_of_mem_frontier h
      refine ⟨j, (M.cell j).closedInterior_faceOpposite_subset_closedInterior a hx, ?_⟩
      simpa [hb h, M.neighbor_eq_none_iff.mpr ha] using hj j a
    · obtain ⟨j, hx, rfl⟩ := hv h
      exact ⟨j, hx, by simpa using hw j⟩
  have hd := hM.dist_le_two_mul_sum (f := m) hw (fun a b hab _ _ ↦ by
    obtain ⟨l, r, he⟩ := M.sharesFacet_iff_exists_neighborFacet_eq_some.mp hab
    apply le_add_of_le_of_nonneg _ (hw b)
    simpa [Real.dist_eq, M.neighbor_eq_some_of_neighborFacet_eq_some he] using hj a l) hx hi
  let s := Finset.univ.filter fun j ↦ x ∈ (M.cell j).closedInterior
  have hs : w j ≤ ∑ a ∈ s, w a :=
    Finset.single_le_sum (fun a _ ↦ hw a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  calc
    _ ≤ |v - m j| + |m j - m i| := abs_sub_le _ _ _
    _ ≤ (∑ a ∈ s, w a) + 2 * ∑ a ∈ s, w a := add_le_add (h.trans hs) (Real.dist_eq .. ▸ hd)
    _ = ∑ a ∈ s, 3 * w a := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi, (Finset.mem_filter.mp ha).2⟩)
      (fun a _ _ ↦ mul_nonneg (by norm_num) (hw a))

-- Convert the nodal scaling on one cell to the square root of the mass of a touching cell.
private theorem exists_cellDiam_rpow_le_mul_sqrt_volume (hd : 2 ≤ d) (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {i j : Fin M.numCells},
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ^ ((d : ℝ) / 2) ≤
          B * √(volume.real (M.cell j).closedInterior) := by
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := d) σ
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := measureReal_ball_pos volume _ one_pos
  have _hk := zero_le_one.trans hκ
  refine ⟨(κ * |σ| * 2) ^ ((d : ℝ) / 2) / √V, by positivity, fun M hσ hM i j hij ↦ ?_⟩
  have hdiam : (M.cell i).cellDiam ≤ κ * |σ| * 2 * (M.cell j).inradius := by
    rw [mul_assoc _ 2, ← Affine.Simplex.cellInball_def, mul_assoc]
    apply (hcmp M hσ hM (.inr hd) hij).trans
    gcongr
    exact (hσ j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (M.cell j).cellInball_pos.le)
  have hball := ((M.cell j).ball_incenter_inradius_subset_interior
    (M.affineSpan_cell_eq_top j)).trans (M.cell j).interior_subset_closedInterior
  have hvol := Real.sqrt_le_sqrt
    (measureReal_mono (μ := volume) hball (M.cell j).isCompact_closedInterior.measure_lt_top.ne)
  rw [Measure.sqrt_addHaar_real_ball _ _ (M.cell j).inradius_pos,
    finrank_euclideanSpace_fin] at hvol
  apply (Real.rpow_le_rpow (M.cell i).cellDiam_nonneg hdiam (by positivity :
    0 ≤ (d : ℝ) / 2)).trans
  rw [Real.mul_rpow (by positivity) (M.cell j).inradius_pos.le, div_mul_eq_mul_div]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hV), mul_assoc]
  exact mul_le_mul_of_nonneg_left hvol (by positivity)

open scoped Classical in
/-- A nodal estimate by sums over touching cells gives a weighted L² estimate for the scaled
cell seminorms. The comparison constant for the weights is local, so weights may vary globally
on a graded mesh. The Lagrange function being estimated may itself depend on the cell. -/
theorem exists_sum_mul_cellSeminorm_sq_le_of_abs_le_sum {k : ℕ} (hk : 0 < k)
    (hd : 2 ≤ d) (σ A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ w y : Fin M.numCells → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ y i) →
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        w i ≤ A * w j) →
      ∀ v : Fin M.numCells → M.lagrangeSpace k,
      (∀ i x, x ∈ M.globalNodes k → x ∈ (M.cell i).closedInterior →
        |(v i).val x| ≤
          ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, y j) →
      ∑ i, (w i * M.cellSeminorm i (M.lagrangeEquivW1p k 2 (v i)).val) ^ 2 ≤
        C * ∑ j, volume.real (M.cell j).closedInterior * (w j * y j) ^ 2 := by
  obtain ⟨B, _, hscale⟩ := exists_cellDiam_rpow_le_mul_sqrt_volume hd σ
  obtain ⟨D, hD, hnode⟩ := exists_cellSeminorm_lagrangeEquivW1p_le (d := d) (p := 2) hk σ
  let N : ℝ := ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ)
  refine ⟨(A * D * B) ^ 2 * (N * N), by unfold N; positivity,
    fun M hσ hM w y hw hy hcmp v hv ↦ ?_⟩
  let z := fun j ↦ √(volume.real (M.cell j).closedInterior) * (w j * y j)
  let X := fun i ↦ w i * M.cellSeminorm i (M.lagrangeEquivW1p k 2 (v i)).val
  have hlocal (i) : X i ≤ A * D * B *
      ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, z j := by
    have hi := hnode M i (hσ i) (v i) (hv i)
    rw [ENNReal.toReal_ofNat] at hi
    apply (mul_le_mul_of_nonneg_left hi (hw i)).trans
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij := (Finset.mem_filter.mp hj).2
    have h := hscale M hσ hM hij
    calc
      _ ≤ A * w j * (D * (B * √(volume.real (M.cell j).closedInterior)) * y j) := by
        have := (M.cell i).cellDiam_nonneg
        have := hy j
        exact mul_le_mul (hcmp i j hij) (by gcongr) (by positivity)
          ((hw i).trans (hcmp i j hij))
      _ = _ := by unfold z; ring
  have h := M.sum_rpow_le_of_le_sum_inter_nonempty hσ
    (fun i ↦ mul_nonneg (hw i) (apply_nonneg _ _))
    (fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hw j) (hy j)))
    (r := 2) one_le_two hlocal
  simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, X, z, N,
    mul_pow, Real.sq_sqrt (measureReal_nonneg)] using h

-- Apply the weighted patch estimate to the difference from the constant on each cell.
private theorem exists_sum_sq_cellSeminorm_sub_const_le (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (m : Fin M.numCells → ℝ) (v : M.lagrangeSpace 1),
      EqOn v.val 0 (frontier M.domain) →
      (∀ x ∈ M.globalNodes 1, x ∉ frontier M.domain →
        ∃ j, x ∈ (M.cell j).closedInterior ∧ v.val x = m j) →
      ∑ i, (M.cellSeminorm i ((M.lagrangeEquivW1p 1 2 v).val - W1p.const (m i)) /
          (M.cell i).cellDiam) ^ 2 ≤
        C * ∑ i, volume.real (M.cell i).closedInterior / (M.cell i).cellDiam ^ 2 *
          ∑ a, (m i - (M.neighbor i a).elim 0 m) ^ 2 := by
  classical
  obtain ⟨κ, _, hdiam⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := d) σ
  obtain ⟨C, hC, hpatch⟩ := exists_sum_mul_cellSeminorm_sq_le_of_abs_le_sum
    (k := 1) one_pos hd σ κ
  refine ⟨C * 3 ^ 2, by positivity, fun M hσ hM m v hb hv ↦ ?_⟩
  let J (i : Fin M.numCells) := ∑ a, (m i - (M.neighbor i a).elim 0 m) ^ 2
  have hJ (i) : 0 ≤ J i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hj (i a) : |m i - (M.neighbor i a).elim 0 m| ≤ √(J i) :=
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun a ↦ (m i - (M.neighbor i a).elim 0 m) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
  let q (i) : polynomialsDegLE (Fin d) 1 := ⟨_, const_mem_polynomialsDegLE _ _ (m i)⟩
  have hq (i) : (M.lagrangeEquivW1p 1 2 (M.lagrangeOfPolynomial 1 (q i))).val =
      W1p.const (m i) :=
    (M.coe_lagrangeEquivW1p_eq_iff _ _).2 ((W1p.value_const_ae _).trans
      (((M.eqOn_lagrangeOfPolynomial 1 (q i)).symm.mono M.domainOpens_subset_domain).aeEq_restrict
        M.domainOpens.isOpen.measurableSet))
  have hp := hpatch M hσ hM (fun i ↦ (M.cell i).cellDiam⁻¹) (fun j ↦ 3 * √(J j))
    (fun i ↦ inv_nonneg.mpr (M.cell i).cellDiam_nonneg) (fun _ ↦ by positivity)
    (fun i j hij ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (M.cell j).cellDiam_pos, inv_mul_eq_div,
        div_le_iff₀ (M.cell i).cellDiam_pos]
      exact hdiam M hσ hM (.inr hd) (Set.inter_comm .. ▸ hij))
    (fun i ↦ v - M.lagrangeOfPolynomial 1 (q i)) (fun i x hx hi ↦ by
      rw [Submodule.coe_sub, Pi.sub_apply,
        M.eqOn_lagrangeOfPolynomial 1 (q i) (M.closedInterior_subset_domain i hi)]
      exact M.abs_sub_le_sum_of_nodalSelection hM hj
        (fun h ↦ hb h) (hv x hx) hi)
  simp only [map_sub, Submodule.coe_sub, hq, inv_mul_eq_div] at hp
  refine hp.trans_eq ?_
  rw [mul_assoc C, Finset.mul_sum (a := 3 ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (hJ i)]
  unfold J
  ring

/-- **Dirichlet smoothing of cell averages.** On shape-regular meshes with connected stars in
dimension at least two there is a linear map from cell values to continuous piecewise affine
functions vanishing on the boundary. It is uniformly L² stable. The sum of the squares of
`‖S m - mᵢ‖₂,ᵢ / hᵢ + ‖∇S m‖₂,ᵢ` is controlled by the squared jumps with weights `|Kᵢ| / hᵢ²`.
Every interior facet contributes once per incident cell and exterior values are zero. -/
theorem exists_cellAverageSmoothing (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ S : (Fin M.numCells → ℝ) →ₗ[ℝ] W1p0 volume M.domainOpens 2, ∀ m,
        S m ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens 2 ∧
        ‖W1p.value (S m).val‖ ^ 2 ≤
          C * ∑ i, volume.real (M.cell i).closedInterior * (m i) ^ 2 ∧
        ∑ i, (M.cellSeminorm i ((S m).val - W1p.const (m i)) / (M.cell i).cellDiam) ^ 2 ≤
          C * ∑ i, volume.real (M.cell i).closedInterior / (M.cell i).cellDiam ^ 2 *
            ∑ a, (m i - (M.neighbor i a).elim 0 m) ^ 2 := by
  classical
  obtain ⟨C, hC, hpatch⟩ := exists_sum_mul_cellSeminorm_sq_le_of_abs_le_sum
    (k := 1) one_pos hd σ 1
  obtain ⟨D, _, herr⟩ := exists_sum_sq_cellSeminorm_sub_const_le hd σ
  refine ⟨max C D, hC.trans (le_max_left _ _), fun M hσ hM ↦ ?_⟩
  obtain ⟨T, hT⟩ := M.exists_nodalSelection
  let S := ((M.lagrangeSubmoduleW1p 1 M.domainOpens 2).subtype.comp
    ((M.lagrangeEquivW1p 1 2).toLinearMap.comp T)).codRestrict
      (W1p0 volume M.domainOpens 2) fun m ↦
        M.coe_lagrangeEquivW1p_mem_w1p0Submodule (by norm_num) (T m) (hT m).1
  refine ⟨S, fun m ↦ ⟨M.mem_lagrangeSubmoduleW1p0_iff.mpr
    (M.lagrangeEquivW1p 1 2 (T m)).property, ?_, ?_⟩⟩
  · have ht := hpatch M hσ hM (fun _ ↦ 1) (fun j ↦ |m j|) (fun _ ↦ zero_le_one)
      (fun _ ↦ abs_nonneg _) (fun _ _ _ ↦ by simp) (fun _ ↦ T m) (fun i x hx hi ↦ by
        by_cases h : x ∈ frontier M.domain
        · rw [(hT m).1 h, Pi.zero_apply, abs_zero]
          exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        obtain ⟨j, hj, he⟩ := (hT m).2 x hx h
        rw [he]
        exact Finset.single_le_sum (f := fun j ↦ |m j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi, hj⟩))
    simp only [one_mul, sq_abs] at ht
    rw [M.norm_value_sq_eq_sum]
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [cellSeminorm_apply]
    exact (M.cell i).norm_value_le_cellSeminorm _
  · exact (herr M hσ hM m (T m) (hT m).1 (hT m).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

-- Separate the within-cell fluctuation from the error in smoothing the means.
omit [NeZero d] in
private theorem lpNorm_sub_value_div_cellDiam_sq_le (i : Fin M.numCells)
    (q : Lp ℝ 2 (volume.restrict M.domainOpens)) (u : W1p volume M.domainOpens 2) (c : ℝ) :
    (lpNorm (q - W1p.value u : Lp ℝ 2 (volume.restrict M.domainOpens)) 2
        (volume.restrict (M.cell i).closedInterior) / (M.cell i).cellDiam) ^ 2 ≤
      2 * (((M.cell i).cellDiam ^ 2)⁻¹ *
        (∫ x in (M.cell i).closedInterior, (q x - c) ^ 2) +
        (M.cellSeminorm i (u - W1p.const c) / (M.cell i).cellDiam) ^ 2) := by
  let K := M.cell i
  let ν := volume.restrict K.closedInterior
  have hq := (Lp.memLp q).mono_measure
    ((Measure.restrict_mono_set volume (M.closedInterior_subset_domain i)).trans_eq
      M.restrict_domainOpens.symm)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr K.isCompact_closedInterior.measure_lt_top.ne
  have hc : MemLp (fun _ ↦ c) 2 ν := memLp_const c
  have he : lpNorm (⇑(W1p.value u) - fun _ ↦ c) 2 ν ≤ M.cellSeminorm i (u - W1p.const c) := by
    rw [cellSeminorm_apply]
    apply le_trans _ (K.norm_value_le_cellSeminorm _)
    rw [Lp.norm_eq_lpNorm_of_ae_eq (W1p.value_restrictL_ae _ _), K.coe_cellOpen,
      ← K.convex_closedInterior.restrict_eq_restrict_interior volume]
    apply le_of_eq
    apply lpNorm_congr_ae
    apply M.ae_restrict_domainOpens_iff.mp _ i
    rw [map_sub]
    exact ((Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.rfl.sub (W1p.value_const_ae c))).symm
  have hf : lpNorm (⇑q - fun _ ↦ c) 2 ν ^ 2 = ∫ x in K.closedInterior, (q x - c) ^ 2 := by
    simpa only [Nat.cast_ofNat, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      lpNorm_natCast_pow_eq_integral_norm_pow (hq.sub hc).aestronglyMeasurable (n := 2) two_ne_zero
  rw [lpNorm_congr_ae (M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_sub q (W1p.value u)) i)]
  have ht := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := ⇑(W1p.value u)) hq hc one_le_two
  rw [lpNorm_sub_comm (fun _ ↦ c)] at ht
  have h := div_le_div_of_nonneg_right (ht.trans (add_le_add_right he _)) K.cellDiam_nonneg
  rw [add_div] at h
  refine (pow_le_pow_left₀ (div_nonneg lpNorm_nonneg K.cellDiam_nonneg) h 2).trans
    (add_sq_le.trans_eq ?_)
  rw [div_pow, hf, inv_mul_eq_div]

/-- **Smoothing L² pressures.** A continuous linear map into the Dirichlet piecewise affine
space is uniformly bounded in L², with gradient controlled by jumps of cell averages. The error
divided by the local diameter is controlled by the same jumps and the within-cell oscillation.
Only the latter term sees fluctuations with zero cell means. -/
theorem exists_l2Smoothing (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ S : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] W1p0 volume M.domainOpens 2, ∀ q,
        let m := fun i ↦ ⨍ x in (M.cell i).closedInterior, q x
        let J := ∑ i, volume.real (M.cell i).closedInterior / (M.cell i).cellDiam ^ 2 *
          ∑ a, (m i - (M.neighbor i a).elim 0 m) ^ 2
        S q ∈ M.lagrangeSubmoduleW1p0 1 M.domainOpens 2 ∧
        ‖W1p0.valueL (S q)‖ ^ 2 ≤ C * ‖q‖ ^ 2 ∧
        ‖W1p.gradient (S q).val‖ ^ 2 ≤ C * J ∧
        ∑ i, (lpNorm (q - W1p0.valueL (S q) : Lp ℝ 2 (volume.restrict M.domainOpens)) 2
            (volume.restrict (M.cell i).closedInterior) / (M.cell i).cellDiam) ^ 2 ≤
          2 * ((∑ i, ((M.cell i).cellDiam ^ 2)⁻¹ *
            ∫ x in (M.cell i).closedInterior, (q x - m i) ^ 2) + C * J) := by
  obtain ⟨C, hC, h⟩ := exists_cellAverageSmoothing hd σ
  refine ⟨C, hC, fun M hσ hM ↦ ?_⟩
  obtain ⟨T, hT⟩ := h M hσ hM
  let A : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] (Fin M.numCells → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ Set.setAverageLp (M.cell i).closedInterior (measure_lt_top _ _)
  refine ⟨T.toContinuousLinearMap.comp A, ?_⟩
  intro q m J
  have ha : A q = m := by
    funext i
    simp only [A, ContinuousLinearMap.pi_apply, setAverageLp_apply]
    have hμ : (volume.restrict M.domainOpens).restrict (M.cell i).closedInterior =
        volume.restrict (M.cell i).closedInterior := by
      rw [M.restrict_domainOpens, Measure.restrict_restrict_of_subset
        (M.closedInterior_subset_domain i)]
    rw [hμ]
  rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', ha]
  obtain ⟨hv, hval, herr⟩ := hT m
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [W1p0.valueL_apply]
    refine hval.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← Lp.integral_norm_sq_eq_norm_sq, M.setIntegral_domainOpens_eq_sum
      ((Lp.memLp q).integrable_norm_pow two_ne_zero)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hq := (Lp.memLp q).mono_measure
      ((Measure.restrict_mono_set volume (M.closedInterior_subset_domain i)).trans_eq
        M.restrict_domainOpens.symm)
    simpa only [Real.norm_eq_abs, sq_abs, m] using
      measureReal_mul_sq_norm_setAverage_le (M.cell i).isCompact_closedInterior.measure_lt_top.ne hq
  · rw [M.norm_gradient_sq_eq_sum]
    refine le_trans ?_ herr
    refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [le_div_iff₀ (M.cell i).cellDiam_pos, mul_comm, cellSeminorm_apply]
    have hg := (M.cell i).cellDiam_mul_norm_gradient_le_cellSeminorm
      (W1p.restrictL (M.cellOpen_le_domainOpens i) ((T m).val - W1p.const (m i)))
    simpa only [W1p.gradient_restrictL, map_sub, W1p.gradient_const, map_zero, sub_zero] using hg
  · have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      M.lpNorm_sub_value_div_cellDiam_sq_le i q (T m).val (m i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
    rw [W1p0.valueL_apply]
    exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_right herr _) zero_le_two)

end TauCeti.SimplicialMesh
