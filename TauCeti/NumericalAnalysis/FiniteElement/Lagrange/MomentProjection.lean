/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.CellSeminorm
import TauCeti.Analysis.Sobolev.Wkp.Polynomial
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# A Lagrange projection by cell moments

Assign each node to an incident cell of maximal diameter and integrate against the
polynomial dual to evaluation there. Using volume moments even at boundary nodes gives
a projection defined on all of Lᵖ for 1 ≤ p ≤ ∞. Its local bound controls both the
value and the scaled gradient.

On interval meshes with comparable lengths for touching cells, the projection is
stable both in Lᵖ and in the W¹ᵖ seminorm for 1 ≤ p < ∞. At p = 2 these estimates give
the flux and pressure bounds, respectively, for commuting projections in dimension one.

The nodal construction uses the cell moments of Scott and Zhang, *Finite element
interpolation of nonsmooth functions satisfying boundary conditions*, Math. Comp.
54 (1990), 483–493, as in `SimplicialMesh.exists_scottZhangProjection`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private theorem exists_node_moment (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i : Fin M.numCells, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ a : M.globalNodes k, ∃ i : Fin M.numCells, a.val ∈ (M.cell i).closedInterior ∧
        (∀ j, a.val ∈ (M.cell j).closedInterior → (M.cell j).cellDiam ≤ (M.cell i).cellDiam) ∧
        ∃ L : StrongDual ℝ (Lp ℝ p (volume.restrict (M.domainOpens : Set Eucl))),
          (∀ v : M.lagrangeSpace k, L (W1p.value (M.lagrangeEquivW1p k p v).val) = v.val a) ∧
          ∀ u, |L u| ≤ C * (M.cell i).cellDiam ^ (-(d / p.toReal)) *
            lpNorm u p (volume.restrict ((M.cell i).cellOpen : Set Eucl)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_abs_setIntegral_cellOpen_mul_le (d := d) (p := p) k σ
  refine ⟨C, hC, fun M hσ a ↦ ?_⟩
  obtain ⟨j, hj⟩ := M.mem_domain.mp (M.globalNodes_subset_domain k hk a.property)
  let S := Finset.univ.filter fun i ↦ a.val ∈ (M.cell i).closedInterior
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i ↦ (M.cell i).cellDiam)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
  obtain ⟨g, hg, L, hL, hrep⟩ := (M.cell i).exists_polynomial_cell_moment_functional
    finrank_euclideanSpace_fin k hi p
  let r : Lp ℝ p (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ]
      Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set Eucl)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using
        Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i)))
  refine ⟨i, hi, hmax, L.comp r, fun v ↦ ?_, fun u ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, W1p.value_restrictL, r] using
      (hrep _ (M.cellPolynomial k i v).property _
        (M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae v) i)).trans
          (M.eqOn_cellPolynomial k v i hi).symm
  · have hb : Bornology.IsBounded ((M.cell i).cellOpen : Set Eucl) := by
      simpa only [Affine.Simplex.coe_cellOpen] using (M.cell i).isBounded_interior_closedInterior
    have he := (a.val.integral_moment_eq_eval_iff
      (μ := volume.restrict ((M.cell i).cellOpen : Set _)) (v := fun v x ↦ v x)
      (R := fun (v : Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set _)))
          (f : polynomialsDegLE (Fin d) k) ↦
        v =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
      g hL (fun _ _ h ↦ h) (fun f ↦ ⟨_, Wkp.value_polynomialL_ae hb 0 k f⟩)).mpr
      (fun f ↦ hrep f.val f.property)
    have hr : ‖r u‖ = lpNorm u p (volume.restrict ((M.cell i).cellOpen : Set Eucl)) :=
      Lp.norm_eq_lpNorm_of_ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u)
    rw [ContinuousLinearMap.comp_apply, hL, ← hr]
    simpa [ENNReal.toReal_div, div_eq_mul_inv] using
      hbound _ (hσ i) hi hg (fun f hf ↦ he ⟨f, hf⟩) (r u)

/-- **Local stability of volume-moment interpolation.** On meshes satisfying the shape
bound `σ`, a linear projection from Lᵖ to the Lagrange space of positive degree has
scaled seminorm on each cell controlled by the largest Lᵖ norm over cells meeting it.
The constant depends only on `d`, `k`, `p` and `σ`. No comparison of adjacent cell
diameters is needed. -/
theorem exists_lagrangeProjection_cellSeminorm_le (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i : Fin M.numCells, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∃ I : Lp ℝ p (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ] W1p volume M.domainOpens p,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens p, I (W1p.value v) = v) ∧
        ∀ (u : Lp ℝ p (volume.restrict (M.domainOpens : Set Eucl))) (i : Fin M.numCells) (B : ℝ),
          (∀ j : Fin M.numCells, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
            lpNorm u p (volume.restrict ((M.cell j).cellOpen : Set Eucl)) ≤ B) →
          M.cellSeminorm i (I u) ≤ C * B := by
  obtain ⟨A, hA, hnode⟩ := exists_node_moment (d := d) (p := p) hk σ
  obtain ⟨D, hD, hpoly⟩ := exists_cellSeminorm_lagrangeEquivW1p_le (p := p) (d := d) hk σ
  refine ⟨D * A, by positivity, fun M hσ ↦ ?_⟩
  choose j hj hmax L hL hbound using hnode M hσ
  obtain ⟨I, hI, hfix⟩ := M.exists_lagrangeProjection_of_nodalFunctionals (p := p)
    hk W1p.value L hL
  refine ⟨(M.lagrangeSubmoduleW1p k M.domainOpens p).subtypeL ∘L I,
    fun u ↦ (I u).property, fun v hv ↦ congrArg Subtype.val (hfix ⟨v, hv⟩),
    fun u i B hB ↦ ?_⟩
  have hi := (M.cell i).cellDiam_pos
  have h := hpoly M i (hσ i) ((M.lagrangeEquivW1p k p).symm (I u))
    (B := A * (M.cell i).cellDiam ^ (-(d / p.toReal)) * B)
  rw [LinearEquiv.apply_symm_apply] at h
  refine (h ?_).trans_eq ?_
  · intro x hx hxi
    let a : M.globalNodes k := ⟨x, hx⟩
    rw [hI u a]
    refine (hbound a u).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hi (hmax a i hxi)
        (neg_nonpos.mpr (by positivity))) hA)
      (hB (j a) ⟨x, hxi, hj a⟩) lpNorm_nonneg (by positivity))
  · rw [Real.rpow_neg hi.le]
    field_simp

section Interval

local notation "X" => EuclideanSpace ℝ (Fin 1)

-- Subtract an approximant v fixed by I. Local stability bounds I(u - v),
-- while the approximation estimate controls both u - v and its gradient.
private theorem local_gradient_bound {M : SimplicialMesh d}
    {I : Lp ℝ p (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ] W1p volume M.domainOpens p}
    {u v : W1p volume M.domainOpens p} (hv : I (W1p.value v) = v)
    {A D τ : ℝ} (hD : 0 ≤ D) (i : Fin M.numCells)
    (hτ : ∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
      (M.cell j).cellDiam ≤ τ * (M.cell i).cellDiam)
    (he : ∀ j, M.cellSeminorm j (u - v) ≤ D * (M.cell j).cellDiam *
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖)
    (hI : ∀ B : ℝ, (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
      ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens j) (u - v))‖ ≤ B) →
      M.cellSeminorm i (I (W1p.value (u - v))) ≤ A * B)
    {B : ℝ} (hB : ∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ ≤ B) :
    ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (I (W1p.value u)))‖ ≤
      (A * D * |τ| + D + 1) * B := by
  have hi := (M.cell i).cellDiam_pos
  have hu := hB i (M.nonempty_closedInterior_inter_self i)
  have hp := hI (D * (|τ| * (M.cell i).cellDiam) * B) fun j hj ↦ by
    have h := he j
    rw [cellSeminorm_apply] at h
    refine ((M.cell j).norm_value_le_cellSeminorm _).trans (h.trans ?_)
    gcongr
    · exact (hτ j hj).trans (by gcongr; exact le_abs_self _)
    · exact hB j hj
  have h := he i
  rw [map_sub, map_sub, hv, cellSeminorm_apply] at hp
  rw [cellSeminorm_apply] at h
  have h₁ := ((M.cell i).cellDiam_mul_norm_gradient_le_cellSeminorm _).trans hp
  have h₂ := ((M.cell i).cellDiam_mul_norm_gradient_le_cellSeminorm _).trans h
  simp only [map_sub] at h₁ h₂
  let G := W1p.gradient ∘L W1p.restrictL (mu := volume) (p := p) (M.cellOpen_le_domainOpens i)
  have h₃ := norm_sub_norm_le (G (I (W1p.value u))) (G v)
  have h₄ := norm_sub_norm_le (G v) (G u)
  rw [norm_sub_rev] at h₄
  dsimp only [G, ContinuousLinearMap.comp_apply] at h₃ h₄
  apply le_of_mul_le_mul_left _ hi
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hu (show 0 ≤ D * (M.cell i).cellDiam by
    positivity), mul_le_mul_of_nonneg_left hu hi.le, mul_le_mul_of_nonneg_left h₃ hi.le,
    mul_le_mul_of_nonneg_left h₄ hi.le]

/-- **Simultaneous Lᵖ and W¹ᵖ stability on intervals.** For `1 ≤ p < ∞` the same projection
onto continuous piecewise polynomials is bounded in the Lᵖ norm and the derivative
seminorm. Only lengths of touching intervals need to be comparable. -/
theorem exists_lagrangeProjection_norm_value_and_gradient_le (hp : p ≠ ∞)
    (hk : 0 < k) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh 1,
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ τ * (M.cell j).cellDiam) →
      ∃ I : Lp ℝ p (volume.restrict (M.domainOpens : Set X)) →L[ℝ] W1p volume M.domainOpens p,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens p, I (W1p.value v) = v) ∧
        (∀ u, ‖W1p.value (I u)‖ ≤ C * ‖u‖) ∧
        ∀ v, ‖W1p.gradient (I (W1p.value v))‖ ≤ C * ‖W1p.gradient v‖ := by
  obtain ⟨A, hA, hproj⟩ := exists_lagrangeProjection_cellSeminorm_le (d := 1) (p := p) hk 1
  obtain ⟨D, hD, happ⟩ := exists_interval_approximation (p := p) hk
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp₁ : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
  obtain ⟨N, hN, hsum⟩ := exists_patch_bound (d := 1) 1 hp₁
  let G := A * D * |τ| + D + 1
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨max (N * A) (N * G), by positivity, fun M hτ ↦ ?_⟩
  have hσ (i : Fin M.numCells) : (M.cell i).cellDiam ≤ 1 * (M.cell i).cellInball := by
    rw [one_mul, (M.cell i).cellDiam_eq_cellInball]
  obtain ⟨I, hmem, hfix, hI⟩ := hproj M hσ
  refine ⟨I, hmem, hfix, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hle (i : Fin M.numCells) :
        volume.restrict ((M.cell i).cellOpen : Set X) ≤
          (1 : ℝ≥0∞) • volume.restrict (M.domainOpens : Set X) := by
      rw [one_smul]
      exact Measure.restrict_mono_set volume (M.cellOpen_le_domainOpens i)
    have hr (i : Fin M.numCells) := Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) (hle i) u
    refine (hsum M hσ _ _ (fun i ↦ norm_nonneg _) (fun i ↦ norm_nonneg _)
      (M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _ fun i ↦
        W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) (I u))
      (M.norm_rpow_eq_sum_of_ae_eq hp₀ hp u _ hr)
      (norm_nonneg _) hA ?_).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    intro i B hB
    refine ((M.cell i).norm_value_le_cellSeminorm _).trans ?_
    rw [← cellSeminorm_apply]
    apply hI u i B
    intro j hj
    rw [← Lp.norm_eq_lpNorm_of_ae_eq (hr j)]
    exact hB j hj
  · obtain ⟨v, hv, he⟩ := happ M u
    have hsum_grad (w : W1p volume M.domainOpens p) :=
      M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _ fun i ↦
        W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) w
    refine (hsum M hσ _ _ (fun i ↦ norm_nonneg _) (fun i ↦ norm_nonneg _)
      (hsum_grad (I (W1p.value u))) (hsum_grad u)
      (norm_nonneg _) hG ?_).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    intro i B hB
    refine local_gradient_bound (hfix v hv) hD i (fun j hj ↦ hτ j i (by rwa [inter_comm]))
      he (fun b hb ↦ hI _ i b ?_) hB
    intro j hj
    rw [← Lp.norm_eq_lpNorm_of_ae_eq (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens j) (u - v))]
    exact hb j hj

end Interval

end TauCeti.SimplicialMesh
