/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.CellSeminorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# A Lagrange projection by cell moments

Assign each node to one incident cell and integrate against the polynomial dual to
evaluation there. Using volume moments even at boundary nodes gives a projection
defined on all of L². Its local bound controls both the value and the scaled gradient.

On interval meshes with comparable lengths for touching cells, the projection is
stable both in L² and in the H¹ seminorm. These two bounds give the flux and pressure
bounds, respectively, for commuting projections in dimension one.

The nodal construction uses the cell moments of Scott and Zhang, *Finite element
interpolation of nonsmooth functions satisfying boundary conditions*, Math. Comp.
54 (1990), 483–493, as in `SimplicialMesh.exists_scottZhangProjection`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} [NeZero d]

local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private theorem exists_node_moment (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i : Fin M.numCells, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ a : M.globalNodes k, ∃ i : Fin M.numCells, a.val ∈ (M.cell i).closedInterior ∧
        ∃ L : StrongDual ℝ (Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl))),
          (∀ v : M.lagrangeSpace k, L (W1p.value (M.lagrangeEquivW1p k 2 v).val) = v.val a) ∧
          ∀ u, |L u| ≤ C * (M.cell i).cellDiam ^ (-(d / (2 : ℝ))) *
            lpNorm u 2 (volume.restrict ((M.cell i).cellOpen : Set Eucl)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_setIntegral_cellOpen_mul_le (d := d) (p := 2) k σ
  refine ⟨C, hC, fun M hσ a ↦ ?_⟩
  obtain ⟨i, hi⟩ := M.mem_domain.mp (M.globalNodes_subset_domain k hk a.property)
  obtain ⟨g, hg, L, hL, hrep⟩ := (M.cell i).exists_polynomial_cell_moment_functional
    finrank_euclideanSpace_fin k hi 2
  let r : Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((M.cell i).cellOpen : Set Eucl)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using
        Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr (M.cellOpen_le_domainOpens i)))
  refine ⟨i, hi, L.comp r, fun v ↦ ?_, fun u ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, W1p.value_restrictL, r] using
      (hrep _ (M.cellPolynomial k i v).property _
        (M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae v) i)).trans
          (M.eqOn_cellPolynomial k v i hi).symm
  · have hb : Bornology.IsBounded ((M.cell i).cellOpen : Set Eucl) := by
      simpa only [Affine.Simplex.coe_cellOpen] using (M.cell i).isBounded_interior_closedInterior
    have he (f : Eucl → ℝ) (hf : f ∈ polynomialsDegLE (Fin d) k) :
        ∫ x in ((M.cell i).cellOpen : Set Eucl), g x * f x = f a := by
      have heq := Wkp.value_polynomialL_ae (mu := volume) (p := 2) hb 0 k ⟨f, hf⟩
      rw [← hrep f hf _ heq, hL]
      exact integral_congr_ae heq.symm.mul_left
    have hr : ‖r u‖ = lpNorm u 2 (volume.restrict ((M.cell i).cellOpen : Set Eucl)) :=
      Lp.norm_eq_lpNorm_of_ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u)
    rw [ContinuousLinearMap.comp_apply, hL, ← hr]
    simpa [ENNReal.toReal_div, div_eq_mul_inv] using hbound _ (hσ i) hi hg he (r u)

/-- **Local stability of volume-moment interpolation.** Suppose intersecting cells
have diameter ratio at most `τ`. A linear projection from L² to the Lagrange space
of positive degree exists whose scaled seminorm on each cell is controlled by the
largest local L² norm over cells meeting it. The constant is independent of the mesh. -/
theorem exists_lagrangeProjection_cellSeminorm_le (hk : 0 < k) (σ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i : Fin M.numCells, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i j : Fin M.numCells, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ τ * (M.cell j).cellDiam) →
      ∃ I : Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ] W1p volume M.domainOpens 2,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2, I (W1p.value v) = v) ∧
        ∀ (u : Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl))) (i : Fin M.numCells) (B : ℝ),
          (∀ j : Fin M.numCells, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
            lpNorm u 2 (volume.restrict ((M.cell j).cellOpen : Set Eucl)) ≤ B) →
          M.cellSeminorm i (I u) ≤ C * B := by
  classical
  obtain ⟨A, hA, hnode⟩ := exists_node_moment (d := d) hk σ
  obtain ⟨D, hD, hpoly⟩ := exists_cellSeminorm_lagrangeEquivW1p_le (p := 2) (d := d) hk σ
  let e := d / (2 : ℝ)
  refine ⟨D * (A * |τ| ^ e), by positivity, fun M hσ hτ ↦ ?_⟩
  choose j hj L hL hbound using hnode M hσ
  let _ := Fintype.ofFinite (M.globalNodes k)
  let R := (M.lagrangeNodesEquiv k hk).symm.trans (M.lagrangeEquivW1p k 2)
  let I := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M.globalNodes k → ℝ)
    (F' := M.lagrangeSubmoduleW1p k M.domainOpens 2) R.toLinearMap).comp
    (ContinuousLinearMap.pi L)
  have hI (u : Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl))) (a : M.globalNodes k) :
      ((M.lagrangeEquivW1p k 2).symm (I u)).val a = L a u := by simp [I, R]
  refine ⟨(M.lagrangeSubmoduleW1p k M.domainOpens 2).subtypeL ∘L I,
    fun u ↦ (I u).property, fun v hv ↦ ?_, fun u i B hB ↦ ?_⟩
  · suffices I (W1p.value v) = ⟨v, hv⟩ from congrArg Subtype.val this
    apply (M.lagrangeEquivW1p k 2).symm.injective
    apply (M.lagrangeNodesEquiv k hk).injective
    ext a
    rw [lagrangeNodesEquiv_apply, hI, lagrangeNodesEquiv_apply]
    simpa only [LinearEquiv.apply_symm_apply] using
      hL a ((M.lagrangeEquivW1p k 2).symm ⟨v, hv⟩)
  · have hi := (M.cell i).cellDiam_pos
    have h := hpoly M i (hσ i) ((M.lagrangeEquivW1p k 2).symm (I u))
      (B := (A * |τ| ^ e * B) / (M.cell i).cellDiam ^ e)
    simp only [LinearEquiv.apply_symm_apply, ENNReal.toReal_ofNat] at h
    refine (h ?_).trans_eq ?_
    · intro x hx hxi
      let a : M.globalNodes k := ⟨x, hx⟩
      have hij : ((M.cell i).closedInterior ∩ (M.cell (j a)).closedInterior).Nonempty :=
        ⟨x, hxi, hj a⟩
      have hratio := (div_le_iff₀ (M.cell (j a)).cellDiam_pos).mpr (hτ i _ hij)
      have hw := hB (j a) hij
      rw [hI u a, le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hbound a _) (by positivity)).trans ?_
      rw [Real.rpow_neg (M.cell (j a)).cellDiam_nonneg]
      calc
        _ = A * ((M.cell i).cellDiam / (M.cell (j a)).cellDiam) ^ e *
            lpNorm u 2 (volume.restrict ((M.cell (j a)).cellOpen : Set Eucl)) := by
          rw [Real.div_rpow hi.le (M.cell (j a)).cellDiam_nonneg, div_eq_mul_inv]
          dsimp only [e]
          ring_nf
        _ ≤ _ := by
          have := (M.cell (j a)).cellDiam_pos
          gcongr
          · exact lpNorm_nonneg
          · exact hratio.trans (le_abs_self _)
    · dsimp only [e]
      field_simp

private theorem exists_patch_bound (σ : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (x y : Fin M.numCells → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      ∀ {X Y A : ℝ}, X ^ 2 = ∑ i, x i ^ 2 → Y ^ 2 = ∑ i, y i ^ 2 → 0 ≤ Y → 0 ≤ A →
      (∀ i B, (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        y j ≤ B) → x i ≤ A * B) → X ≤ N * A * Y := by
  classical
  let N := (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊
  refine ⟨N, by positivity, fun M hσ x y hx hy X Y A hX hY hY₀ hA h ↦ ?_⟩
  have hb := M.sum_rpow_le_of_le_sum_inter_nonempty hσ hx hy (r := 2) one_le_two
    (C := A) fun i ↦ h i _ fun j hj ↦ Finset.single_le_sum
      (f := y) (fun _ _ ↦ hy _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  norm_num [← hX, ← hY] at hb
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans_eq ?_
  dsimp only [N]
  push_cast
  ring

section Interval

local notation "X" => EuclideanSpace ℝ (Fin 1)

private theorem exists_interval_approximation (hk : 0 < k) (σ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : SimplicialMesh 1,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ u : W1p volume M.domainOpens 2, ∃ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2,
        ∀ i, M.cellSeminorm i (u - v) ≤ D * (M.cell i).cellDiam *
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ := by
  obtain ⟨D, hD, h⟩ := exists_globalInterpolation_norm_value_add_mul_norm_gradient_le
    (d := 1) (p := 2) σ hk (Nat.zero_le k) (by norm_num)
  refine ⟨D, hD, fun M hσ u ↦ ?_⟩
  obtain ⟨f, hf, hu⟩ := M.hasConnectedStars_one.exists_continuousOn_domain_value_ae_eq
    (r := 1) (p := 2) (by norm_num) u
  obtain ⟨v, hv, he⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk f
  refine ⟨_, (M.lagrangeEquivW1p k 2 ⟨v, hv⟩).property, fun i ↦ ?_⟩
  have hlocal := h M (u : Wkp volume M.domainOpens 2 1) hf hu ⟨v, hv⟩ he i (hσ i)
  dsimp only at hlocal
  -- The interpolation estimate has order 0 + 1, with Wkp of order one equal to W1p.
  erw [Wkp.seminorm_one_apply 0, Wkp.firstOrder_zero, Wkp.firstOrder_zero, Wkp.restrictL_one,
    pow_one] at hlocal
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply]
  exact hlocal

-- Subtract an approximant v fixed by I. Local stability bounds I(u - v),
-- while the approximation estimate controls both u - v and its gradient.
private theorem local_gradient_bound {M : SimplicialMesh d}
    {I : Lp ℝ 2 (volume.restrict (M.domainOpens : Set Eucl)) →L[ℝ] W1p volume M.domainOpens 2}
    {u v : W1p volume M.domainOpens 2} (hv : I (W1p.value v) = v)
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
  let G := W1p.gradient ∘L W1p.restrictL (mu := volume) (p := 2) (M.cellOpen_le_domainOpens i)
  have h₃ := norm_sub_norm_le (G (I (W1p.value u))) (G v)
  have h₄ := norm_sub_norm_le (G v) (G u)
  rw [norm_sub_rev] at h₄
  dsimp only [G, ContinuousLinearMap.comp_apply] at h₃ h₄
  apply le_of_mul_le_mul_left _ hi
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hu (show 0 ≤ D * (M.cell i).cellDiam by
    positivity), mul_le_mul_of_nonneg_left hu hi.le, mul_le_mul_of_nonneg_left h₃ hi.le,
    mul_le_mul_of_nonneg_left h₄ hi.le]

/-- **Simultaneous L² and H¹ stability on intervals.** The same projection onto
continuous piecewise polynomials is bounded in the L² norm and the derivative
seminorm. Only lengths of touching intervals need to be comparable. -/
theorem exists_lagrangeProjection_norm_value_and_gradient_le (hk : 0 < k) (σ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh 1,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ τ * (M.cell j).cellDiam) →
      ∃ I : Lp ℝ 2 (volume.restrict (M.domainOpens : Set X)) →L[ℝ] W1p volume M.domainOpens 2,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2, I (W1p.value v) = v) ∧
        (∀ u, ‖W1p.value (I u)‖ ≤ C * ‖u‖) ∧
        ∀ v, ‖W1p.gradient (I (W1p.value v))‖ ≤ C * ‖W1p.gradient v‖ := by
  obtain ⟨A, hA, hproj⟩ := exists_lagrangeProjection_cellSeminorm_le (d := 1) hk σ τ
  obtain ⟨D, hD, happ⟩ := exists_interval_approximation hk σ
  obtain ⟨N, hN, hsum⟩ := exists_patch_bound (d := 1) σ
  let G := A * D * |τ| + D + 1
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨max (N * A) (N * G), by positivity, fun M hσ hτ ↦ ?_⟩
  obtain ⟨I, hmem, hfix, hI⟩ := hproj M hσ hτ
  refine ⟨I, hmem, hfix, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hle (i : Fin M.numCells) :
        volume.restrict ((M.cell i).cellOpen : Set X) ≤
          (1 : ℝ≥0∞) • volume.restrict (M.domainOpens : Set X) := by
      rw [one_smul]
      exact Measure.restrict_mono_set volume (M.cellOpen_le_domainOpens i)
    have hr (i : Fin M.numCells) := Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) (hle i) u
    refine (hsum M hσ _ _ (fun i ↦ norm_nonneg _) (fun i ↦ norm_nonneg _)
      (M.norm_value_sq_eq_sum (I u)) (M.norm_sq_eq_sum_of_ae_eq u _ hr)
      (norm_nonneg _) hA ?_).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    intro i B hB
    refine ((M.cell i).norm_value_le_cellSeminorm _).trans ?_
    rw [← cellSeminorm_apply]
    apply hI u i B
    intro j hj
    rw [← Lp.norm_eq_lpNorm_of_ae_eq (hr j)]
    exact hB j hj
  · obtain ⟨v, hv, he⟩ := happ M hσ u
    refine (hsum M hσ _ _ (fun i ↦ norm_nonneg _) (fun i ↦ norm_nonneg _)
      (M.norm_gradient_sq_eq_sum _) (M.norm_gradient_sq_eq_sum u)
      (norm_nonneg _) hG ?_).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    intro i B hB
    refine local_gradient_bound (hfix v hv) hD i (fun j hj ↦ hτ j i (by rwa [inter_comm]))
      he (fun b hb ↦ hI _ i b ?_) hB
    intro j hj
    rw [← Lp.norm_eq_lpNorm_of_ae_eq (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens j) (u - v))]
    exact hb j hj

end Interval

end TauCeti.SimplicialMesh
