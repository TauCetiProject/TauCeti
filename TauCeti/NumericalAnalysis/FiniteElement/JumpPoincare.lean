/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.InnerProduct

/-!
# A discrete Poincaré inequality for cell values

For piecewise constant functions, the jumps across facets and the boundary values
control the L² norm. The weight at an interior facet is the smaller of the two
values of `|K| / h_K²`. This allows arbitrary ratios of consecutive interval lengths
in dimension one. The estimate applies in particular to the cell means of a broken
pressure tested against lowest-order Raviart–Thomas fields.

Integrate the divergence of `x - z` against the squared cell values. At an interior
facet the flux multiplies a difference of squares. Expand it about the value on the
side of smaller weight so that the squared jump can be charged to that side.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "D" => Metric.diam M.domain

private theorem exists_radial_flux {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) :
    ∃ F : Fin M.numCells → Fin (d + 1) → ℝ,
      (∀ i, ∑ a, F i a = d * (M.cell i).volume) ∧
      (∀ i a j b, M.neighborFacet i a = some (j, b) → F i a = -F j b) ∧
      ∀ i a, |F i a| ≤ d * |σ| * D * (M.cell i).volume / (M.cell i).cellDiam := by
  obtain ⟨z, hz⟩ : ∃ z : E, ∀ x ∈ M.domain, dist x z ≤ D := by
    rcases M.domain.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact ⟨0, by simp [h]⟩
    exact ⟨z, fun _ hx ↦ Metric.dist_le_diam_of_mem M.isCompact_domain.isBounded hx hz⟩
  let F i a := ∫ x in ((M.cell i).faceOpposite a).closedInterior,
    ⟪id x - z, (M.cell i).facetNormal a⟫ ∂μHE[d - 1]
  refine ⟨F, fun i ↦ ?_, fun i a j b hn ↦ ?_, fun i a ↦ ?_⟩
  · have ht (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦ id y - z) x) = d := by
      rw [fderiv_sub_const (f := id), fderiv_id, ContinuousLinearMap.coe_id,
        LinearMap.trace_id, finrank_euclideanSpace_fin]
    dsimp only [F]
    rw [← (M.cell i).setIntegral_trace_fderiv_eq_sum_setIntegral_inner
      finrank_euclideanSpace_fin (u := fun x ↦ id x - z) (fun _ _ ↦ by fun_prop)]
    simp_rw [ht]
    rw [setIntegral_const, smul_eq_mul, mul_comm,
      (M.cell i).volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]
  · simp only [F, M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn,
      M.facetNormal_eq_neg_of_neighborFacet_eq_some hn, inner_neg_right, integral_neg, neg_neg]
  · let K := M.cell i
    have hh : K.cellDiam ≤ |σ| * K.height a := by
      refine (hσ i).trans (mul_le_mul (le_abs_self _) ?_ K.cellInball_pos.le (abs_nonneg _))
      rw [K.cellInball_def]
      exact K.two_mul_inradius_le_height a
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := D)
      (Measure.euclideanHausdorffMeasure_lt_top_iff.2
        ((K.faceOpposite a).hausdorffMeasure_closedInterior_lt_top le_rfl)) ?_).trans ?_
    · intro x hx
      refine (norm_inner_le_norm _ _).trans ?_
      rw [id_eq, K.norm_facetNormal, mul_one, ← dist_eq_norm]
      exact hz _ (M.closedInterior_subset_domain i
        (K.closedInterior_faceOpposite_subset_closedInterior a hx))
    rw [← (K.faceOpposite a).volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      le_div_iff₀ K.cellDiam_pos, K.volume_eq a]
    calc
      _ ≤ D * (K.faceOpposite a).volume * (|σ| * K.height a) := by gcongr
      _ = _ := by field_simp [NeZero.ne (d : ℝ)]

-- The cross term costs a quarter of the cell mass per incident facet.
private theorem radial_flux_mul_sub_sq_le (i : Fin M.numCells) {B f : ℝ}
    (hf : |f| ≤ B * D * (M.cell i).volume / (M.cell i).cellDiam) (x y : ℝ) :
    f * (x ^ 2 - y ^ 2) ≤ (M.cell i).volume * x ^ 2 / 4 +
      (4 * B ^ 2 + B) * D ^ 2 * ((M.cell i).volume / (M.cell i).cellDiam ^ 2) * (x - y) ^ 2 := by
  let K := M.cell i
  have hh : K.cellDiam ≤ D := K.cellDiam_def.trans_le
    (Metric.diam_mono (M.closedInterior_subset_domain i) M.isCompact_domain.isBounded)
  have hv := K.volume_pos
  have hd := K.cellDiam_pos
  have hB := (abs_nonneg f).trans hf
  calc
    _ ≤ |f| * (2 * |x| * |x - y| + (x - y) ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, show x ^ 2 - y ^ 2 = 2 * x * (x - y) - (x - y) ^ 2 by ring]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (x - y))]
    _ ≤ B * D * K.volume / K.cellDiam * (2 * |x| * |x - y|) +
        B * D * K.volume / K.cellDiam * (D / K.cellDiam) * (x - y) ^ 2 := by
      rw [mul_add]
      have h₁ := (one_le_div hd).mpr hh
      exact add_le_add (mul_le_mul_of_nonneg_right hf (by positivity))
        (mul_le_mul_of_nonneg_right (hf.trans (le_mul_of_one_le_right hB h₁)) (sq_nonneg _))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (two_mul_le_add_sq (|x| / 2) (2 * B * D / K.cellDiam * |x - y|)) hv.le
      rw [div_pow, mul_pow, sq_abs, sq_abs] at h
      convert! add_le_add_left h
        (B * D * K.volume / K.cellDiam * (D / K.cellDiam) * (x - y) ^ 2) using 1 <;> ring

-- On each interior facet only one orientation needs the flux estimate.
private theorem sum_radial_flux_le (m : Fin M.numCells → ℝ)
    (F : Fin M.numCells → Fin (d + 1) → ℝ)
    (hn : ∀ i a j b, M.neighborFacet i a = some (j, b) → F i a = -F j b)
    {B : ℝ} (hf : ∀ i a, |F i a| ≤ B * D * (M.cell i).volume / (M.cell i).cellDiam) :
    let w := fun i ↦ (M.cell i).volume / (M.cell i).cellDiam ^ 2
    let J := fun i a ↦ (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j)) *
      (m i - (M.neighbor i a).elim 0 m) ^ 2
    ∑ i, ∑ a, (F i a * m i ^ 2 - (M.cell i).volume * m i ^ 2 / 4 -
      (4 * B ^ 2 + B) * D ^ 2 * J i a) ≤ 0 := by
  intro w J
  let C := (4 * B ^ 2 + B) * D ^ 2
  let T := fun p : Fin M.numCells × Fin (d + 1) ↦ F p.1 p.2 * m p.1 ^ 2 -
    (M.cell p.1).volume * m p.1 ^ 2 / 4 - C * J p.1 p.2
  have hJ (i a) : 0 ≤ C * J i a := by
    have hd := (M.cell i).cellDiam_pos
    have hD := hd.trans_le ((M.cell i).cellDiam_def.trans_le
      (Metric.diam_mono (M.closedInterior_subset_domain i) M.isCompact_domain.isBounded))
    have hB := (abs_nonneg _).trans (hf i a)
    rw [le_div_iff₀ hd, zero_mul] at hB
    have := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hB (M.cell i).volume_pos) hD
    have hw (j) : 0 ≤ w j := div_nonneg (M.cell j).volume_pos.le (sq_nonneg _)
    refine mul_nonneg (by unfold C; positivity) (mul_nonneg ?_ (sq_nonneg _))
    cases M.neighbor i a with
    | none => exact hw i
    | some j => exact le_min (hw i) (hw j)
  have hpair (i a j b) (h : M.neighborFacet i a = some (j, b)) (hw : w i ≤ w j) :
      T (i, a) + T (j, b) ≤ 0 := by
    have h₁ : F i a * (m i ^ 2 - m j ^ 2) ≤ (M.cell i).volume * m i ^ 2 / 4 + C * J i a := by
      simpa only [J, neighbor_def, h, Option.map_some, Option.elim_some, min_eq_left hw,
        C, w, mul_assoc] using M.radial_flux_mul_sub_sq_le i (hf i a) (m i) (m j)
    dsimp only [T]
    rw [hn i a j b h] at h₁ ⊢
    linarith only [h₁, hJ j b, mul_nonneg (M.cell j).volume_pos.le (sq_nonneg (m j))]
  rw [← Fintype.sum_prod_type' (fun i a ↦ T (i, a)), ← M.sum_elim_neighborFacet_mean T]
  refine Finset.sum_nonpos fun ⟨i, a⟩ _ ↦ ?_
  dsimp only
  cases h : M.neighborFacet i a with
  | none =>
    simp only [Option.elim_none, T, J, neighbor_def, h, Option.map_none, sub_zero, C, w]
    have h₁ := M.radial_flux_mul_sub_sq_le i (hf i a) (m i) 0
    simp only [zero_pow two_ne_zero, sub_zero] at h₁
    linarith only [h₁]
  | some p =>
    obtain ⟨j, b⟩ := p
    refine div_nonpos_of_nonpos_of_nonneg ?_ two_pos.le
    rcases le_total (w i) (w j) with hw | hw
    · exact hpair i a j b h hw
    · rw [add_comm]
      exact hpair j b i a (M.neighborFacet_eq_some_symm h) hw

/-- **Discrete Poincaré inequality for cell values.** The L² mass is bounded by the
weighted squared jumps times the squared domain diameter, with a constant depending
only on dimension and shape regularity. Boundary facets use exterior value zero. -/
theorem sum_volume_mul_sq_le_mul_sum_jump_sq {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (m : Fin M.numCells → ℝ) :
    let B := (d : ℝ) * |σ|
    let w := fun i ↦ (M.cell i).volume / (M.cell i).cellDiam ^ 2
    ∑ i, (M.cell i).volume * m i ^ 2 ≤ 2 * (4 * B ^ 2 + B) * D ^ 2 *
      ∑ i, ∑ a, (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j)) *
        (m i - (M.neighbor i a).elim 0 m) ^ 2 := by
  intro B w
  obtain ⟨F, hs, hn, hf⟩ := M.exists_radial_flux hσ
  have h := M.sum_radial_flux_le m F hn hf
  have hmass := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (M.cell i).volume_pos.le (sq_nonneg (m i))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_assoc, ← Finset.mul_sum, ← Finset.sum_div] at h
  dsimp only [w, B]
  linarith only [h, mul_le_mul_of_nonneg_right hd hmass]

/-- **Discrete Poincaré inequality with cell oscillations.** For any L² function
given by representatives on the cells, control the cell means by their jumps and
retain the squared fluctuations about those means with their local weights. -/
theorem norm_sq_le_sum_jump_sq_add_sum_oscillation {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    {q : Lp ℝ 2 (volume.restrict M.domainOpens)} {u : Fin M.numCells → E → ℝ}
    (hu : ∀ i, ⇑q =ᵐ[volume.restrict (M.cell i).closedInterior] u i) :
    let B := (d : ℝ) * |σ|
    let w := fun i ↦ (M.cell i).volume / (M.cell i).cellDiam ^ 2
    let m := fun i ↦ ⨍ x in (M.cell i).closedInterior, u i x
    ‖q‖ ^ 2 ≤ 2 * (4 * B ^ 2 + B) * D ^ 2 *
      (∑ i, ∑ a, (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j)) *
        (m i - (M.neighbor i a).elim 0 m) ^ 2) +
      D ^ 2 * ∑ i, ((M.cell i).cellDiam ^ 2)⁻¹ *
        ∫ x in (M.cell i).closedInterior, (u i x - m i) ^ 2 := by
  intro B w m
  refine le_trans ?_ (add_le_add_left (M.sum_volume_mul_sq_le_mul_sum_jump_sq hσ m) _)
  rw [← real_inner_self_eq_norm_sq, M.inner_eq_sum_setIntegral_mul hu hu,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let K := M.cell i
  have hfin : volume K.closedInterior ≠ ⊤ := K.isCompact_closedInterior.measure_lt_top.ne
  have hi := ((Lp.memLp q).mono_measure (M.restrict_closedInterior_le i)).ae_eq (hu i)
  have he := setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hfin
    (hi.integrableOn_of_subset one_le_two subset_rfl hfin)
    (hi.integrableOn_norm_sub_sq_of_subset subset_rfl hfin 0)
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at he
  rw [← K.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin, add_comm] at he
  simp only [← sq]
  rw [he, ← mul_assoc (D ^ 2)]
  have hd : K.cellDiam ≤ D := K.cellDiam_def.trans_le
    (Metric.diam_mono (M.closedInterior_subset_domain i) M.isCompact_domain.isBounded)
  gcongr 1
  refine le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  rw [← div_eq_mul_inv, one_le_div (sq_pos_of_pos K.cellDiam_pos)]
  exact pow_le_pow_left₀ K.cellDiam_nonneg hd 2

end TauCeti.SimplicialMesh
