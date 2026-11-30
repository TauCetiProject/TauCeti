/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Scaling of lattice tori

Let `L` and `L'` be full lattices in `ℝ^d` with `L' = c • L` for some `c > 0`. Multiplication by
`c` on `ℝ^d` descends to an isomorphism of topological additive groups
`TauCeti.HardSphere.LatticeTorus.scale : ℝ^d / L ≃ₜ+ ℝ^d / L'` which multiplies the quotient
norm, hence all distances, by `c` (`TauCeti.HardSphere.LatticeTorus.norm_scale`, `dist_scale`),
and the lattice Haar measure by `c^d` (`TauCeti.HardSphere.LatticeTorus.volume_eq_smul_map_scale`).

The measure statement follows from the uniqueness of Haar measures on the compact group
`ℝ^d / L'`, comparing the two measures on the image of a small ball, on which the covering maps are
injective.

## Main definitions

* `TauCeti.HardSphere.LatticeTorus.scale`: the scaling isomorphism `ℝ^d / L ≃ₜ+ ℝ^d / (c • L)`.

## Main results

* `TauCeti.HardSphere.LatticeTorus.scale_mk`, `scale_symm_mk`: it is induced by multiplication
  by `c`, and its inverse by multiplication by `c⁻¹`.
* `TauCeti.HardSphere.LatticeTorus.norm_scale`, `dist_scale`: it multiplies distances by `c`.
* `TauCeti.HardSphere.LatticeTorus.volume_eq_smul_map_scale`: it multiplies the measure by `c^d`.
-/

public noncomputable section

open Module Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace TauCeti.HardSphere.LatticeTorus

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} (L L' : Submodule ℤ E[d]) {c : ℝ} (hc : 0 < c) (hL : L' = c • L)

include hc hL in
/-- `c • a` lies in `L' = c • L` exactly when `a` lies in `L`. -/
private theorem smul_mem_iff (a : E[d]) : c • a ∈ L' ↔ a ∈ L := by
  rw [← SetLike.mem_coe, hL, Submodule.coe_pointwise_smul, Set.smul_mem_smul_set_iff₀ hc.ne',
    SetLike.mem_coe]

include hL in
/-- The scaling isomorphism `ℝ^d / L ≃+ ℝ^d / L'` induced by multiplication by `c`. -/
private def scaleAddEquiv : LatticeTorus L ≃+ LatticeTorus L' :=
  QuotientAddGroup.congr _ _ (LinearEquiv.smulOfNeZero ℝ E[d] c hc.ne').toAddEquiv <| by
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, AddMonoidHom.coe_ofClass,
      LinearEquiv.coe_toAddEquiv]
    refine ⟨?_, fun hx ↦ ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc.ne' x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (smul_mem_iff L L' hc hL y).2 hy
    · rwa [← smul_mem_iff L L' hc hL, smul_inv_smul₀ hc.ne']

/-- The scaling isomorphism maps the class of `a` to the class of `c • a`. -/
private theorem scaleAddEquiv_mk (a : E[d]) :
    scaleAddEquiv L L' hc hL (mk L a) = mk L' (c • a) := by
  -- Mathlib has no additive `QuotientGroup.congr_mk`; `QuotientAddGroup.congr` computes by `rfl`.
  rw [coe_mk, coe_mk]
  rfl

/-- The scaling isomorphism multiplies the quotient norm by `c`. -/
private theorem norm_scaleAddEquiv (x : LatticeTorus L) :
    ‖scaleAddEquiv L L' hc hL x‖ = c * ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with | H a => ?_
  rw [← coe_mk, scaleAddEquiv_mk, coe_mk, coe_mk, QuotientAddGroup.norm_mk,
    QuotientAddGroup.norm_mk, Submodule.coe_toAddSubgroup, Submodule.coe_toAddSubgroup, hL,
    Submodule.coe_pointwise_smul, infDist_smul₀, Real.norm_of_nonneg hc.le]

variable [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L']

/-- **Scaling of lattice tori.** If `L' = c • L` with `c > 0`, multiplication by `c` induces an
isomorphism of topological additive groups `ℝ^d / L ≃ₜ+ ℝ^d / L'`, which multiplies distances by
`c` (`dist_scale`) and the measure by `c^d` (`volume_eq_smul_map_scale`). -/
def scale : LatticeTorus L ≃ₜ+ LatticeTorus L' :=
  have hcont : Continuous (scaleAddEquiv L L' hc hL) :=
    AddMonoidHomClass.continuous_of_bound (scaleAddEquiv L L' hc hL) c fun x ↦
      (norm_scaleAddEquiv L L' hc hL x).le
  { scaleAddEquiv L L' hc hL with
    continuous_toFun := hcont
    continuous_invFun := (hcont.homeoOfEquivCompactToT2
      (f := (scaleAddEquiv L L' hc hL).toEquiv)).symm.continuous }

/-- The scaling isomorphism maps the class of `a` to the class of `c • a`. -/
@[simp]
theorem scale_mk (a : E[d]) : scale L L' hc hL (mk L a) = mk L' (c • a) :=
  scaleAddEquiv_mk L L' hc hL a

/-- The inverse of the scaling isomorphism maps the class of `a` to the class of `c⁻¹ • a`. -/
@[simp]
theorem scale_symm_mk (a : E[d]) : (scale L L' hc hL).symm (mk L' a) = mk L (c⁻¹ • a) := by
  rw [ContinuousAddEquiv.symm_apply_eq, scale_mk, smul_inv_smul₀ hc.ne']

/-- The scaling isomorphism multiplies the quotient norm by `c`. -/
@[simp]
theorem norm_scale (x : LatticeTorus L) : ‖scale L L' hc hL x‖ = c * ‖x‖ :=
  norm_scaleAddEquiv L L' hc hL x

/-- The scaling isomorphism multiplies distances by `c`. -/
@[simp]
theorem dist_scale (x y : LatticeTorus L) :
    dist (scale L L' hc hL x) (scale L L' hc hL y) = c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_scale]

include hc hL in
omit [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] in
/-- On a ball of radius below the injectivity radius of `L`, the covering map of `L` is injective,
and that of `L' = c • L` is injective on the scaled ball. -/
private theorem injOn_ball {r : ℝ} (hr : ENNReal.ofReal r < injectivityRadius L) :
    InjOn (mk L) (ball (0 : E[d]) r) ∧ InjOn (mk L') (c • ball (0 : E[d]) r) := by
  have hB : InjOn (mk L) (ball (0 : E[d]) r) := (injOn_mk L).mono fun z hz ↦
    (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hz).le).trans_lt hr
  refine ⟨hB, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [mk_eq_mk_iff, ← smul_sub, smul_mem_iff L L' hc hL, ← mk_eq_mk_iff] at hab
  rw [hB ha hb hab]

/-- **The scaling isomorphism multiplies the measure by `c^d`**: the lattice Haar measure of
`ℝ^d / (c • L)` is `c^d` times the image of that of `ℝ^d / L`. -/
theorem volume_eq_smul_map_scale [IsZLattice ℝ L'] :
    (volume : Measure (LatticeTorus L')) =
      ENNReal.ofReal (c ^ d) • Measure.map (scale L L' hc hL) volume := by
  have := FlatPositionSpace.isAddHaarMeasure_volume (d := d) (X := LatticeTorus L)
  have := FlatPositionSpace.isAddHaarMeasure_volume (d := d) (X := LatticeTorus L')
  have hs : Measurable (scale L L' hc hL) := (scale L L' hc hL).continuous.measurable
  obtain ⟨k, hk⟩ : ∃ k : NNReal, (volume : Measure (LatticeTorus L')) =
      k • Measure.map (scale L L' hc hL) volume :=
    ⟨_, Measure.isAddInvariant_eq_smul_of_compactSpace _ _⟩
  -- A ball `B` on which the covering map of `L` is injective; that of `L'` is injective on `c • B`.
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (injectivityRadius_pos L)
  set B : Set E[d] := ball 0 r
  obtain ⟨hB, hcB⟩ := injOn_ball L L' hc hL hr
  have hBm : MeasurableSet B := measurableSet_ball
  have hcBm : MeasurableSet (c • B) := (isOpen_ball.smul₀ hc.ne').measurableSet
  set U := mk L' '' (c • B)
  have hUm : MeasurableSet U := by
    simpa only [U, coe_mk] using (QuotientAddGroup.isOpenMap_coe (N := L'.toAddSubgroup) _
      (isOpen_ball.smul₀ hc.ne')).measurableSet
  have hpre : scale L L' hc hL ⁻¹' U = mk L '' B := by
    have himage : scale L L' hc hL '' (mk L '' B) = U := by
      simp only [U, image_image, ← image_smul, scale_mk]
    rw [← himage, preimage_image_eq _ (scale L L' hc hL).injective]
  have h₂ : (volume : Measure (LatticeTorus L')) U = ENNReal.ofReal (c ^ d) * volume B := by
    rw [volume_image_mk L' hcBm hcB, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hc d)]
  have h₁ : Measure.map (scale L L' hc hL) volume U = volume B := by
    rw [Measure.map_apply hs hUm, hpre, volume_image_mk L hBm hB]
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume 0 (ENNReal.ofReal_pos.1 hr0)).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hkc : (k : ℝ≥0∞) = ENNReal.ofReal (c ^ d) := by
    have h := congrArg (fun μ : Measure (LatticeTorus L') ↦ μ U) hk
    simp only [smul_apply, h₁, h₂, ENNReal.smul_def, smul_eq_mul] at h
    exact ((ENNReal.mul_left_inj hB0 hBtop).1 h).symm
  rw [hk, ENNReal.smul_def, hkc]

end TauCeti.HardSphere.LatticeTorus
