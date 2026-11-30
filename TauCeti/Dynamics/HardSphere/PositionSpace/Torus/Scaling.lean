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
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Haar

/-!
# Scaling of lattice tori

Let `L` and `L'` be full lattices in `ℝ^d` with `L' = c L` for some `c > 0`. Multiplication by
`c` on `ℝ^d` descends to an isomorphism of topological additive groups
`TauCeti.HardSphere.LatticeTorus.scale : ℝ^d / L ≃ₜ+ ℝ^d / L'` which multiplies the quotient
norm, hence all distances, by `c` (`TauCeti.HardSphere.LatticeTorus.norm_scale`, `dist_scale`),
and the lattice Haar measure by `c^d` (`TauCeti.HardSphere.LatticeTorus.volume_eq_smul_map_scale`).

The measure statement follows from the uniqueness of Haar measures on the compact group
`ℝ^d / L'`, comparing the two measures on the image of a small ball, on which the covering maps are
injective.

## Main definitions

* `TauCeti.HardSphere.LatticeTorus.scale`: the scaling isomorphism `ℝ^d / L ≃ₜ+ ℝ^d / (c L)`.

## Main results

* `TauCeti.HardSphere.LatticeTorus.scale_coe`: it is induced by multiplication by `c`.
* `TauCeti.HardSphere.LatticeTorus.norm_scale`, `dist_scale`: it multiplies distances by `c`.
* `TauCeti.HardSphere.LatticeTorus.volume_eq_smul_map_scale`: it multiplies the measure by `c^d`.
-/

public noncomputable section

open Module Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace TauCeti.HardSphere.LatticeTorus

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} (L L' : Submodule ℤ E[d]) {c : ℝ} (hc : 0 < c)
  (hL : ∀ x, x ∈ L' ↔ c⁻¹ • x ∈ L)

include hc hL in
/-- The image of `L` under multiplication by `c` is `L'`. -/
theorem map_smul_eq : L.toAddSubgroup.map
    ((LinearEquiv.smulOfNeZero ℝ E[d] c hc.ne').toAddEquiv : E[d] →+ E[d]) = L'.toAddSubgroup := by
  ext x
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, AddMonoidHom.coe_ofClass,
    LinearEquiv.coe_toAddEquiv, hL]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change c⁻¹ • c • y ∈ L
    rwa [inv_smul_smul₀ hc.ne']
  · intro hx
    exact ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc.ne' x⟩

include hc hL in
/-- As sets, `L' = c • L`. -/
theorem coe_eq_smul : (L' : Set E[d]) = c • (L : Set E[d]) := by
  ext x
  rw [SetLike.mem_coe, hL, mem_smul_set_iff_inv_smul_mem₀ hc.ne', SetLike.mem_coe]

/-- The scaling isomorphism `ℝ^d / L ≃+ ℝ^d / L'` induced by multiplication by `c`. -/
@[expose] def scaleAddEquiv : LatticeTorus L ≃+ LatticeTorus L' :=
  QuotientAddGroup.congr _ _ (LinearEquiv.smulOfNeZero ℝ E[d] c hc.ne').toAddEquiv
    (map_smul_eq L L' hc hL)

/-- The scaling isomorphism maps the class of `a` to the class of `c • a`. -/
theorem scaleAddEquiv_coe (a : E[d]) :
    scaleAddEquiv L L' hc hL (a : E[d] ⧸ L.toAddSubgroup) =
      ((c • a : E[d]) : E[d] ⧸ L'.toAddSubgroup) :=
  rfl

/-- The scaling isomorphism multiplies the quotient norm by `c`. -/
theorem norm_scaleAddEquiv (x : LatticeTorus L) : ‖scaleAddEquiv L L' hc hL x‖ = c * ‖x‖ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖scaleAddEquiv L L' hc hL (a : E[d] ⧸ L.toAddSubgroup)‖ =
    c * ‖(a : E[d] ⧸ L.toAddSubgroup)‖
  rw [scaleAddEquiv_coe]
  change ‖((c • a : E[d]) : E[d] ⧸ L'.toAddSubgroup)‖ = c * ‖(a : E[d] ⧸ L.toAddSubgroup)‖
  rw [QuotientAddGroup.norm_mk, QuotientAddGroup.norm_mk, Submodule.coe_toAddSubgroup,
    Submodule.coe_toAddSubgroup, coe_eq_smul L L' hc hL, infDist_smul₀, Real.norm_of_nonneg hc.le]

variable [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L']

/-- **Scaling of lattice tori.** If `L' = c L` with `c > 0`, multiplication by `c` induces an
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
theorem scale_coe (a : E[d]) :
    scale L L' hc hL (a : E[d] ⧸ L.toAddSubgroup) = ((c • a : E[d]) : E[d] ⧸ L'.toAddSubgroup) :=
  scaleAddEquiv_coe L L' hc hL a

/-- The scaling isomorphism multiplies the quotient norm by `c`. -/
theorem norm_scale (x : LatticeTorus L) : ‖scale L L' hc hL x‖ = c * ‖x‖ :=
  norm_scaleAddEquiv L L' hc hL x

/-- The scaling isomorphism multiplies distances by `c`. -/
theorem dist_scale (x y : LatticeTorus L) :
    dist (scale L L' hc hL x) (scale L L' hc hL y) = c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_scale]

include hc hL in
omit [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] in
/-- On a ball of radius below the injectivity radius of `L`, the covering map of `L` is injective,
and that of `L' = c L` is injective on the scaled ball. -/
private theorem injOn_ball {r : ℝ} (hr : ENNReal.ofReal r < injectivityRadius L) :
    InjOn (QuotientAddGroup.mk' L.toAddSubgroup) (ball (0 : E[d]) r) ∧
      InjOn (QuotientAddGroup.mk' L'.toAddSubgroup) (c • ball (0 : E[d]) r) := by
  have hB : InjOn (QuotientAddGroup.mk' L.toAddSubgroup) (ball (0 : E[d]) r) := by
    intro a ha b hb hab
    have hmem {z : E[d]} (hz : z ∈ ball (0 : E[d]) r) :
        z ∈ {a | ENNReal.ofReal ‖a‖ < injectivityRadius L} :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hz).le) hr
    exact injOn_mk L (hmem ha) (hmem hb)
      ((mk_eq_mk_iff L).2 (QuotientAddGroup.eq_iff_sub_mem.1 hab))
  refine ⟨hB, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hsub := (hL _).1 (QuotientAddGroup.eq_iff_sub_mem.1 hab)
  rw [← smul_sub, inv_smul_smul₀ hc.ne'] at hsub
  exact congrArg (c • ·) (hB ha hb (QuotientAddGroup.eq_iff_sub_mem.2 hsub))

/-- **The scaling isomorphism multiplies the measure by `c^d`**: the lattice Haar measure of
`ℝ^d / (c L)` is `c^d` times the image of that of `ℝ^d / L`. -/
theorem volume_eq_smul_map_scale [IsZLattice ℝ L'] :
    (volume : Measure (LatticeTorus L')) =
      ENNReal.ofReal (c ^ d) • Measure.map (scale L L' hc hL) volume := by
  have : (volume : Measure (LatticeTorus L)).IsAddHaarMeasure :=
    inferInstanceAs (ZLattice.quotientHaar L volume).IsAddHaarMeasure
  have : (volume : Measure (LatticeTorus L')).IsAddHaarMeasure :=
    inferInstanceAs (ZLattice.quotientHaar L' volume).IsAddHaarMeasure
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
  set U := QuotientAddGroup.mk' L'.toAddSubgroup '' (c • B)
  have hUm : MeasurableSet U := by
    have hUo : IsOpen U := by
      simpa [U] using QuotientAddGroup.isOpenMap_coe (N := L'.toAddSubgroup) _
        (isOpen_ball.smul₀ hc.ne')
    exact hUo.measurableSet
  have hpre : scale L L' hc hL ⁻¹' U = QuotientAddGroup.mk' L.toAddSubgroup '' B := by
    have himage : scale L L' hc hL '' (QuotientAddGroup.mk' L.toAddSubgroup '' B) = U := by
      simp only [U, image_image, ← image_smul]
      exact image_congr fun a _ ↦ scale_coe L L' hc hL a
    rw [← himage, preimage_image_eq _ (scale L L' hc hL).injective]
  have h₂ : (volume : Measure (LatticeTorus L')) U = ENNReal.ofReal (c ^ d) * volume B := by
    change ZLattice.quotientHaar L' volume U = _
    rw [L'.quotientHaar_image_mk hcBm hcB, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hc d)]
  have h₁ : Measure.map (scale L L' hc hL) volume U = volume B := by
    rw [Measure.map_apply hs hUm, hpre]
    exact L.quotientHaar_image_mk hBm hB
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume 0 (ENNReal.ofReal_pos.1 hr0)).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hkc : (k : ℝ≥0∞) = ENNReal.ofReal (c ^ d) := by
    have h := congrArg (fun μ : Measure (LatticeTorus L') ↦ μ U) hk
    simp only [smul_apply, h₁, h₂, ENNReal.smul_def, smul_eq_mul] at h
    exact ((ENNReal.mul_left_inj hB0 hBtop).1 h).symm
  rw [hk, ← hkc]
  rfl

end TauCeti.HardSphere.LatticeTorus
