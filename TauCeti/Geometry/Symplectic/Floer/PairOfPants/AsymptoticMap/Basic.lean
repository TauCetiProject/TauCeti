/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Compact
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The space of maps of the pair of pants asymptotic to three loops

Let `S = ℂ ∖ {0, 1}` be the pair of pants, with the positive end charts `φ'_q(s, t)` of its ends
`q = 0, 1, ∞`, and let `y_q` be loops in a normed space `V`. This file studies the `C¹` maps
`u : S → V` for which `u ∘ φ'_q(s, ·)` converges to `y_q` as `s → ∞`, together with its first
derivatives, uniformly in `t` (`TauCeti.Floer.PairOfPantsAsymptoticMap`). If there is such a map,
the loops `y_q` are `C¹` (`TauCeti.Floer.PairOfPantsAsymptoticMap.contDiff_end`) and have period one
(`TauCeti.Floer.PairOfPantsAsymptoticMap.periodic_end`). These are the maps along which the
linearized Floer operator is Fredholm when the loops `y_q` are nondegenerate orbits; they need not
solve the Floer equation, and the Floer pairs of pants with ends `y_q` are among them.

The space of these maps carries the topology of uniform convergence on `S` of `u` and of its
derivative measured in the cylindrical metric `ρ (ds² + dt²)`, for the cylindrical weight `ρ` of `S`
(`TauCeti.Floer.cylindricalWeight`), which controls the coefficients of the linearized operator. If
it is not empty it is contractible, since the segment between two such maps consists of such maps
(`TauCeti.Floer.PairOfPantsAsymptoticMap.contractibleSpace`). The maps which are equal to `y_q(t)`
far out on every end are dense
(`TauCeti.Floer.PairOfPantsAsymptoticMap.dense_setOfPred_forall_positiveEndChart_eq`).

## Main definitions

* `TauCeti.Floer.PairOfPantsAsymptoticMap y`: the maps, with their topology.
* `TauCeti.Floer.PairOfPantsAsymptoticMap.lineMap`: the points of the line through two maps.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on the spaces of maps with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the maps of surfaces with cylindrical ends.

## Provenance

The structure of asymptotic maps, its topology, the lines `lineMap` with their continuity and the
contraction are adapted from the formalization for the cylinder in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Basic`.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped unitInterval

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **maps of the pair of pants asymptotic to the loops `y_q`**: the maps `u`, `C¹` on the pair
of pants `S = ℂ ∖ {0, 1}` and zero at the punctures, whose readings `u ∘ φ'_q` in the positive end
charts of the three ends converge to `y_q(t)` in `C¹` as `s → ∞`, uniformly in `t`. The values at
the punctures are fixed so that a map is determined by its values on `S`. -/
structure PairOfPantsAsymptoticMap (y : Puncture → ℝ → V) where
  /-- The underlying map of the plane. -/
  toFun : ℝ × ℝ → V
  /-- The map is `C¹` on the pair of pants. -/
  contDiffOn' : ContDiffOn ℝ 1 toFun thricePuncturedSphereReal
  /-- The map is zero at the punctures. -/
  apply_of_notMem' : ∀ z ∉ thricePuncturedSphereReal, toFun z = 0
  /-- The loops of the map converge uniformly to `y_q` along the end `q`. -/
  tendstoUniformly' : ∀ q, TendstoUniformly (fun s t ↦ toFun (positiveEndChart q (s, t))) (y q)
    atTop
  /-- The derivative of the map in the end chart of `q` converges uniformly to that of
  `(s, t) ↦ y_q(t)`. -/
  tendstoUniformly_fderiv' : ∀ q, TendstoUniformly
    (fun s t ↦ fderiv ℝ (toFun ∘ positiveEndChart q) (s, t))
    (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) t)) atTop

namespace PairOfPantsAsymptoticMap

variable {y : Puncture → ℝ → V}

instance : FunLike (PairOfPantsAsymptoticMap y) (ℝ × ℝ) V where
  coe := toFun
  coe_injective u v h := by cases u; cases v; congr

/-- The function underlying an asymptotic map given by its fields. -/
@[simp]
theorem coe_mk (u : ℝ × ℝ → V) (h₁ h₂ h₃ h₄) :
    ⇑(⟨u, h₁, h₂, h₃, h₄⟩ : PairOfPantsAsymptoticMap y) = u :=
  (rfl)

variable (u : PairOfPantsAsymptoticMap y)

/-- An asymptotic map is `C¹` on the pair of pants. -/
theorem contDiffOn : ContDiffOn ℝ 1 u thricePuncturedSphereReal := u.contDiffOn'

/-- An asymptotic map is zero at the punctures. -/
theorem apply_of_notMem {z : ℝ × ℝ} (hz : z ∉ thricePuncturedSphereReal) : u z = 0 :=
  u.apply_of_notMem' z hz

/-- Asymptotic maps which agree on the pair of pants are equal. -/
@[ext]
theorem ext {u v : PairOfPantsAsymptoticMap y} (h : ∀ z ∈ thricePuncturedSphereReal, u z = v z) :
    u = v :=
  DFunLike.ext _ _ fun z ↦ by
    by_cases hz : z ∈ thricePuncturedSphereReal
    · exact h z hz
    · rw [u.apply_of_notMem hz, v.apply_of_notMem hz]

/-- The loops of an asymptotic map converge uniformly to `y_q` along the end `q`. -/
theorem tendstoUniformly (q : Puncture) :
    TendstoUniformly (fun s t ↦ u (positiveEndChart q (s, t))) (y q) atTop :=
  u.tendstoUniformly' q

/-- The derivative of an asymptotic map in the end chart of `q` converges uniformly to that of
`(s, t) ↦ y_q(t)`. -/
theorem tendstoUniformly_fderiv (q : Puncture) :
    TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t))
      (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) t)) atTop :=
  u.tendstoUniformly_fderiv' q

/-- An asymptotic map is `C¹` at the points of the pair of pants. -/
theorem contDiffAt {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
  u.contDiffOn.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)

/-- An asymptotic map is differentiable at the points of the pair of pants. -/
theorem differentiableAt {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    DifferentiableAt ℝ u z :=
  (u.contDiffAt hz).differentiableAt one_ne_zero

/-- An asymptotic map, read in the positive end chart of an end, is differentiable at positive
heights. -/
theorem differentiableAt_comp_positiveEndChart (q : Puncture) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ :=
  (u.differentiableAt (positiveEndChart_mem_thricePuncturedSphereReal hζ)).comp ζ
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)

/-! ### The asymptotic loops -/

include u in
/-- The asymptotic loops are differentiable. -/
theorem hasDerivAt_end (q : Puncture) (t : ℝ) : HasDerivAt (y q) (deriv (y q) t) t := by
  have h : TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart q) (s, t) (0, 1))
      (deriv (y q)) atTop := by
    simpa [comp_def] using
      (ContinuousLinearMap.apply ℝ V ((0 : ℝ), (1 : ℝ))).uniformContinuous.comp_tendstoUniformly
        (u.tendstoUniformly_fderiv q)
  refine hasDerivAt_of_tendstoUniformly h ?_ (fun t ↦ (u.tendstoUniformly q).tendsto_at t) t
  filter_upwards [eventually_gt_atTop 0] with s hs t
  exact (u.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

include u in
/-- The asymptotic loops are continuous. -/
theorem continuous_end (q : Puncture) : Continuous (y q) :=
  continuous_iff_continuousAt.2 fun t ↦ (u.hasDerivAt_end q t).continuousAt

include u in
/-- The asymptotic loops have period one. -/
theorem periodic_end (q : Puncture) : Periodic (y q) 1 :=
  .of_tendsto (.of_forall fun s t ↦ congrArg u (positiveEndChart_add_one q s t))
    (u.tendstoUniformly q).tendsto_at

include u in
/-- The derivatives of the asymptotic loops are continuous. -/
theorem continuous_deriv_end (q : Puncture) : Continuous (deriv (y q)) := by
  have h : Continuous fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) t) := by
    refine (u.tendstoUniformly_fderiv q).continuous (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact ((u.contDiffOn.comp_positiveEndChart q).continuousOn_fderiv_of_isOpen
      (isOpen_Ioi.prod isOpen_univ) le_rfl).comp_continuous (Continuous.prodMk_right s)
        fun _ ↦ ⟨hs, mem_univ _⟩
  simpa using h.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ))))

include u in
/-- The asymptotic loops are `C¹`. -/
theorem contDiff_end (q : Puncture) : ContDiff ℝ 1 (y q) :=
  contDiff_one_iff_deriv.2
    ⟨fun t ↦ (u.hasDerivAt_end q t).differentiableAt, u.continuous_deriv_end q⟩

/-! ### Bounds -/

/-- An asymptotic map is bounded on the pair of pants, and so is its derivative in the cylindrical
metric. -/
theorem exists_forall_norm_le : ∃ C, ∀ z ∈ thricePuncturedSphereReal,
    ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)‖ ≤ C := by
  -- The values of `u` and of its asymptotic loops form a compact set.
  obtain ⟨C₀, hC₀⟩ := (isCompact_image_union_iUnion_image_of_tendsto_positiveEndChart
    u.contDiffOn.continuousOn (fun q ↦ (u.continuous_end q).continuousOn) fun q t _ ↦
      tendsto_prod_of_tendstoUniformlyOn_Icc (u := u ∘ positiveEndChart q) one_pos
        (fun s t ↦ congrArg u (positiveEndChart_add_one q s t)) (u.continuous_end q)
        (u.periodic_end q) (u.tendstoUniformly q).tendstoUniformlyOn t).isBounded.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le u.contDiffOn
    fun q ↦ by
      obtain ⟨C, hC⟩ := (u.periodic_end q).deriv.exists_forall_norm_le one_ne_zero
        (u.continuous_deriv_end q)
      obtain ⟨b, hb⟩ := eventually_atTop.1 <|
        ((u.tendstoUniformly_fderiv q).tendstoUniformlyOn
          (s := univ)).eventually_forall_norm_le_add_one (c := C) fun t _ ↦ by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans (hC t)
      exact ⟨b, C + 1, fun ζ hζ ↦ hb ζ.1 hζ ζ.2 (mem_univ _)⟩
  exact ⟨max C₀ C₁, fun z hz ↦ norm_prod_le_iff.2
    ⟨(hC₀ _ (.inl (mem_image_of_mem u hz))).trans (le_max_left _ _),
      (hC₁ z hz).trans (le_max_right _ _)⟩⟩

/-! ### The topology -/

/-- The topology of uniform convergence on the pair of pants of the maps and of their derivatives
in the cylindrical metric. -/
instance : TopologicalSpace (PairOfPantsAsymptoticMap y) :=
  .induced (fun u ↦ UniformOnFun.ofFun {thricePuncturedSphereReal}
    fun z ↦ (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) inferInstance

/-- Convergence of asymptotic maps is uniform convergence on the pair of pants of the maps and of
their derivatives in the cylindrical metric. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {v : ι → PairOfPantsAsymptoticMap y}
    {u : PairOfPantsAsymptoticMap y} :
    Tendsto v l (𝓝 u) ↔
      TendstoUniformlyOn (fun i z ↦ (v i z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ (v i) z))
        (fun z ↦ (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) l thricePuncturedSphereReal := by
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact forall_mem_singleton

/-! ### Contractibility -/

/-- The point `u + r (v - u)` of the line through two asymptotic maps with the same ends. -/
def lineMap (u v : PairOfPantsAsymptoticMap y) (r : ℝ) : PairOfPantsAsymptoticMap y where
  toFun := u + r • (v - u : ℝ × ℝ → V)
  contDiffOn' := u.contDiffOn.add ((v.contDiffOn.sub u.contDiffOn).const_smul r)
  apply_of_notMem' z hz := by simp [u.apply_of_notMem hz, v.apply_of_notMem hz]
  tendstoUniformly' q := by
    have hu := (u.tendstoUniformly q).tendstoUniformlyOn (s := univ)
    have hv := (v.tendstoUniformly q).tendstoUniformlyOn (s := univ)
    exact tendstoUniformlyOn_univ.1 ((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp)
  tendstoUniformly_fderiv' q := by
    have hu := (u.tendstoUniformly_fderiv q).tendstoUniformlyOn (s := univ)
    have hv := (v.tendstoUniformly_fderiv q).tendstoUniformlyOn (s := univ)
    refine tendstoUniformlyOn_univ.1 (((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp).congr ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs t _
    rw [Pi.add_comp, Pi.smul_comp, Pi.sub_comp]
    exact ContinuousLinearMap.ext fun w ↦ (fderiv_add_smul_sub_apply
      (u.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs)
      (v.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs) r w).symm

/-- The function underlying a point of the line through two asymptotic maps. -/
theorem coe_lineMap (u v : PairOfPantsAsymptoticMap y) (r : ℝ) :
    ⇑(lineMap u v r) = ⇑u + r • (⇑v - ⇑u) :=
  (rfl)

/-- The values of a point of the line through two asymptotic maps. -/
@[simp]
theorem lineMap_apply (u v : PairOfPantsAsymptoticMap y) (r : ℝ) (z : ℝ × ℝ) :
    lineMap u v r z = u z + r • (v z - u z) :=
  (rfl)

/-- The line through `u` and `v` is at `u` for the parameter `0`. -/
@[simp]
theorem lineMap_zero (u v : PairOfPantsAsymptoticMap y) : lineMap u v 0 = u :=
  ext fun z _ ↦ by simp

/-- The line through `u` and `v` is at `v` for the parameter `1`. -/
@[simp]
theorem lineMap_one (u v : PairOfPantsAsymptoticMap y) : lineMap u v 1 = v :=
  ext fun z _ ↦ by simp

/-- The derivative of a point of the line through two asymptotic maps. -/
theorem fderiv_lineMap (u v : PairOfPantsAsymptoticMap y) (r : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    fderiv ℝ (lineMap u v r) z = fderiv ℝ u z + r • (fderiv ℝ v z - fderiv ℝ u z) := by
  rw [coe_lineMap]
  exact ContinuousLinearMap.ext fun w ↦
    fderiv_add_smul_sub_apply (u.differentiableAt hz) (v.differentiableAt hz) r w

/-- The points of the line from a fixed asymptotic map to `v` depend continuously on `v` and on the
parameter in `[0, 1]`. -/
theorem continuous_lineMap (u : PairOfPantsAsymptoticMap y) :
    Continuous fun p : I × PairOfPantsAsymptoticMap y ↦ lineMap u p.2 p.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨r₀, v₀⟩ ↦ tendsto_nhds_iff.2 ?_
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le
  obtain ⟨C₀, hC₀⟩ := v₀.exists_forall_norm_le
  have hr : Tendsto (fun p : I × PairOfPantsAsymptoticMap y ↦ (p.1 : ℝ)) (𝓝 (r₀, v₀)) (𝓝 r₀) :=
    (continuous_subtypeVal.comp continuous_fst).tendsto (r₀, v₀)
  have h := (tendsto_nhds_iff.1 (continuous_snd.tendsto (r₀, v₀))).add_smul_sub_of_isBounded hr
    (isBounded_iff_forall_norm_le.2 ⟨C₀, forall_mem_image.2 hC₀⟩)
    (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 hC⟩)
  -- The weighted jet of `u + r (v - u)` is `c + r • (b - c)`, for those `b` of `v` and `c` of `u`.
  have hseg (v : PairOfPantsAsymptoticMap y) (r : ℝ) {z : ℝ × ℝ}
      (hz : z ∈ thricePuncturedSphereReal) :
      (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) +
          r • ((v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z) -
            (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) =
        (lineMap u v r z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ (lineMap u v r) z) := by
    rw [fderiv_lineMap u v r hz]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    module
  exact (h.congr (.of_forall fun p z hz ↦ hseg p.2 p.1 hz)).congr_right fun z hz ↦ hseg v₀ r₀ hz

/-- **The space of maps of the pair of pants with fixed asymptotics is contractible**, unless it
is empty. The lines through a fixed map give a contraction. -/
theorem contractibleSpace [Nonempty (PairOfPantsAsymptoticMap y)] :
    ContractibleSpace (PairOfPantsAsymptoticMap y) := by
  obtain ⟨u⟩ := ‹Nonempty (PairOfPantsAsymptoticMap y)›
  refine (contractible_iff_id_nullhomotopic _).2 ⟨u, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ lineMap u p.2 p.1
      continuous_toFun := continuous_lineMap u
      map_zero_left := fun v ↦ lineMap_zero u v
      map_one_left := fun v ↦ lineMap_one u v }⟩⟩

/-! ### Maps equal to the asymptotic loops far out -/

/-- The map `u` moved to the loop `y_q` beyond the height `R` of the end `q`: the map `u` pre-glued
at the end `q` to the stationary cylinder `(s, t) ↦ y_q(t)`. -/
private def truncateEnd (q : Puncture) {R : ℝ} (hR : 1 < R) : PairOfPantsAsymptoticMap y where
  toFun := preglueEnd q (y q) u (fun ζ ↦ y q ζ.2) R
  contDiffOn' := contDiffOn_preglueEnd (n := 1) (u.contDiff_end q) (u.periodic_end q) u.contDiffOn
    ((u.contDiff_end q).comp contDiff_snd) (fun _ ↦ u.periodic_end q) hR.le
  apply_of_notMem' z hz := by
    rw [preglueEnd_of_le, u.apply_of_notMem hz]
    have := not_lt.1 fun h : 0 < (positiveEndCoord q z).1 ↦
      hz (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord h)
    linarith
  tendstoUniformly' p := by
    rcases eq_or_ne p q with rfl | hpq
    · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_const (y p) _ _).congr ?_)
      filter_upwards [eventually_ge_atTop (R + 1)] with s hs t _
      exact (preglueEnd_positiveEndChart_of_add_one_le (v := fun ζ ↦ y p ζ.2) (u.periodic_end p)
        (fun _ ↦ u.periodic_end p) (by linarith) hs t).symm
    · refine tendstoUniformlyOn_univ.1
        ((tendstoUniformlyOn_univ.2 (u.tendstoUniformly p)).congr ?_)
      filter_upwards [eventually_gt_atTop 0] with s hs t _
      exact (preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne hpq (ζ := (s, t)) hs
        hR).eq_of_nhds.symm
  tendstoUniformly_fderiv' p := by
    rcases eq_or_ne p q with rfl | hpq
    · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_const _ _ _).congr ?_)
      filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
      dsimp only
      rw [(preglueEnd_comp_positiveEndChart_eventuallyEq (v := fun ζ ↦ y p ζ.2) (u.periodic_end p)
        (fun _ ↦ u.periodic_end p) (by linarith) (ζ := (s, t)) hs).fderiv_eq]
      simp only [Prod.snd_sub, sub_zero]
      exact (u.hasDerivAt_end p t).hasFDerivAt_comp_snd (z := (s, t)) |>.fderiv.symm
    · refine tendstoUniformlyOn_univ.1
        ((tendstoUniformlyOn_univ.2 (u.tendstoUniformly_fderiv p)).congr ?_)
      filter_upwards [eventually_gt_atTop 0] with s hs t _
      exact (preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne hpq (ζ := (s, t)) hs
        hR).fderiv_eq.symm

/-- The function underlying the map moved to the loop `y_q` beyond the height `R` of the end `q`. -/
private theorem coe_truncateEnd (q : Puncture) {R : ℝ} (hR : 1 < R) :
    ⇑(u.truncateEnd q hR) = preglueEnd q (y q) u (fun ζ ↦ y q ζ.2) R :=
  rfl

/-- At a point of positive height on the end `q`, the map `u.truncateEnd q hR` and its derivative in
the end chart are as close to those of the stationary cylinder over `y_q` as those of `u` are, up to
a bound of the derivative of the cutoff. -/
private theorem norm_truncateEnd_sub_le (q : Puncture) {R L δ : ℝ} (hR : 1 < R)
    (hL : ∀ s, |deriv pregluingCutoff s| ≤ L) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (h₀ : ‖(u ∘ positiveEndChart q) ζ - y q ζ.2‖ ≤ δ)
    (h₁ : ‖fderiv ℝ (u ∘ positiveEndChart q) ζ -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2)‖ ≤ δ) :
    ‖(u.truncateEnd q hR ∘ positiveEndChart q) ζ - y q ζ.2‖ ≤ δ ∧
      ‖fderiv ℝ (u.truncateEnd q hR ∘ positiveEndChart q) ζ -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2)‖ ≤ (L + 1) * δ := by
  have hy := (u.hasDerivAt_end q (ζ - (R, 0) - (R, 0)).2).hasFDerivAt_comp_snd
  rw [coe_truncateEnd, preglueEnd_comp_positiveEndChart (u.periodic_end q)
    (fun _ ↦ u.periodic_end q) hR.le, fderiv_comp_sub]
  have hv := norm_preglue_sub_le (x := y q) (u := u ∘ positiveEndChart q) (v := fun ζ ↦ y q ζ.2)
    (R := R) (z := ζ - (R, 0))
  have hd := norm_fderiv_preglue_sub_le (x := y q) (u := u ∘ positiveEndChart q)
    (v := fun ζ ↦ y q ζ.2) (R := R) (z := ζ - (R, 0)) (u.hasDerivAt_end q _)
    (by simpa using u.differentiableAt_comp_positiveEndChart q hζ) hy.differentiableAt
  rw [hy.fderiv] at hd
  simp only [sub_add_cancel, Prod.snd_sub, sub_zero, sub_self, norm_zero, add_zero, mul_zero]
    at hv hd
  refine ⟨hv.trans h₀, hd.trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (mul_le_mul (hL _) h₀ (norm_nonneg _) ((abs_nonneg _).trans (hL 0))) h₁

/-- At a point of positive height on the end `q`, the map `u.truncateEnd q hR` and its derivative in
the cylindrical metric are as close to those of `u` as `u` is to `y_q` in `C¹`, up to a bound of the
derivative of the cutoff. -/
private theorem norm_jet_truncateEnd_sub_le (q : Puncture) {R L δ : ℝ} (hR : 1 < R)
    (hL : ∀ s, |deriv pregluingCutoff s| ≤ L) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (h₀ : ‖(u ∘ positiveEndChart q) ζ - y q ζ.2‖ ≤ δ)
    (h₁ : ‖fderiv ℝ (u ∘ positiveEndChart q) ζ -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2)‖ ≤ δ) :
    ‖(u.truncateEnd q hR (positiveEndChart q ζ),
        (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
          fderiv ℝ (u.truncateEnd q hR) (positiveEndChart q ζ)) -
      (u (positiveEndChart q ζ), (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ u (positiveEndChart q ζ))‖ ≤ (L + 2) * δ := by
  obtain ⟨hw₀, hw₁⟩ := u.norm_truncateEnd_sub_le q hR hL hζ h₀ h₁
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
  have hw := (u.truncateEnd q hR).differentiableAt hz
  have hu := u.differentiableAt hz
  rw [Prod.mk_sub_mk, ← smul_sub (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹
    (fderiv ℝ (u.truncateEnd q hR) (positiveEndChart q ζ))]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans h₀
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y q ζ.2) _).trans ?_
    rw [norm_sub_rev (y q ζ.2)]
    exact (add_le_add hw₀ h₀).trans (by nlinarith)
  · -- Read the derivative of the difference in the end chart.
    have h := inv_sqrt_cylindricalWeight_mul_norm_fderiv_le_div_pi q (hw.sub hu)
    rw [fderiv_sub hw hu, Pi.sub_comp,
      fderiv_sub ((u.truncateEnd q hR).differentiableAt_comp_positiveEndChart q hζ)
        (u.differentiableAt_comp_positiveEndChart q hζ)] at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine h.trans ((div_le_self (norm_nonneg _) (by linarith [Real.two_le_pi])).trans ?_)
    refine (norm_sub_le_norm_sub_add_norm_sub _
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2)) _).trans ?_
    rw [norm_sub_rev ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2))]
    exact (add_le_add hw₁ h₁).trans_eq (by ring)

/-- Moving an asymptotic map to the loop `y_q` beyond the height `R` of the end `q` changes it
little in the topology of the asymptotic maps when `R` is large. -/
private theorem tendsto_truncateEnd (q : Puncture) :
    Tendsto (fun R : ℝ ↦ u.truncateEnd q (lt_max_of_lt_right one_lt_two : 1 < max R 2)) atTop
      (𝓝 u) := by
  obtain ⟨L, hL⟩ := exists_abs_deriv_pregluingCutoff_le
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  refine tendsto_nhds_iff.2 (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_)
  have hδ : 0 < ε / (2 * (L + 2)) := by positivity
  have hδε : (L + 2) * (ε / (2 * (L + 2))) < ε := by
    rw [show (L + 2) * (ε / (2 * (L + 2))) = ε / 2 by field_simp]
    exact half_lt_self hε
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually
      (eventually_forall_ge_atTop.2 (Metric.tendstoUniformly_iff.1 (u.tendstoUniformly q) _ hδ)),
    (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually (eventually_forall_ge_atTop.2
      (Metric.tendstoUniformly_iff.1 (u.tendstoUniformly_fderiv q) _ hδ))] with R h₀ h₁ z hz
  have hR : 1 < max R 2 := lt_max_of_lt_right one_lt_two
  rw [dist_eq_norm']
  rcases lt_or_ge (positiveEndCoord q z).1 (max R 2 - 1) with hzR | hzR
  · -- Below the height `R - 1` of the end `q` nothing changes.
    have h : ⇑(u.truncateEnd q hR) =ᶠ[𝓝 z] u := by
      rw [coe_truncateEnd]
      exact preglueEnd_eventuallyEq_of_lt (ne_endCenter hz q) hzR
    rwa [h.fderiv_eq, h.eq_of_nhds, sub_self, norm_zero]
  · obtain ⟨ζ, hζ⟩ : ∃ ζ, positiveEndCoord q z = ζ := ⟨_, rfl⟩
    rw [hζ] at hzR
    have hζ₀ : 0 < ζ.1 := by linarith
    have hRζ : R + -1 ≤ ζ.1 := by linarith [le_max_left R 2]
    obtain rfl : positiveEndChart q ζ = z := by
      rw [← hζ]
      exact positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by rwa [hζ])
    exact (u.norm_jet_truncateEnd_sub_le q hR hL hζ₀
      ((dist_eq_norm' _ _).symm.trans_lt (h₀ ζ.1 hRζ ζ.2)).le
      ((dist_eq_norm' _ _).symm.trans_lt (h₁ ζ.1 hRζ ζ.2)).le).trans_lt hδε

/-- **Maps equal to their asymptotic loops far out are dense.** Every asymptotic map is a limit of
asymptotic maps which are `y_q(t)` beyond some height of every end `q`. -/
theorem dense_setOfPred_forall_positiveEndChart_eq :
    Dense {w : PairOfPantsAsymptoticMap y |
      ∃ R, ∀ q, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2} := by
  -- Move the map to the loops on one end after the other.
  suffices h : ∀ A : Finset Puncture, Dense {w : PairOfPantsAsymptoticMap y |
      ∃ R, ∀ q ∈ A, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2} by
    simpa using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert q A _ hA =>
    refine Dense.of_closure (hA.mono fun w hw ↦ ?_)
    obtain ⟨R₀, hR₀⟩ := hw
    refine mem_closure_of_tendsto (w.tendsto_truncateEnd q)
      (.of_forall fun R ↦ ⟨max R₀ (max R 2 + 1), fun p hp ζ hζ ↦ ?_⟩)
    have hR : 1 < max R 2 := lt_max_of_lt_right one_lt_two
    have hζR : max R 2 + 1 ≤ ζ.1 := (le_max_right _ _).trans hζ
    rw [coe_truncateEnd]
    rcases eq_or_ne p q with rfl | hpq
    · exact preglueEnd_positiveEndChart_of_add_one_le (v := fun ζ ↦ y p ζ.2) (w.periodic_end p)
        (fun _ ↦ w.periodic_end p) (by linarith) hζR ζ.2
    · exact (preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne hpq (by linarith)
        hR).eq_of_nhds.trans (hR₀ p ((Finset.mem_insert.1 hp).resolve_left hpq) ζ
          ((le_max_left _ _).trans hζ))

end PairOfPantsAsymptoticMap

end TauCeti.Floer
