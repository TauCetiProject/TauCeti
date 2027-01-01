/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The space of maps of the pair of pants asymptotic to three loops

Let `S = ℂ ∖ {0, 1}` be the pair of pants, with the positive end charts `φ'_q(s, t)` of its ends
`q = 0, 1, ∞`, and let `y_q` be loops in a normed space `V`. This file studies the `C¹` maps
`u : S → V` for which `u ∘ φ'_q(s, ·)` converges to `y_q` as `s → ∞`, together with its first
derivatives, uniformly in `t` (`TauCeti.Floer.PairOfPantsAsymptoticMap`). These are the maps along
which the linearized Floer operator is Fredholm when the loops `y_q` are nondegenerate orbits; they
need not solve the Floer equation, and the Floer pairs of pants with ends `y_q` are among them.

The space of these maps carries the topology of uniform convergence on `S` of `u` and of its
derivative measured in the cylindrical metric `ρ (ds² + dt²)`, for the cylindrical weight `ρ` of `S`
(`TauCeti.Floer.cylindricalWeight`), which controls the coefficients of the linearized operator. If
it is not empty it is contractible, since the segment between two such maps consists of such maps
(`TauCeti.Floer.PairOfPantsAsymptoticMap.contractibleSpace`). If the loops `y_q` are `C¹`, the maps
which are equal to `y_q(t)` far out on every end are dense
(`TauCeti.Floer.PairOfPantsAsymptoticMap.dense_setOfPred_forall_positiveEndChart_eq`).

## Main definitions

* `TauCeti.Floer.PairOfPantsAsymptoticMap y`: the maps, with their topology.
* `TauCeti.Floer.PairOfPantsAsymptoticMap.lineMap`: the points of the line through two maps.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on the spaces of maps with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the maps of surfaces with cylindrical ends.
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
/-- The asymptotic loops are continuous. -/
theorem continuous_end (q : Puncture) : Continuous (y q) := by
  refine (u.tendstoUniformly q).continuous (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact continuous_iff_continuousAt.2 fun t ↦
    (u.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs).continuousAt.comp
      (Continuous.prodMk_right s).continuousAt

include u in
/-- The asymptotic loops have period one. -/
theorem periodic_end (q : Puncture) : Periodic (y q) 1 := fun t ↦
  tendsto_nhds_unique ((u.tendstoUniformly q).tendsto_at (t + 1))
    (by simpa only [positiveEndChart_add_one] using (u.tendstoUniformly q).tendsto_at t)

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

/-! ### Bounds -/

/-- A map continuous on the pair of pants and bounded far out on each end is bounded on it. -/
private theorem exists_forall_norm_le_of_forall_positiveEndChart {W : Type*}
    [SeminormedAddCommGroup W] {g : ℝ × ℝ → W} (hg : ContinuousOn g thricePuncturedSphereReal)
    (hge : ∀ q, ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖g (positiveEndChart q ζ)‖ ≤ C) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖g z‖ ≤ C := by
  choose b C hC using hge
  obtain ⟨T, hT⟩ := (finite_range b).bddAbove
  obtain ⟨C₀, hC₀⟩ := (isCompact_preimage_truncation T).exists_bound_of_continuousOn
    (hg.mono (preimage_truncation_subset_thricePuncturedSphereReal T))
  obtain ⟨C₁, hC₁⟩ := (finite_range C).bddAbove
  refine ⟨max C₀ C₁, fun z hz ↦ ?_⟩
  by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T
  · exact (hC₀ z hzT).trans (le_max_left _ _)
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  have h := hC q (positiveEndCoord q z) ((hT ⟨q, rfl⟩).trans hq.le)
  rw [positiveEndChart_positiveEndCoord q (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)]
    at h
  exact (h.trans (hC₁ ⟨q, rfl⟩)).trans (le_max_right _ _)

/-- An asymptotic map is bounded on the pair of pants, and so is its derivative in the cylindrical
metric. -/
theorem exists_forall_norm_le : ∃ C, ∀ z ∈ thricePuncturedSphereReal,
    ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_forall_norm_le_of_forall_positiveEndChart u.contDiffOn.continuousOn
    fun q ↦ by
      obtain ⟨C, hC⟩ := (u.periodic_end q).exists_forall_norm_le one_ne_zero (u.continuous_end q)
      obtain ⟨b, hb⟩ := eventually_atTop.1
        (Metric.tendstoUniformly_iff.1 (u.tendstoUniformly q) 1 one_pos)
      refine ⟨b, C + 1, fun ζ hζ ↦ ?_⟩
      have h := hb ζ.1 hζ ζ.2
      rw [dist_eq_norm] at h
      linarith [norm_le_norm_add_norm_sub (y q ζ.2) (u (positiveEndChart q ζ)), hC ζ.2]
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le u.contDiffOn
    fun q ↦ by
      obtain ⟨C, hC⟩ := (u.periodic_end q).deriv.exists_forall_norm_le one_ne_zero
        (u.continuous_deriv_end q)
      obtain ⟨b, hb⟩ := eventually_atTop.1
        (Metric.tendstoUniformly_iff.1 (u.tendstoUniformly_fderiv q) 1 one_pos)
      refine ⟨b, C + 1, fun ζ hζ ↦ ?_⟩
      have h := hb ζ.1 hζ ζ.2
      rw [dist_eq_norm] at h
      have h' : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2)‖ ≤ C := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans (hC ζ.2)
      linarith [norm_le_norm_add_norm_sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (deriv (y q) ζ.2)) (fderiv ℝ (u ∘ positiveEndChart q) ζ)]
  exact ⟨max C₀ C₁, fun z hz ↦ norm_prod_le_iff.2
    ⟨(hC₀ z hz).trans (le_max_left _ _), (hC₁ z hz).trans (le_max_right _ _)⟩⟩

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
    have hu' := (u.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs).hasFDerivAt
    have hv' := (v.differentiableAt_comp_positiveEndChart q (ζ := (s, t)) hs).hasFDerivAt
    exact (hu'.add ((hv'.sub hu').const_smul r)).fderiv.symm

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
  have hu := (u.differentiableAt hz).hasFDerivAt
  exact (hu.add (((v.differentiableAt hz).hasFDerivAt.sub hu).const_smul r)).fderiv

/-- The points of the line from a fixed asymptotic map to `v` depend continuously on `v` and on the
parameter in `[0, 1]`. -/
theorem continuous_lineMap (u : PairOfPantsAsymptoticMap y) :
    Continuous fun p : I × PairOfPantsAsymptoticMap y ↦ lineMap u p.2 p.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨r₀, v₀⟩ ↦ tendsto_nhds_iff.2 ?_
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le
  obtain ⟨C₀, hC₀⟩ := v₀.exists_forall_norm_le
  have hv := Metric.tendstoUniformlyOn_iff.1 (tendsto_nhds_iff.1
    (continuous_snd.tendsto ((r₀, v₀) : I × PairOfPantsAsymptoticMap y)))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hr : Tendsto (fun p : I × PairOfPantsAsymptoticMap y ↦ |(p.1 : ℝ) - r₀| * (C₀ + C))
      (𝓝 (r₀, v₀)) (𝓝 0) := by
    have : Continuous fun p : I × PairOfPantsAsymptoticMap y ↦ |(p.1 : ℝ) - r₀| * (C₀ + C) := by
      fun_prop
    simpa using this.tendsto (r₀, v₀)
  filter_upwards [hv (ε / 2) (half_pos hε), hr.eventually (gt_mem_nhds (half_pos hε))]
    with p hp hpr z hz
  -- With `a`, `b` and `c` the weighted jets of `v₀`, `p.2` and `u` at `z`, the difference is
  -- `(r₀ - r) • (a - c) + r • (a - b)`, for `r = p.1`.
  have h₁ := hp z hz
  have hseg (v : PairOfPantsAsymptoticMap y) (r : ℝ) :
      (lineMap u v r z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ (lineMap u v r) z) =
        (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) +
          r • ((v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z) -
            (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) := by
    rw [fderiv_lineMap u v r hz]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    module
  rw [hseg, hseg]
  have ha := hC₀ z hz
  have hc := hC z hz
  generalize (v₀ z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v₀ z) = a at *
  generalize (p.2 z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ p.2 z) = b at *
  generalize (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) = c at *
  have hr₁ : |(p.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [p.1.property.1], p.1.property.2⟩
  calc dist (c + (r₀ : ℝ) • (a - c)) (c + (p.1 : ℝ) • (b - c))
      = ‖((r₀ : ℝ) - p.1) • (a - c) + (p.1 : ℝ) • (a - b)‖ := by
        rw [dist_eq_norm]
        congr 1
        module
    _ ≤ |(p.1 : ℝ) - r₀| * (C₀ + C) + 1 * dist a b := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ha hc)
        · rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
          gcongr
    _ < ε := by linarith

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

/-- The map `u` moved to the loops `y_q` beyond the height `R` of every end: at the positive end
coordinates `(s, t)` of the end `q` it is `u + β(s - R) (y_q(t) - u)`, for the smooth transition
function `β`. -/
private def truncate (u : PairOfPantsAsymptoticMap y) (R : ℝ) : ℝ × ℝ → V :=
  thricePuncturedSphereReal.indicator fun z ↦ u z + ∑ q,
    Real.smoothTransition ((positiveEndCoord q z).1 - R) • (y q (positiveEndCoord q z).2 - u z)

/-- The truncated map is `C¹` on the pair of pants. -/
private theorem contDiffOn_truncate (hy : ∀ q, ContDiff ℝ 1 (y q)) (R : ℝ) :
    ContDiffOn ℝ 1 (truncate u R) thricePuncturedSphereReal := by
  refine ContDiffOn.congr (fun z hz ↦ ContDiffAt.contDiffWithinAt ?_)
    fun z hz ↦ indicator_of_mem hz _
  refine (u.contDiffAt hz).add (ContDiffAt.sum fun q _ ↦ ?_)
  refine (Real.smoothTransition.contDiff.contDiffAt.comp z
    ((contDiffAt_fst_positiveEndCoord_of_mem q hz).sub contDiffAt_const)).smul
      (ContDiffAt.sub ?_ (u.contDiffAt hz))
  exact contDiffAt_comp_positiveEndCoord q ((hy q).comp contDiff_snd)
    (fun p ↦ by simpa using u.periodic_end q p.2)
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)

/-- The truncated map in the positive end chart of an end, at positive heights. -/
private theorem truncate_positiveEndChart {R : ℝ} (hR : 0 ≤ R) (q : Puncture) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) : truncate u R (positiveEndChart q ζ) = (u ∘ positiveEndChart q) ζ +
      Real.smoothTransition (ζ.1 - R) • (y q ζ.2 - (u ∘ positiveEndChart q) ζ) := by
  have hyq : y q (positiveEndCoord q (positiveEndChart q ζ)).2 = y q ζ.2 :=
    congrFun (comp_positiveEndCoord_positiveEndChart (ξ := fun ζ ↦ y q ζ.2)
      (fun _ ↦ u.periodic_end q) q) ζ
  rw [truncate, indicator_of_mem (positiveEndChart_mem_thricePuncturedSphereReal hζ),
    Finset.sum_eq_single q (fun r _ hr ↦ ?_) (by simp), fst_positiveEndCoord_positiveEndChart, hyq,
    comp_apply]
  -- On the other ends the point is at a nonpositive height.
  rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
  linarith [(positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr.symm hζ).2]

/-- The derivative of the truncated map in the positive end chart of an end, at positive heights. -/
private theorem hasFDerivAt_truncate_comp_positiveEndChart (hy : ∀ q, ContDiff ℝ 1 (y q)) {R : ℝ}
    (hR : 0 ≤ R) (q : Puncture) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    HasFDerivAt (truncate u R ∘ positiveEndChart q) (fderiv ℝ (u ∘ positiveEndChart q) ζ +
      (Real.smoothTransition (ζ.1 - R) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (deriv (y q) ζ.2) - fderiv ℝ (u ∘ positiveEndChart q) ζ) +
      (deriv Real.smoothTransition (ζ.1 - R) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (y q ζ.2 - (u ∘ positiveEndChart q) ζ))) ζ := by
  have hU := (u.differentiableAt_comp_positiveEndChart q hζ).hasFDerivAt
  have hβ : HasFDerivAt (fun ζ : ℝ × ℝ ↦ Real.smoothTransition (ζ.1 - R))
      (deriv Real.smoothTransition (ζ.1 - R) • ContinuousLinearMap.fst ℝ ℝ ℝ) ζ :=
    HasDerivAt.comp_hasFDerivAt (f := fun ζ : ℝ × ℝ ↦ ζ.1 - R) ζ
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (ζ.1 - R)).hasDerivAt
      (hasFDerivAt_fst.sub_const R)
  have hyq := (((hy q).differentiable one_ne_zero ζ.2).hasDerivAt).hasFDerivAt_comp_snd (z := ζ)
  refine (hU.add (hβ.smul (hyq.sub hU))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with η hη
  exact u.truncate_positiveEndChart hR q hη

/-- Beyond the height `R + 1` of an end the truncated map is the asymptotic loop. -/
private theorem truncate_positiveEndChart_of_le {R : ℝ} (hR : 0 ≤ R) (q : Puncture) {ζ : ℝ × ℝ}
    (hζ : R + 1 ≤ ζ.1) : truncate u R (positiveEndChart q ζ) = y q ζ.2 := by
  rw [u.truncate_positiveEndChart hR q (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

/-- The truncated map, as an asymptotic map. -/
private def truncation (hy : ∀ q, ContDiff ℝ 1 (y q)) {R : ℝ} (hR : 0 ≤ R) :
    PairOfPantsAsymptoticMap y where
  toFun := truncate u R
  contDiffOn' := u.contDiffOn_truncate hy R
  apply_of_notMem' _ hz := indicator_of_notMem hz _
  tendstoUniformly' q := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop (R + 1)] with s hs t
    rwa [u.truncate_positiveEndChart_of_le hR q (ζ := (s, t)) hs, dist_self]
  tendstoUniformly_fderiv' q := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop (R + 1)] with s hs t
    have h : truncate u R ∘ positiveEndChart q =ᶠ[𝓝 (s, t)] fun ζ ↦ y q ζ.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with η hη
      exact u.truncate_positiveEndChart_of_le hR q hη.le
    rwa [h.fderiv_eq, (((hy q).differentiable one_ne_zero
      t).hasDerivAt.hasFDerivAt_comp_snd (z := (s, t))).fderiv, dist_self]

/-- At a point beyond the height `R` of an end `q`, the truncated map and its derivative in the
cylindrical metric are as close to those of `u` as `u` is to `y_q` in `C¹` beyond `R`. -/
private theorem norm_truncation_sub_le_of_le (hy : ∀ q, ContDiff ℝ 1 (y q)) {R L δ : ℝ}
    (hR : 0 < R) (hL : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ L) (q : Puncture) {ζ : ℝ × ℝ}
    (hζ : R ≤ ζ.1) (h₀ : ‖y q ζ.2 - (u ∘ positiveEndChart q) ζ‖ ≤ δ)
    (h₁ : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (y q) ζ.2) -
      fderiv ℝ (u ∘ positiveEndChart q) ζ‖ ≤ δ) :
    ‖(u.truncation hy hR.le (positiveEndChart q ζ),
        (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
          fderiv ℝ (u.truncation hy hR.le) (positiveEndChart q ζ)) -
      (u (positiveEndChart q ζ), (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ u (positiveEndChart q ζ))‖ ≤ (1 + L) * δ := by
  have hζ₀ : 0 < ζ.1 := hR.trans_le hζ
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₀
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hβ : ‖Real.smoothTransition (ζ.1 - R)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ₀
  have hw := (u.truncation hy hR.le).differentiableAt hS
  have hu := u.differentiableAt hS
  rw [Prod.mk_sub_mk, ← smul_sub (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹
    (fderiv ℝ (u.truncation hy hR.le) (positiveEndChart q ζ))]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h : u.truncation hy hR.le (positiveEndChart q ζ) - u (positiveEndChart q ζ) =
        Real.smoothTransition (ζ.1 - R) • (y q ζ.2 - (u ∘ positiveEndChart q) ζ) := by
      rw [sub_eq_iff_eq_add']
      exact u.truncate_positiveEndChart hR.le q hζ₀
    rw [h, norm_smul]
    nlinarith [norm_nonneg (Real.smoothTransition (ζ.1 - R)),
      norm_nonneg (y q ζ.2 - (u ∘ positiveEndChart q) ζ)]
  · -- Read the derivative of the difference in the end chart.
    have h := inv_sqrt_cylindricalWeight_mul_norm_fderiv_le_div_pi q (hw.sub hu)
    have hd := ((u.hasFDerivAt_truncate_comp_positiveEndChart hy hR.le q hζ₀).sub
      (u.differentiableAt_comp_positiveEndChart q hζ₀).hasFDerivAt).fderiv
    rw [add_sub_cancel_left] at hd
    have hd' : ‖fderiv ℝ ((⇑(u.truncation hy hR.le) - ⇑u) ∘ positiveEndChart q) ζ‖ ≤
        (1 + L) * δ := by
      refine (congrArg norm hd).trans_le ((norm_add_le _ _).trans ?_)
      rw [add_mul, norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      gcongr
      · exact (hL _).trans' (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
    rw [fderiv_sub hw hu] at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h.trans ((div_le_self (norm_nonneg _) (by linarith [Real.two_le_pi])).trans hd')

/-- **Maps equal to their asymptotic loops far out are dense.** If the loops `y_q` are `C¹`, every
asymptotic map is a limit of asymptotic maps which are `y_q(t)` beyond some height of every end
`q`. -/
theorem dense_setOfPred_forall_positiveEndChart_eq (hy : ∀ q, ContDiff ℝ 1 (y q)) :
    Dense {w : PairOfPantsAsymptoticMap y |
      ∃ R, ∀ q, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2} := fun u ↦ by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- Truncate beyond heights tending to infinity.
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun R : ℝ ↦ u.truncation hy (le_max_right R 0)) (tendsto_nhds_iff.2
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_)) (Eventually.of_forall fun R ↦
        ⟨max R 0 + 1, fun q ζ hζ ↦ u.truncate_positiveEndChart_of_le (le_max_right R 0) q hζ⟩)
  have hδ : 0 < ε / (2 * (1 + L)) := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_forall_ge_atTop.2 (eventually_all.2 fun q ↦
      Metric.tendstoUniformly_iff.1 (u.tendstoUniformly q) _ hδ),
    eventually_forall_ge_atTop.2 (eventually_all.2 fun q ↦
      Metric.tendstoUniformly_iff.1 (u.tendstoUniformly_fderiv q) _ hδ)] with R hR h₀ h₁ z hz
  have hR' : 0 < max R 0 := lt_max_of_lt_left hR
  rw [dist_comm, dist_eq_norm]
  by_cases hzR : ∃ q, max R 0 ≤ (positiveEndCoord q z).1
  · obtain ⟨q, hq⟩ := hzR
    have hRq := (le_max_left R 0).trans hq
    have h := u.norm_truncation_sub_le_of_le hy hR' hL q hq
      ((dist_eq_norm _ _).symm.trans_le (h₀ _ hRq q _).le)
      ((dist_eq_norm _ _).symm.trans_le (h₁ _ hRq q _).le)
    rw [positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (hR'.trans_le hq)] at h
    refine h.trans_lt ?_
    rw [show (1 + L) * (ε / (2 * (1 + L))) = ε / 2 by field_simp]
    exact half_lt_self hε
  · -- Below the height `R` of every end nothing changes.
    push Not at hzR
    have h : ⇑(u.truncation hy (le_max_right R 0)) =ᶠ[𝓝 z] u := by
      filter_upwards [(isOpen_setOf_forall_fst_positiveEndCoord_lt (max R 0)).mem_nhds ⟨hz, hzR⟩]
        with w hw
      have hw' : truncate u (max R 0) w = u w := by
        rw [truncate, indicator_of_mem hw.1]
        refine add_eq_left.2 (Finset.sum_eq_zero fun q _ ↦ ?_)
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [hw.2 q]), zero_smul]
      exact hw'
    rw [h.fderiv_eq, h.eq_of_nhds, sub_self, norm_zero]
    exact hε

end PairOfPantsAsymptoticMap

end TauCeti.Floer
