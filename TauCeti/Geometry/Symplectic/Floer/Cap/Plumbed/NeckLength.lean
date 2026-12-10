/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Plane
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Center

/-!
# The class of a pair of pants capped by a plane does not depend on the neck

The capping families plumb the negative PSS plane into an input end `q ∈ {0, 1}` of the pair of
pants `S = ℂ ∖ {0, 1}` along a neck of length `L`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. Their members are maps `u` of the
cylinder `ℂ ∖ {c_r}`, for the remaining input `r`, and a member is counted in the class of its
seamed cylinder (`TauCeti.Floer.plumbedPlaneHomLeft`, `TauCeti.Floer.plumbedPlaneHomRight`),
which cuts `u` along the middle circle `s_q = L/2` of the neck into the receiving pair of pants and
the inserted plane. That cut depends on `L`, while the family moves `L`. This file shows that the
class does not depend on it.

A map `u` of the cylinder is continuous at the center `c_q` of the capped end, so it is also a map
of the pair of pants `S` whose loops along the end `q` converge to the constant loop at `u(c_q)`
(`TauCeti.Floer.tendsto_comp_endChart_of_continuousAt`), and that loop has the trivial cap. The
main result is that gluing cap classes along the seamed cylinder of `u` is gluing them along the
seamed pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`) with the trivial cap at the capped
end (`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_pantsGlue_pairOfPantsHom`,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_pantsGlue_pairOfPantsHom`). The
right side does not mention `L`, so two neck lengths give the same glued cap class
(`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_glue_plumbedPlaneHomLeft` and its
`Right` form). The right side is the class of `u` as a pair of pants relative to a constant cap
at the capped end, the class through which the energy identity of the capping families measures
the area of a member
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_`
`single_inf_zero_eq_action_sub_action`, where the constant cap is written as the class of the
constant smooth based cap).

By the splitting of a pair of pants along a neck in an input end
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft`),
the right side is the trivial cap lifted along the part of the end `q` beyond the middle circle
(`TauCeti.Floer.plumbedEndHomotopy`) and glued along the receiving half. The left side glues the
cap of the inserted plane (`TauCeti.Floer.plumbedPlaneCap`) along the same receiving half. So it
suffices that both caps of the neck loop agree
(`TauCeti.Floer.RawCap.transportAlong_plumbedEndHomotopy_id_eq_plumbedPlaneCap`). Both are the
trivial cap lifted along a free homotopy of loops which sweeps the closed disc bounded by the middle
circle from its center `c_q` to its boundary, through loops `t ↦ u(P(s, t))` with `P(s, t)` on
the ray of angle `t` from `c_q`: the end cylinder through the circles of the end, the plane
through its end circles pushed forward by the clamped plumbing map. The straight-line deformation
between the two parametrizations stays in that disc, which is convex and avoids `c_r`, and keeps
both ends of the homotopy fixed, so transport along the deformed homotopies is constant
(`TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`).

## Main results

* `TauCeti.Floer.RawCap.transportAlong_plumbedEndHomotopy_id_eq_plumbedPlaneCap`: the trivial cap
  of the constant loop at `u(c_q)` lifted along the end cylinder beyond the middle circle is the
  cap of the inserted plane.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_pantsGlue_pairOfPantsHom`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_pantsGlue_pairOfPantsHom`: gluing
  along the seamed cylinder is gluing along the seamed pair of pants with the trivial cap at the
  capped end.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_glue_plumbedPlaneHomLeft`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_glue_plumbedPlaneHomRight`: the
  glued cap class, and so the class of the member, does not depend on the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product and the classes of its capped configurations.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### Sweeping the disc of the middle circle of the neck -/

section Sweep

variable {q : Puncture} {L : ℝ}

/-- The straight-line deformation, with parameter `μ`, from the point of the end `q` at the height
`max (-s) (L/2)` to the point of the negative plane at the height `s` read through the clamped
plumbing map, in real coordinates. For `μ ∈ [0, 1]` both, and so the deformation, run from the
center `c_q` as `s → -∞` to the middle circle `s_q = L/2` of the neck, at the angle `t`. -/
private def neckSweep (q : Puncture) (L μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - μ) • endChart q (max (-z.1) (L / 2), z.2) +
    μ • PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) z

/-- The inserted half of a map is the map composed with the clamped plumbing map. -/
private theorem plumbedInsertedMap_eq_comp {X : Type*} (u : ℝ × ℝ → X) :
    plumbedInsertedMap q L u = u ∘ plumbedInsertedMap q L id := by
  ext z
  rw [plumbedInsertedMap_apply, Function.comp_apply, plumbedInsertedMap_apply, id]

/-- The clamped plumbing map sends the pole of the plane to the center `c_q`. -/
private theorem plumbedInsertedMap_id_zero :
    plumbedInsertedMap q L id 0 = Complex.equivRealProdCLM q.endCenter := by
  rw [plumbedInsertedMap_apply, id, TauCeti.Complex.realChart_apply, Function.comp_apply, map_zero,
    plumbingMap_zero, radialClamp_self]

/-- The clamped plumbing map takes values in the closed disc of the middle circle about `c_q`. -/
private theorem norm_symm_plumbedInsertedMap_id_sub_le (w : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (plumbedInsertedMap q L id w) - q.endCenter‖ ≤
      q.endRadius (L / 2) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  rw [plumbedInsertedMap_apply, id, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    Function.comp_apply]
  exact norm_radialClamp_sub_le (q.endRadius_pos _) hab.le _

/-- For `μ ∈ [0, 1]` the deformation stays in the closed disc of the middle circle about `c_q`, a
convex set containing both of its ends. -/
private theorem norm_symm_neckSweep_sub_le {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (neckSweep q L μ z) - q.endCenter‖ ≤ q.endRadius (L / 2) := by
  have ha : ‖Complex.equivRealProdCLM.symm (endChart q (max (-z.1) (L / 2), z.2)) -
      q.endCenter‖ ≤ q.endRadius (L / 2) := by
    rw [equivRealProdCLM_symm_endChart, norm_cylindricalEndLift_sub_endCenter,
      Complex.equivRealProdCLM_symm_apply_re, endRadius_le_endRadius_iff]
    exact le_max_right _ _
  have hb : ‖Complex.equivRealProdCLM.symm
      (PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) z) - q.endCenter‖ ≤
        q.endRadius (L / 2) := by
    rw [PSSPlane.endLoopMap_apply]
    exact norm_symm_plumbedInsertedMap_id_sub_le _
  -- Write the deformation about `c_q` as a convex combination of its two ends.
  have hsplit : Complex.equivRealProdCLM.symm (neckSweep q L μ z) - q.endCenter =
      (1 - μ) • (Complex.equivRealProdCLM.symm (endChart q (max (-z.1) (L / 2), z.2)) -
        q.endCenter) + μ • (Complex.equivRealProdCLM.symm
          (PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) z) - q.endCenter) := by
    rw [neckSweep, map_add, map_smul, map_smul]
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hμ₀]
  nlinarith

/-- For `μ ∈ [0, 1]` the deformation avoids the center of the other input end. -/
private theorem neckSweep_mem {r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hL : 0 < L) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (z : ℝ × ℝ) :
    neckSweep q L μ z ∈ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter} := fun h ↦ by
  have h₁ := norm_symm_neckSweep_sub_le (q := q) (L := L) hμ₀ hμ₁ z
  have h₂ := endRadius_lt_half hq (x := L / 2) (by linarith)
  have h₃ := norm_endCenter_sub_endCenter hr hq hrq.symm
  rw [h] at h₁
  linarith

/-- The deformation is continuous jointly in its parameter and the point. -/
private theorem continuous_neckSweep {r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hL : 0 < L) : Continuous fun p : ℝ × ℝ × ℝ ↦ neckSweep q L p.1 p.2 := by
  have hA : Continuous fun z : ℝ × ℝ ↦ endChart q (max (-z.1) (L / 2), z.2) :=
    (contDiff_endChart q 0).continuous.comp (by fun_prop)
  have hB := PSSPlane.negative.continuous_endLoopMap
    (continuous_plumbedInsertedMap hq hr hrq hL (continuousOn_id (s := {z : ℝ × ℝ |
      Complex.equivRealProdCLM.symm z ≠ r.endCenter})))
  exact ((continuous_const.sub continuous_fst).smul (hA.comp continuous_snd)).add
    (continuous_fst.smul (hB.comp continuous_snd))

/-- The deformation has period one in the angle. -/
private theorem neckSweep_mk_zero (μ s : ℝ) : neckSweep q L μ (s, 0) = neckSweep q L μ (s, 1) := by
  have hA : endChart q (max (-s) (L / 2), (1 : ℝ)) = endChart q (max (-s) (L / 2), 0) := by
    simpa using endChart_add_one q (max (-s) (L / 2)) 0
  have hB : PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) (s, 1) =
      PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) (s, 0) := by
    simpa using PSSPlane.negative.periodic_endLoopMap (plumbedInsertedMap q L id) s 0
  simp only [neckSweep, hA, hB]

/-- As `s → -∞` the deformation tends to the center `c_q`, locally uniformly in its parameter. -/
private theorem tendsto_neckSweep_atBot {r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf)
    (hrq : r ≠ q) (hL : 0 < L) (μ : I) (t : ℝ) :
    Tendsto (fun p : I × ℝ × ℝ ↦ neckSweep q L p.1 p.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t))
      (𝓝 (Complex.equivRealProdCLM q.endCenter)) := by
  have hA : Tendsto (fun z : ℝ × ℝ ↦ endChart q (max (-z.1) (L / 2), z.2)) (atBot ×ˢ 𝓝 t)
      (𝓝 (Complex.equivRealProdCLM q.endCenter)) :=
    (tendsto_endChart_atTop_prod_top q).comp ((tendsto_atTop_mono
      (f := fun z : ℝ × ℝ ↦ -z.1) (fun z ↦ le_max_left (-z.1) (L / 2))
      (tendsto_neg_atBot_atTop.comp (tendsto_fst (g := 𝓝 t)))).prodMk tendsto_top)
  have hB : Tendsto (PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id)) (atBot ×ˢ 𝓝 t)
      (𝓝 (Complex.equivRealProdCLM q.endCenter)) := by
    rw [← plumbedInsertedMap_id_zero (L := L)]
    have hc := continuous_plumbedInsertedMap hq hr hrq hL
      (continuousOn_id (s := {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    exact PSSPlane.negative.tendsto_endLoopMap_atBot hc.continuousAt _
  have hμ : Tendsto (fun p : I × ℝ × ℝ ↦ (p.1 : ℝ)) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 (μ : ℝ)) :=
    (continuous_subtypeVal.tendsto μ).comp tendsto_fst
  have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub hμ).smul (hA.comp tendsto_snd)).add
    (hμ.smul (hB.comp tendsto_snd))
  rwa [← add_smul, sub_add_cancel, one_smul] at h

/-- Beyond the middle circle the deformation is the middle circle, whatever its parameter. -/
private theorem neckSweep_eq_of_le (μ : ℝ) {z : ℝ × ℝ} (h₁ : -(L / 2) ≤ z.1)
    (h₂ : L / 2 + Real.log 2 / (2 * π) ≤ z.1) : neckSweep q L μ z = endChart q (L / 2, z.2) := by
  have hB : PSSPlane.negative.endLoopMap (plumbedInsertedMap q L id) z =
      endChart q (L / 2, z.2) := by
    rw [PSSPlane.endLoopMap_negative_eq_comp_endChart_inf, Function.comp_apply,
      plumbedInsertedMap_endChart_of_le (by linarith), id]
  rw [neckSweep, max_eq_right (by linarith), hB, ← add_smul, sub_add_cancel, one_smul]

/-- **The deformation as a continuous family of free homotopies of loops.** For a map `u` of the
cylinder `ℂ ∖ {c_r}`, the loops `t ↦ u(P(s, t))` of the deformation form free homotopies of loops
from the constant loop at `u(c_q)` to the neck loop, continuous in the parameter `μ ∈ [0, 1]`, which
at `μ = 0` are the loops of `u` along the end at the heights `max (-s) (L/2)` and at `μ = 1` the end
loops of the inserted plane. -/
private theorem exists_continuous_neckSweep_homotopy {X : Type*} [TopologicalSpace X]
    {u : ℝ × ℝ → X} {r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ∃ Φ : I → ContinuousMap.HomotopyWith
        (Path.refl (u (Complex.equivRealProdCLM q.endCenter))).toContinuousMap
        (plumbedNeckLoop (continuousOn_plumbedSphere q L hu) hq hL).toContinuousMap
        fun g ↦ g 0 = g 1,
      (Continuous fun p : I × I × I ↦ Φ p.1 p.2) ∧
      (∀ ρ t : I, (ρ : ℝ) ∈ Ioo 0 1 →
        Φ 0 (ρ, t) = u (endChart q (max (-Real.log (ρ / (1 - ρ))) (L / 2), t))) ∧
      ∀ ρ t : I, (ρ : ℝ) ∈ Ioo 0 1 →
        Φ 1 (ρ, t) = PSSPlane.negative.endLoopMap (plumbedInsertedMap q L u)
          (Real.log (ρ / (1 - ρ)), t) := by
  have hW : Continuous fun p : I × ℝ × ℝ ↦ u (neckSweep q L p.1 p.2) :=
    hu.comp_continuous ((continuous_neckSweep hq hr hrq hL).comp
      (continuous_subtypeVal.prodMap continuous_id)) fun p ↦ neckSweep_mem hq hr hrq hL
        p.1.property.1 p.1.property.2 p.2
  have hneck : Continuous fun t : ℝ ↦ u (endChart q (L / 2, t)) :=
    continuous_apply_endChart_of_nonneg (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
      hq (by linarith)
  have H₀ (μ t : I) : Tendsto (fun p : I × ℝ × ℝ ↦ u (neckSweep q L p.1 p.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (Path.refl (u (Complex.equivRealProdCLM q.endCenter)) t)) := by
    rw [Path.refl_apply]
    exact (continuousAt_endCenter_of_ne hq hr hrq hu).tendsto.comp
      (tendsto_neckSweep_atBot hq hr hrq hL μ t)
  -- Beyond the middle circle every member of the deformation is the middle circle.
  have H₁ (μ t : I) : Tendsto (fun p : I × ℝ × ℝ ↦ u (neckSweep q L p.1 p.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere q L hu) hq hL t)) := by
    rw [plumbedNeckLoop_apply]
    refine ((hneck.tendsto (t : ℝ)).comp (tendsto_snd.comp tendsto_snd)).congr' ?_
    filter_upwards [(((eventually_ge_atTop (-(L / 2))).and
      (eventually_ge_atTop (L / 2 + Real.log 2 / (2 * π)))).prod_inl (𝓝 (t : ℝ))).prod_inr
        (𝓝 μ)] with p hp
    exact (congrArg u (neckSweep_eq_of_le _ hp.1 hp.2)).symm
  have hmk (μ : I) {l : Filter (ℝ × ℝ)} : Tendsto (fun z : ℝ × ℝ ↦ (μ, z)) l (𝓝 μ ×ˢ l) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hw (μ : I) : Continuous fun z ↦ u (neckSweep q L μ z) :=
    hW.comp (Continuous.prodMk_right μ)
  have hloop (μ : I) (s : ℝ) : u (neckSweep q L μ (s, 0)) = u (neckSweep q L μ (s, 1)) :=
    congrArg u (neckSweep_mk_zero _ s)
  refine ⟨fun μ ↦ asymptoticLoopHomotopy (hw μ) (hloop μ) (fun t ↦ (H₀ μ t).comp (hmk μ))
    (fun t ↦ (H₁ μ t).comp (hmk μ)),
    continuous_asymptoticLoopHomotopy_family hw hloop (fun μ t ↦ (H₀ μ t).comp (hmk μ))
      (fun μ t ↦ (H₁ μ t).comp (hmk μ)) hW
      ((Path.refl _).continuous.comp continuous_snd)
      ((plumbedNeckLoop _ hq hL).continuous.comp continuous_snd) H₀ H₁,
    fun ρ t hρ ↦ ?_, fun ρ t hρ ↦ ?_⟩
  · rw [asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hρ]
    simp [neckSweep]
  · rw [asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hρ, plumbedInsertedMap_eq_comp]
    simp [neckSweep]

end Sweep

/-! ### The cap of the inserted plane and the end cylinder -/

namespace RawCap

/-- Transport of the trivial cap along two free homotopies of loops from constant loops at equal
points to the same loop, agreeing at the times in `(0, 1)`, gives the same raw cap. The two points
are equal only propositionally. -/
private theorem transportAlong_id_congr {X : Type*} [TopologicalSpace X] {y y' z : X}
    {γ : Path z z} (h : y' = y)
    {F : ContinuousMap.HomotopyWith (Path.refl y).toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1}
    {F' : ContinuousMap.HomotopyWith (Path.refl y').toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1}
    (hF : ∀ ρ t : I, (ρ : ℝ) ∈ Ioo 0 1 → F' (ρ, t) = F (ρ, t)) :
    transportAlong F' (𝟙 _) = transportAlong F (𝟙 _) := by
  subst h
  rw [ContinuousMap.HomotopyWith.ext_of_mem_Ioo hF]

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- **The cap of the inserted plane is the end cylinder over the trivial cap.** Let `u` be a map
continuous on the cylinder `ℂ ∖ {c_r}` obtained by plumbing the negative plane into the input
`q ≠ r` of the pair of pants. Its loops along the end `q` converge to the constant loop at
`u(c_q)`, and the trivial cap of that constant loop, lifted along the part of the end beyond the
middle circle `s_q = L/2` of the neck (`TauCeti.Floer.plumbedEndHomotopy`), is the cap of the neck
loop swept by the inserted plane (`TauCeti.Floer.plumbedPlaneCap`). -/
theorem transportAlong_plumbedEndHomotopy_id_eq_plumbedPlaneCap (hq : q ≠ inf) (hr : r ≠ inf)
    (hrq : r ≠ q) (hL : 0 < L)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    transportAlong (plumbedEndHomotopy (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
        hq hL (tendsto_comp_endChart_of_continuousAt (continuousAt_endCenter_of_ne hq hr hrq hu)))
        (𝟙 _) =
      plumbedPlaneCap hu hq hr hrq hL := by
  obtain ⟨Φ, hΦ, h₀, h₁⟩ := exists_continuous_neckSweep_homotopy hq hr hrq hL hu
  have hΦ₀ : Φ 0 = plumbedEndHomotopy (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
      hq hL (tendsto_comp_endChart_of_continuousAt (continuousAt_endCenter_of_ne hq hr hrq hu)) :=
    ContinuousMap.HomotopyWith.ext_of_mem_Ioo fun ρ t hρ ↦ by
      rw [h₀ ρ t hρ, plumbedEndHomotopy_apply_of_mem_Ioo _ _ _ _ hρ]
  -- The plane starts at the image of its pole, which the clamped plumbing map sends to `c_q`.
  have hpole : plumbedInsertedMap q L u 0 = u (Complex.equivRealProdCLM q.endCenter) := by
    rw [plumbedInsertedMap_eq_comp, Function.comp_apply, plumbedInsertedMap_id_zero]
  have hΦ₁ : plumbedPlaneCap hu hq hr hrq hL = transportAlong (Φ 1) (𝟙 _) := by
    rw [plumbedPlaneCap_def, PSSPlane.rawCap_def]
    exact transportAlong_id_congr hpole fun ρ t hρ ↦ by
      rw [h₁ ρ t hρ, PSSPlane.endLoopHomotopy_apply_of_mem_Ioo _ _ _ hρ, PSSPlane.endLoopMap_apply]
  rw [hΦ₁, ← transportAlong_eq_of_continuous Φ hΦ, hΦ₀]

end RawCap

/-! ### The class of a pair of pants capped by a plane -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L L' : ℝ} {u : ℝ × ℝ → X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y : X} {γ₁ : Path y₁ y₁} {γ : Path y y}

section Left

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **A map capped by a plane at the input `0` is a pair of pants with a constant input.** Let `u`
be a map of the cylinder `ℂ ∖ {1}`, obtained by plumbing the negative plane into the input `0` of
the pair of pants along a neck of length `L > 4`, whose loops along the input `1` and the output
converge to `γ₁` and `γ`. Gluing a cap class `q₁` of `γ₁` along the seamed cylinder of `u` is
gluing `q₁` and the trivial cap class of the constant loop at `u(0)` along the seamed pair of
pants of `u`. -/
theorem glue_plumbedPlaneHomLeft_eq_pantsGlue_pairOfPantsHom (hL : 4 < L)
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (pairOfPantsHom (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
          (tendsto_comp_endChart_of_continuousAt
            (continuousAt_endCenter_of_ne (by decide) (by decide) (by decide) hu)) hγ₁ hγ)
        (transport (pairOfPantsSeam (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
          (by decide) (tendsto_comp_endChart_of_continuousAt
            (continuousAt_endCenter_of_ne (by decide) (by decide) (by decide) hu)) hγ)
          (mk ω c (𝟙 _)))
        (transport (pairOfPantsSeam (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
          (by decide) hγ₁ hγ) q₁) := by
  rw [pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft hL, transportAlong_mk,
    RawCap.transportAlong_plumbedEndHomotopy_id_eq_plumbedPlaneCap, glue_plumbedPlaneHomLeft]

/-- **The class of a map capped by a plane at the input `0` does not depend on the neck.** For
two neck lengths `L, L' > 4`, gluing a cap class of `γ₁` along the seamed cylinders of `u` cut at
the middle circles of the two necks gives the same cap class of `γ`, so the class of `u` relative
to cap classes of `γ₁` and `γ` is the same for both. -/
theorem glue_plumbedPlaneHomLeft_eq_glue_plumbedPlaneHomLeft (hL : 4 < L) (hL' : 4 < L')
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      glue (plumbedPlaneHomLeft hL' hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere zero L' hu) (by decide) hL'
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  rw [glue_plumbedPlaneHomLeft_eq_pantsGlue_pairOfPantsHom,
    glue_plumbedPlaneHomLeft_eq_pantsGlue_pairOfPantsHom]

end Left

section Right

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **A map capped by a plane at the input `1` is a pair of pants with a constant input.** Let `u`
be a map of the cylinder `ℂ ∖ {0}`, obtained by plumbing the negative plane into the input `1` of
the pair of pants along a neck of length `L > 4`, whose loops along the input `0` and the output
converge to `γ₁` and `γ`. Gluing a cap class `q₁` of `γ₁` along the seamed cylinder of `u` is
gluing `q₁` and the trivial cap class of the constant loop at `u(1)` along the seamed pair of
pants of `u`. -/
theorem glue_plumbedPlaneHomRight_eq_pantsGlue_pairOfPantsHom (hL : 4 < L)
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (pairOfPantsHom (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu) hγ₁
          (tendsto_comp_endChart_of_continuousAt
            (continuousAt_endCenter_of_ne (by decide) (by decide) (by decide) hu)) hγ)
        (transport (pairOfPantsSeam (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
          (by decide) hγ₁ hγ) q₁)
        (transport (pairOfPantsSeam (continuousOn_thricePuncturedSphereReal_of_ne_endCenter hu)
          (by decide) (tendsto_comp_endChart_of_continuousAt
            (continuousAt_endCenter_of_ne (by decide) (by decide) (by decide) hu)) hγ)
          (mk ω c (𝟙 _))) := by
  rw [pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomRight hL, transportAlong_mk,
    RawCap.transportAlong_plumbedEndHomotopy_id_eq_plumbedPlaneCap, glue_plumbedPlaneHomRight]

/-- **The class of a map capped by a plane at the input `1` does not depend on the neck.** For
two neck lengths `L, L' > 4`, gluing a cap class of `γ₁` along the seamed cylinders of `u` cut at
the middle circles of the two necks gives the same cap class of `γ`, so the class of `u` relative
to cap classes of `γ₁` and `γ` is the same for both. -/
theorem glue_plumbedPlaneHomRight_eq_glue_plumbedPlaneHomRight (hL : 4 < L) (hL' : 4 < L')
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      glue (plumbedPlaneHomRight hL' hu hγ₁ hγ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere one L' hu) (by decide) hL'
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  rw [glue_plumbedPlaneHomRight_eq_pantsGlue_pairOfPantsHom,
    glue_plumbedPlaneHomRight_eq_pantsGlue_pairOfPantsHom]

end Right

end SphericalCapClass

end TauCeti.Floer
