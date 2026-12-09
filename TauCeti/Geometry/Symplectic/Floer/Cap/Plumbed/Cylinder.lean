/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.OutputSweep

/-!
# The class of a pair of pants with a cylinder along an input end

When a Floer cylinder is glued into an input end `q ∈ {0, 1}` of a pair of pants, or when a
sequence of pairs of pants breaks off a Floer cylinder along that end, the result is again a map
`u` of the pair of pants `S = ℂ ∖ {0, 1}`, and it is counted in its class
`A = D_∞ + u - D₀ - D₁` relative to caps of its asymptotic orbits
(`TauCeti.Floer.pairOfPantsHom`). This file splits that class along the middle circle
`s_q = L/2` of a neck in the end `q`, for any `L > 4`, into the classes of the two pieces of `u` it
separates.

* **The receiving half** `TauCeti.Floer.plumbedReceivingMap q L u`, the map `u` with the disc inside
  the middle circle pushed onto that circle, is a map of the pair of pants whose loops along the end
  `q` converge to the neck loop `t ↦ u(φ_q(L/2, t))` (`TauCeti.Floer.plumbedNeckLoop`). Its
  seamed pair of pants is `TauCeti.Floer.plumbedReceivingHomLeft` for `q = 0` and
  `TauCeti.Floer.plumbedReceivingHomRight` for `q = 1`.
* **The end cylinder** is the part `s_q ≥ L/2` of the end `q` of `u`, a cylinder from the asymptotic
  loop `γ_q` of that end to the neck loop. It traces the free homotopy of loops
  `TauCeti.Floer.plumbedEndHomotopy`, along which cap classes of `γ_q` are lifted to cap classes of
  the neck loop.

Gluing cap classes along the seamed pair of pants of `u` is lifting the cap class of `γ_q` along
the end cylinder, moving it along the neck seam, and gluing it with the cap class of the other
input along the seamed pair of pants of the receiving half
(`SphericalCapClass.pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft`,
`SphericalCapClass.pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomRight`, in the
namespace `TauCeti.Floer`).
Consequently the class of `u` relative to cap classes of its asymptotic loops is the class of the
receiving half, relative to any cap class `r` of the neck loop, plus the class of the end cylinder
relative to the cap class of `γ_q` and `r`
(`SphericalCapClass.productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_left`,
`SphericalCapClass.productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_right`).
These are the class identities behind the ends of one-dimensional moduli spaces of pairs of pants
at which a Floer cylinder breaks off along an input, and behind gluing a cylinder into an input:
the class of the configuration is the sum of the classes of its pieces.

Lifting cap classes along the input end `q` of `u` splits at the middle circle
(`TauCeti.Floer.SphericalCapClass.transportAlong_eq_transportAlong_transportAlong_of_cut`): the part
beyond the circle is the end cylinder, and the part inside it is deformed, along the rays from the
puncture, into the input end of the receiving half, which does not change the lifted cap classes
(`TauCeti.Floer.SphericalCapClass.transportAlong_eq_of_continuous`). The core, the output end and
the other input end of `u` are those of the receiving half, since the radial clamp moves only
points of the end `q` beyond the height `L/2 - 1`
(`TauCeti.Floer.plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos`).

## Main definitions

* `TauCeti.Floer.plumbedEndHomotopy`: the free homotopy of loops traced by the part of an input end
  beyond the middle circle of the neck, from the asymptotic loop to the neck loop, with its loops
  at the times in `(0, 1)` (`TauCeti.Floer.plumbedEndHomotopy_apply_of_mem_Ioo`).

## Main results

* `SphericalCapClass.pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft`,
  `SphericalCapClass.pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomRight`:
  gluing caps along the seamed pair of pants of `u` is gluing them along the end cylinder and the
  receiving half.
* `SphericalCapClass.productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_left`,
  `SphericalCapClass.productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_right`:
  the class of `u` is the class of the receiving half plus the class of the end cylinder.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes of pairs of pants relative to caps of their asymptotic orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, the chapters on Floer homology, on the additivity of
  classes under breaking and gluing.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology ContinuousMap
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (equivRealProdCLM_symm_realChart)
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### The end cylinder -/

section EndCylinder

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- A map continuous on the pair of pants is continuous on the plumbed four-punctured sphere
`ℂ ∖ {0, 1, ψ(1)}`, whose maps have the two halves of
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere`. -/
theorem continuousOn_plumbedSphere_of_thricePuncturedSphereReal (q : Puncture) (L : ℝ)
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
  hu.mono fun _ hz ↦ mem_thricePuncturedSphereReal_iff.2 hz.1

/-- The point of an input end at a height `x ≥ 0` lies in the pair of pants. -/
private theorem endChart_mem_of_nonneg (hq : q ≠ inf) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    endChart q (x, t) ∈ thricePuncturedSphereReal :=
  endChart_mem_thricePuncturedSphereReal (by rw [endSign_eq_one hq, one_mul]; exact hx)

/-- The loop of `u` along an input end at a height `x ≥ 0` is continuous. -/
private theorem continuous_apply_endChart_of_nonneg (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) {x : ℝ} (hx : 0 ≤ x) : Continuous fun t : ℝ ↦ u (endChart q (x, t)) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    (endChart_mem_of_nonneg hq hx)

/-- The part of the input end `q` of `u` beyond the middle circle `s_q = L/2` of the neck, read
backwards: its loop at `s` is the loop of `u` along the end at the height `max (-s) (L/2)`. -/
private def endBeyondMap (u : ℝ × ℝ → X) (q : Puncture) (L : ℝ) (z : ℝ × ℝ) : X :=
  u (endChart q (max (-z.1) (L / 2), z.2))

private theorem continuous_endBeyondMap (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 0 < L) : Continuous (endBeyondMap u q L) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    fun z ↦ endChart_mem_of_nonneg hq ((by linarith : (0 : ℝ) ≤ L / 2).trans (le_max_right _ _))
      z.2

omit [TopologicalSpace X] in
private theorem endBeyondMap_mk_zero (u : ℝ × ℝ → X) (q : Puncture) (L s : ℝ) :
    endBeyondMap u q L (s, 0) = endBeyondMap u q L (s, 1) := by
  simpa [endBeyondMap] using congrArg u (endChart_add_one q (max (-s) (L / 2)) 0).symm

/-- As `s → -∞`, the loops of the end cylinder converge to the asymptotic loop of the end. -/
private theorem tendsto_endBeyondMap_atBot {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    Tendsto (endBeyondMap u q L) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine ((hγ t).comp (tendsto_neg_atBot_atTop.prodMap tendsto_id)).congr' ?_
  filter_upwards [(eventually_le_atBot (-(L / 2))).prod_inl (𝓝 (t : ℝ))] with z hz
  simp [endBeyondMap, Prod.map, max_eq_left (le_neg.2 hz)]

/-- As `s → ∞`, the loops of the end cylinder are eventually the neck loop. -/
private theorem tendsto_endBeyondMap_atTop (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 0 < L) (t : I) :
    Tendsto (endBeyondMap u q L) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere_of_thricePuncturedSphereReal q L hu) hq hL
        t)) := by
  have hc := continuous_apply_endChart_of_nonneg hu hq (by linarith : 0 ≤ L / 2)
  rw [plumbedNeckLoop_apply]
  refine ((hc.tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_ge_atTop (-(L / 2))).prod_inl (𝓝 (t : ℝ))] with z hz
  simp [endBeyondMap, max_eq_right (neg_le.1 hz)]

/-- **The end cylinder as a free homotopy of loops.** For a map `u` continuous on the pair of pants
whose loops `t ↦ u(φ_q(s, t))` along the input end `q` converge to the loop `γ` as `s → ∞`, the
part `s ≥ L/2` of the end, beyond the middle circle of the neck, traces a free homotopy of loops
from `γ` to the neck loop `t ↦ u(φ_q(L/2, t))` (`TauCeti.asymptoticLoopHomotopy`). -/
def plumbedEndHomotopy (hu : ContinuousOn u thricePuncturedSphereReal) (hq : q ≠ inf)
    (hL : 0 < L) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    HomotopyWith γ.toContinuousMap
      (plumbedNeckLoop (continuousOn_plumbedSphere_of_thricePuncturedSphereReal q L hu) hq
        hL).toContinuousMap fun g ↦ g 0 = g 1 :=
  asymptoticLoopHomotopy (continuous_endBeyondMap hu hq hL) (endBeyondMap_mk_zero u q L)
    (tendsto_endBeyondMap_atBot hγ) (tendsto_endBeyondMap_atTop hu hq hL)

/-- At a time `r ∈ (0, 1)`, the loop of the end cylinder is the loop of `u` along the end at the
height `max (-log (r / (1 - r))) (L/2)`. -/
theorem plumbedEndHomotopy_apply_of_mem_Ioo (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 0 < L) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) {r : I}
    (hr : (r : ℝ) ∈ Ioo 0 1) (t : I) :
    plumbedEndHomotopy hu hq hL hγ (r, t) =
      u (endChart q (max (-Real.log (r / (1 - r))) (L / 2), t)) :=
  asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t

end EndCylinder

/-! ### The receiving half and the end cylinder along the input end -/

section Deformation

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

omit [TopologicalSpace X] in
/-- The receiving half of `u` is `u` composed with the receiving half of the identity, the radial
clamp read in real coordinates. -/
private theorem plumbedReceivingMap_eq_apply_plumbedReceivingMap_id (z : ℝ × ℝ) :
    plumbedReceivingMap q L u z = u (plumbedReceivingMap q L id z) := by
  rw [plumbedReceivingMap_apply, plumbedReceivingMap_apply, id]

omit [TopologicalSpace X] in
/-- The receiving half of `u` at the input `q` agrees with `u` on the input loops at height `0`,
the base point `u(1/2)` included. -/
private theorem plumbedReceivingMap_endChart_zero (hq : q ≠ inf) (hL : 2 ≤ L) (p : Puncture)
    (t : ℝ) : plumbedReceivingMap q L u (endChart p (0, t)) = u (endChart p (0, t)) :=
  plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos hq hL
    (fst_positiveEndCoord_endChart_zero_nonpos q p t)

/-- The receiving half of `u` at the input `q` has the input loops of `u` at height `0`. -/
private theorem pairOfPantsInputLoop_plumbedReceivingMap_apply (hq : q ≠ inf) (hL : 2 ≤ L)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hR : ContinuousOn (plumbedReceivingMap q L u) thricePuncturedSphereReal) ⦃p : Puncture⦄
    (hp : p ≠ inf) (t : I) : pairOfPantsInputLoop hR hp t = pairOfPantsInputLoop hu hp t := by
  simpa using plumbedReceivingMap_endChart_zero (u := u) hq hL p t

/-- The receiving half of `u` at the input `q` traces the same loops as `u` along the core and the
output end, at every time in `(0, 1)`. -/
private theorem pairOfPantsOutputHomotopy_plumbedReceivingMap_apply (hq : q ≠ inf) (hL : 2 ≤ L)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hR : ContinuousOn (plumbedReceivingMap q L u) thricePuncturedSphereReal) {y : X}
    {γ : Path y y} (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hγ' : ∀ t : I,
      Tendsto (plumbedReceivingMap q L u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (r t : I) (hr : (r : ℝ) ∈ Ioo 0 1) :
    pairOfPantsOutputHomotopy hR hγ' (r, t) = pairOfPantsOutputHomotopy hu hγ (r, t) := by
  rw [pairOfPantsOutputHomotopy_apply_of_mem_Ioo _ _ hr,
    pairOfPantsOutputHomotopy_apply_of_mem_Ioo _ _ hr]
  exact plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos hq hL
    (fst_positiveEndCoord_pairOfPantsOutputSweep_nonpos hq _)

/-- The receiving half of `u` at the input `q` traces the same loops as `u` along the other input
end `p`, at every time in `(0, 1)`. -/
private theorem pairOfPantsInputHomotopy_plumbedReceivingMap_apply (hq : q ≠ inf) (hL : 2 ≤ L)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hR : ContinuousOn (plumbedReceivingMap q L u) thricePuncturedSphereReal) {p : Puncture}
    (hp : p ≠ inf) (hpq : p ≠ q) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hγ' : ∀ t : I,
      Tendsto (plumbedReceivingMap q L u ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (r t : I) (hr : (r : ℝ) ∈ Ioo 0 1) :
    pairOfPantsInputHomotopy hR hp hγ' (r, t) = pairOfPantsInputHomotopy hu hp hγ (r, t) := by
  rw [pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr,
    pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr]
  refine plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos hq hL
    (fst_positiveEndCoord_endChart_nonpos_of_ne hpq.symm ?_)
  rw [endSign_eq_one hp, one_mul]
  exact le_max_right _ _

/-- The point of the end `q` at height `x` and angle `t`, moved towards the circle `s_q = L/2` of
the neck: the point of the segment, with parameter `μ`, from the point at height `min x (L/2)` to
the image of the point at height `x` under the radial clamp of the receiving half. Both ends of the
segment lie on the ray from the puncture through the point at height `x`. -/
private def neckPoint (q : Puncture) (L μ x t : ℝ) : ℝ × ℝ :=
  (1 - μ) • endChart q (min x (L / 2), t) + μ • plumbedReceivingMap q L id (endChart q (x, t))

/-- About the center of the end, the point `neckPoint q L μ x t` is the combination, with the
weights `1 - μ` and `μ`, of the point at height `min x (L/2)` and of the clamped point at height
`x`. -/
private theorem symm_neckPoint_sub_endCenter (q : Puncture) (L μ x t : ℝ) :
    Complex.equivRealProdCLM.symm (neckPoint q L μ x t) - q.endCenter =
      ((1 - μ : ℝ) : ℂ) * (q.cylindricalEndLift (min x (L / 2) + t * Complex.I) - q.endCenter) +
        (μ : ℂ) * (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))
          (q.cylindricalEndLift (x + t * Complex.I)) - q.endCenter) := by
  rw [neckPoint, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    plumbedReceivingMap_apply, id, equivRealProdCLM_symm_realChart,
    equivRealProdCLM_symm_endChart, equivRealProdCLM_symm_endChart]
  simp only [Complex.equivRealProdCLM_symm_apply]
  push_cast
  ring

/-- **The segment from the clamped point stays in the pair of pants.** Both of its ends lie on the
ray from the center `c_q` of the end through the point at height `x ≥ 0`, at distance at most `1/2`
from `c_q`, so every point of the segment does: it is neither `c_q` nor the other finite
puncture. -/
private theorem neckPoint_mem (hq : q ≠ inf) (hL : 2 < L) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : neckPoint q L μ x t ∈ thricePuncturedSphereReal := by
  set a := q.endRadius (L / 2)
  set b := q.endRadius (L / 2 - 1)
  set v := q.cylindricalEndLift (x + t * Complex.I) - q.endCenter
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 (q.cylindricalEndLift_sub_endCenter_ne_zero _)
  have hnv : ‖v‖ = q.endRadius x := by
    simpa using q.norm_cylindricalEndLift_sub_endCenter (x + t * Complex.I)
  -- The two ends of the segment are the positive multiples `e • v` and `f • v` of `v` about `c_q`.
  set e := Real.exp (2 * Real.pi * (x - min x (L / 2)))
  set f := smoothLowerTruncation a b ‖v‖ / ‖v‖
  have hA : q.cylindricalEndLift (min x (L / 2) + t * Complex.I) - q.endCenter = (e : ℂ) * v :=
    q.cylindricalEndLift_sub_endCenter_eq_exp_mul x (min x (L / 2)) t
  have hB : radialClamp q.endCenter a b (q.cylindricalEndLift (x + t * Complex.I)) -
      q.endCenter = (f : ℂ) * v := by
    rw [radialClamp_def, add_sub_cancel_left, radialRescale_apply, Complex.real_smul]
  have hρ := smoothLowerTruncation_mem_uIcc a b ‖v‖
  have hfpos : 0 < f := div_pos ((q.endRadius_pos _).trans_le
    (le_smoothLowerTruncation ((q.endRadius_le_endRadius_iff).2 (by linarith)) ‖v‖)) hvpos
  have hκ : 0 < (1 - μ) * e + μ * f := by
    rcases hμ₁.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.exp_pos _))
        (mul_nonneg hμ₀ hfpos.le)
    · simpa using hfpos
  have hnorm : ‖Complex.equivRealProdCLM.symm (neckPoint q L μ x t) - q.endCenter‖ =
      ((1 - μ) * e + μ * f) * ‖v‖ := by
    have hP : Complex.equivRealProdCLM.symm (neckPoint q L μ x t) - q.endCenter =
        (((1 - μ) * e + μ * f : ℝ) : ℂ) * v := by
      rw [symm_neckPoint_sub_endCenter, hA, hB]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hP, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  -- The distances `e ‖v‖` and `f ‖v‖` of the two ends from `c_q` are at most `1/2`.
  have he : e * ‖v‖ ≤ 1 / 2 := by
    have h := q.norm_cylindricalEndLift_sub_endCenter (min x (L / 2) + t * Complex.I)
    rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h
    rw [h]
    exact endRadius_le_half hq (le_min hx (by linarith))
  have hf : f * ‖v‖ ≤ 1 / 2 := by
    rw [div_mul_cancel₀ _ hvpos.ne']
    exact hρ.2.trans (max_le (endRadius_le_half hq (by linarith)) (hnv ▸ endRadius_le_half hq hx))
  refine ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq (fun h ↦ ?_) ?_
  · rw [h, sub_self, norm_zero] at hnorm
    exact (mul_pos hκ hvpos).ne' hnorm.symm
  · rw [hnorm]
    nlinarith

end Deformation

section Family

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- The family of cylinders deforming the part of the input end `q` of `u` inside the middle
circle of the neck, read backwards and with the part beyond the circle pushed onto it, into the
input end of the receiving half: the member `μ` is `u` at the point `neckPoint q L μ` at the height
`max (-s) 0`. -/
private def neckFamily (u : ℝ × ℝ → X) (q : Puncture) (L : ℝ) (μ : I) (z : ℝ × ℝ) : X :=
  u (neckPoint q L μ (max (-z.1) 0) z.2)

private theorem continuous_neckFamily (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 2 < L) :
    Continuous fun p : I × ℝ × ℝ ↦ neckFamily u q L p.1 p.2 := by
  refine hu.comp_continuous ?_ fun p ↦
    neckPoint_mem hq hL p.1.property.1 p.1.property.2 (le_max_right _ _) _
  have hR : ContinuousOn (plumbedReceivingMap q L id) thricePuncturedSphereReal :=
    continuousOn_plumbedReceivingMap (u := id) continuousOn_id hq hL
  have hE : Continuous fun p : I × ℝ × ℝ ↦ endChart q (max (-p.2.1) 0, p.2.2) :=
    (contDiff_endChart q 0).continuous.comp (by fun_prop)
  have hB : Continuous fun p : I × ℝ × ℝ ↦
      plumbedReceivingMap q L id (endChart q (max (-p.2.1) 0, p.2.2)) :=
    hR.comp_continuous hE fun p ↦ endChart_mem_of_nonneg hq (le_max_right _ _) _
  have hA : Continuous fun p : I × ℝ × ℝ ↦ endChart q (min (max (-p.2.1) 0) (L / 2), p.2.2) :=
    (contDiff_endChart q 0).continuous.comp (by fun_prop)
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul hA).add
    ((continuous_subtypeVal.comp continuous_fst).smul hB)

omit [TopologicalSpace X] in
private theorem neckFamily_mk_zero (u : ℝ × ℝ → X) (q : Puncture) (L : ℝ) (μ : I) (s : ℝ) :
    neckFamily u q L μ (s, 0) = neckFamily u q L μ (s, 1) := by
  have h (y : ℝ) : endChart q (y, 1) = endChart q (y, 0) := by
    simpa using endChart_add_one q y 0
  simp only [neckFamily, neckPoint, h]

/-- As `s → -∞`, the members of the family are eventually the neck loop, locally uniformly in the
member: beyond the middle circle both ends of the segment are the point of the circle. -/
private theorem tendsto_neckFamily_atBot (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 0 < L) (μ : I) (t : I) :
    Tendsto (fun p : I × ℝ × ℝ ↦ neckFamily u q L p.1 p.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere_of_thricePuncturedSphereReal q L hu) hq hL
        t)) := by
  have hc := continuous_apply_endChart_of_nonneg hu hq (by linarith : 0 ≤ L / 2)
  rw [plumbedNeckLoop_apply]
  refine ((hc.tendsto (t : ℝ)).comp (tendsto_snd.comp tendsto_snd)).congr' ?_
  filter_upwards [((eventually_le_atBot (-(L / 2))).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)]
    with p hp
  have hx : L / 2 ≤ max (-p.2.1) 0 := (le_neg.2 hp).trans (le_max_left _ _)
  simp only [Function.comp_apply, neckFamily, neckPoint, min_eq_right hx,
    plumbedReceivingMap_endChart_of_le hx, id, ← add_smul, sub_add_cancel, one_smul]

/-- As `s → ∞`, the members of the family are eventually the input loop of `u` at height `0`:
the radial clamp does not move the circle of radius `1/2`. -/
private theorem tendsto_neckFamily_atTop (hu : ContinuousOn u thricePuncturedSphereReal)
    (hq : q ≠ inf) (hL : 2 ≤ L) (μ : I) (t : I) :
    Tendsto (fun p : I × ℝ × ℝ ↦ neckFamily u q L p.1 p.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (pairOfPantsInputLoop hu hq t)) := by
  have hc := continuous_apply_endChart_of_nonneg hu hq le_rfl
  rw [pairOfPantsInputLoop_apply]
  refine ((hc.tendsto (t : ℝ)).comp (tendsto_snd.comp tendsto_snd)).congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)]
    with p hp
  have hx : max (-p.2.1) 0 = 0 := max_eq_right (neg_nonpos.2 hp)
  have hid : plumbedReceivingMap q L id (endChart q (0, p.2.2)) = endChart q (0, p.2.2) :=
    plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos hq hL
      (fst_positiveEndCoord_endChart_zero_nonpos q q _)
  simp only [Function.comp_apply, neckFamily, neckPoint, hx, min_eq_left (by linarith : 0 ≤ L / 2),
    hid, ← add_smul, sub_add_cancel, one_smul]

end Family

/-! ### Transport of cap classes along the input end -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

/-- **Lifting cap classes along an input end, cut at the neck.** Lifting a cap class of the
asymptotic loop of the input end `q` of `u` along that end is lifting it along the end cylinder
beyond the middle circle of the neck (`TauCeti.Floer.plumbedEndHomotopy`), and then along a free
homotopy of loops, from the neck loop to the input loop of `u` at height `0`, whose loops are those
of the input end of the receiving half. -/
private theorem exists_transportAlong_pairOfPantsInputHomotopy_eq
    (hu : ContinuousOn u thricePuncturedSphereReal) (hq : q ≠ inf) (hL : 4 < L) {y : X}
    {γ : Path y y} (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    ∃ G : HomotopyWith
        (plumbedNeckLoop (continuousOn_plumbedSphere_of_thricePuncturedSphereReal q L hu) hq
          (by linarith)).toContinuousMap
        (pairOfPantsInputLoop hu hq).toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : I, (r : ℝ) ∈ Ioo 0 1 →
        G (r, t) = plumbedReceivingMap q L u (endChart q (max (-Real.log (r / (1 - r))) 0, t))) ∧
      ∀ κ : SphericalCapClass ω c γ, transportAlong (pairOfPantsInputHomotopy hu hq hγ) κ =
        transportAlong G (transportAlong (plumbedEndHomotopy hu hq (by linarith) hγ) κ) := by
  have hmk (μ : I) {l : Filter (ℝ × ℝ)} :
      Tendsto (fun z : ℝ × ℝ ↦ (μ, z)) l (𝓝 μ ×ˢ l) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hW := continuous_neckFamily hu hq (by linarith : 2 < L)
  have hw (μ : I) : Continuous (neckFamily u q L μ) := hW.comp (Continuous.prodMk_right μ)
  have h₀ (μ : I) (t : I) := (tendsto_neckFamily_atBot hu hq (by linarith) μ t).comp (hmk μ)
  have h₁ (μ : I) (t : I) := (tendsto_neckFamily_atTop hu hq (by linarith) μ t).comp (hmk μ)
  -- The free homotopies of the members of the family.
  let Φ : I → HomotopyWith
      (plumbedNeckLoop (continuousOn_plumbedSphere_of_thricePuncturedSphereReal q L hu) hq
        (by linarith)).toContinuousMap
      (pairOfPantsInputLoop hu hq).toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    asymptoticLoopHomotopy (hw μ) (neckFamily_mk_zero u q L μ) (h₀ μ) (h₁ μ)
  have hΦ : Continuous fun p : I × I × I ↦ Φ p.1 p.2 :=
    continuous_asymptoticLoopHomotopy_family hw (neckFamily_mk_zero u q L) h₀ h₁ hW
      ((Path.continuous _).comp continuous_snd) ((Path.continuous _).comp continuous_snd)
      (tendsto_neckFamily_atBot hu hq (by linarith)) (tendsto_neckFamily_atTop hu hq (by linarith))
  have hΦr (μ : I) {r : I} (hr : (r : ℝ) ∈ Ioo 0 1) (t : I) :
      Φ μ (r, t) = neckFamily u q L μ (Real.log (r / (1 - r)), t) :=
    asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t
  refine ⟨Φ 1, fun r t hr ↦ ?_, fun κ ↦ ?_⟩
  · rw [hΦr 1 hr, plumbedReceivingMap_eq_apply_plumbedReceivingMap_id]
    simp [neckFamily, neckPoint]
  -- Cut the input end at the middle circle of the neck, and deform its inner part.
  rw [← transportAlong_eq_of_continuous Φ hΦ]
  refine transportAlong_eq_transportAlong_transportAlong_of_cut (w := fun z ↦
    u (endChart q (max (-z.1) 0, z.2))) (-(L / 2)) (fun t ↦ ?_) (fun r t hr ↦ ?_)
    (fun r t hr ↦ ?_) (fun r t hr ↦ ?_) κ
  · rw [plumbedNeckLoop_apply, neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ L / 2)]
  · exact pairOfPantsInputHomotopy_apply_of_mem_Ioo hu hq hγ hr t
  · dsimp only
    rw [plumbedEndHomotopy_apply_of_mem_Ioo hu hq _ hγ hr t, ← max_neg_neg, neg_neg,
      max_eq_left ((by linarith : (0 : ℝ) ≤ L / 2).trans (le_max_right _ _))]
  · dsimp only
    rw [hΦr 0 hr, ← min_neg_neg, neg_neg, max_min_distrib_right,
      max_eq_left (by linarith : (0 : ℝ) ≤ L / 2)]
    simp [neckFamily, neckPoint]


/-- Two pairs of pants whose input loops at height `0`, input ends and cores with output ends trace
the same loops, at every time in `(0, 1)`, glue cap classes alike. The base points of the input
loops are equal only propositionally, which is why the loops are compared value by value. -/
private theorem transportAlong_pantsGlue_congr {z₀ z₁ y b b' : X} {δ₀ : Path z₀ z₀}
    {δ₁ : Path z₁ z₁} {γ : Path y y} {ℓ₀ ℓ₁ : Path b b} {ℓ₀' ℓ₁' : Path b' b'} (hb : b' = b)
    (h₀ : ∀ t, ℓ₀' t = ℓ₀ t) (h₁ : ∀ t, ℓ₁' t = ℓ₁ t)
    {O : HomotopyWith (ℓ₀.collaredTrans ℓ₁).toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1}
    {O' : HomotopyWith (ℓ₀'.collaredTrans ℓ₁').toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1}
    (hO : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → O' (r, t) = O (r, t))
    {F₀ : HomotopyWith δ₀.toContinuousMap ℓ₀.toContinuousMap fun g ↦ g 0 = g 1}
    {F₀' : HomotopyWith δ₀.toContinuousMap ℓ₀'.toContinuousMap fun g ↦ g 0 = g 1}
    (hF₀ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₀' (r, t) = F₀ (r, t))
    {F₁ : HomotopyWith δ₁.toContinuousMap ℓ₁.toContinuousMap fun g ↦ g 0 = g 1}
    {F₁' : HomotopyWith δ₁.toContinuousMap ℓ₁'.toContinuousMap fun g ↦ g 0 = g 1}
    (hF₁ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₁' (r, t) = F₁ (r, t))
    (a₀ : SphericalCapClass ω c δ₀) (a₁ : SphericalCapClass ω c δ₁) :
    transportAlong O' (pantsGlue (Groupoid.inv (Path.collaredTransHom ℓ₀' ℓ₁'))
        (transportAlong F₀' a₀) (transportAlong F₁' a₁)) =
      transportAlong O (pantsGlue (Groupoid.inv (Path.collaredTransHom ℓ₀ ℓ₁))
        (transportAlong F₀ a₀) (transportAlong F₁ a₁)) := by
  subst hb
  obtain rfl : ℓ₀' = ℓ₀ := Path.ext (funext h₀)
  obtain rfl : ℓ₁' = ℓ₁ := Path.ext (funext h₁)
  obtain rfl := HomotopyWith.ext_of_mem_Ioo hO
  obtain rfl := HomotopyWith.ext_of_mem_Ioo hF₀
  obtain rfl := HomotopyWith.ext_of_mem_Ioo hF₁
  rfl

section Left

variable {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y} (hL : 4 < L)
  (hu : ContinuousOn u thricePuncturedSphereReal)
  (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing caps along a pair of pants with a cylinder along the input `0`.** For a map `u` of the
pair of pants and the middle circle `s_0 = L/2` of a neck in its input end `0`, gluing cap classes
`q₀` of `γ₀` and `q₁` of `γ₁` along the seamed pair of pants of `u` is lifting `q₀` along the end
cylinder beyond the circle, moving it along the neck seam, and gluing it with `q₁` along the seamed
pair of pants of the receiving half. -/
theorem pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomLeft hL
          (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) hγ₁ hγ)
        (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide) hL hγ)
          (transportAlong (plumbedEndHomotopy hu (by decide) (by linarith) hγ₀) q₀))
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  have hu' := continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu
  obtain ⟨G, hG, hT⟩ := exists_transportAlong_pairOfPantsInputHomotopy_eq (ω := ω) (c := c) hu
    (q := zero) (by decide) hL hγ₀
  have hR := continuousOn_plumbedReceivingMap hu' (by decide) (by linarith)
  rw [pantsGlue_pairOfPantsHom, hT, plumbedReceivingHomLeft_def]
  refine Eq.trans ?_ (pantsGlue_pairOfPantsHom hR _ _ _ _ _).symm
  have hl := pairOfPantsInputLoop_plumbedReceivingMap_apply (by decide) (by linarith) hu hR
  refine (transportAlong_pantsGlue_congr (by simpa using hl (p := zero) (by decide) 0)
    (hl (by decide)) (hl (by decide))
    (pairOfPantsOutputHomotopy_plumbedReceivingMap_apply (by decide) (by linarith) hu hR _ _)
    (fun r t hr ↦ by rw [pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr, hG r t hr])
    (pairOfPantsInputHomotopy_plumbedReceivingMap_apply (by decide) (by linarith) hu hR
      (by decide) (by decide) _ _) _ _).symm

/-- **The class of a pair of pants with a cylinder along the input `0` is the sum of the classes of
its pieces.** Relative to cap classes `q₀` of `γ₀`, `q₁` of `γ₁` and `q` of `γ`, the class of the
seamed pair of pants of `u` is the class of the receiving half, relative to a cap class `r` of the
neck loop, `q₁` and `q`, plus the class of the end cylinder relative to `q₀` and `r`, whatever `r`
is. -/
theorem productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_left
    [PathConnectedSpace X] [Nonempty (RawCap γ)]
    [Nonempty (RawCap (plumbedNeckLoop
      (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))]
    (r : SphericalCapClass ω c (plumbedNeckLoop
      (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁)
    (q : SphericalCapClass ω c γ) :
    productClass (fun q₀ q₁ ↦ pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
        (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁)) q₀ q₁ q =
      productClass (fun r q₁ ↦ pantsGlue (plumbedReceivingHomLeft hL
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) hγ₁ hγ)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide) hL hγ)
            r)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal zero L hu) (by decide) hL
            (by decide) (by decide) hγ₁ hγ) q₁)) r q₁ q +
        cylinderClass (transportAlong (plumbedEndHomotopy hu (by decide) (by linarith) hγ₀))
          q₀ r := by
  simp_rw [pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomLeft hL hu hγ₀ hγ₁ hγ]
  rw [productClass_eq_cylinderClass_fst, productClass_eq_cylinderClass_fst]
  -- Unify the right side first, which determines the two cylinders.
  symm
  exact (cylinderClass_comp _ _ (fun γ D ↦ by rw [transport_vadd, pantsGlue_vadd_left]) q₀ r q).symm

end Left

section Right

variable {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y} (hL : 4 < L)
  (hu : ContinuousOn u thricePuncturedSphereReal)
  (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing caps along a pair of pants with a cylinder along the input `1`.** For a map `u` of the
pair of pants and the middle circle `s_1 = L/2` of a neck in its input end `1`, gluing cap classes
`q₀` of `γ₀` and `q₁` of `γ₁` along the seamed pair of pants of `u` is lifting `q₁` along the end
cylinder beyond the circle, moving it along the neck seam, and gluing `q₀` with it along the seamed
pair of pants of the receiving half. -/
theorem pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomRight
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ) (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomRight hL
          (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) hγ₀ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide) hL
          (by decide) (by decide) hγ₀ hγ) q₀)
        (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide) hL hγ)
          (transportAlong (plumbedEndHomotopy hu (by decide) (by linarith) hγ₁) q₁)) := by
  have hu' := continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu
  obtain ⟨G, hG, hT⟩ := exists_transportAlong_pairOfPantsInputHomotopy_eq (ω := ω) (c := c) hu
    (q := one) (by decide) hL hγ₁
  have hR := continuousOn_plumbedReceivingMap hu' (by decide) (by linarith)
  rw [pantsGlue_pairOfPantsHom, hT, plumbedReceivingHomRight_def]
  refine Eq.trans ?_ (pantsGlue_pairOfPantsHom hR _ _ _ _ _).symm
  have hl := pairOfPantsInputLoop_plumbedReceivingMap_apply (by decide) (by linarith) hu hR
  refine (transportAlong_pantsGlue_congr (by simpa using hl (p := zero) (by decide) 0)
    (hl (by decide)) (hl (by decide))
    (pairOfPantsOutputHomotopy_plumbedReceivingMap_apply (by decide) (by linarith) hu hR _ _)
    (pairOfPantsInputHomotopy_plumbedReceivingMap_apply (by decide) (by linarith) hu hR
      (by decide) (by decide) _ _)
    (fun r t hr ↦ by rw [pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr, hG r t hr]) _ _).symm

/-- **The class of a pair of pants with a cylinder along the input `1` is the sum of the classes of
its pieces.** Relative to cap classes `q₀` of `γ₀`, `q₁` of `γ₁` and `q` of `γ`, the class of the
seamed pair of pants of `u` is the class of the receiving half, relative to `q₀`, a cap class `r`
of the neck loop and `q`, plus the class of the end cylinder relative to `q₁` and `r`, whatever `r`
is. -/
theorem productClass_pairOfPantsHom_eq_productClass_add_cylinderClass_right
    [PathConnectedSpace X] [Nonempty (RawCap γ)]
    [Nonempty (RawCap (plumbedNeckLoop
      (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))]
    (r : SphericalCapClass ω c (plumbedNeckLoop
      (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁)
    (q : SphericalCapClass ω c γ) :
    productClass (fun q₀ q₁ ↦ pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
        (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁)) q₀ q₁ q =
      productClass (fun q₀ r ↦ pantsGlue (plumbedReceivingHomRight hL
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) hγ₀ hγ)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide) hL
            (by decide) (by decide) hγ₀ hγ) q₀)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere_of_thricePuncturedSphereReal one L hu) (by decide) hL hγ)
            r)) q₀ r q +
        cylinderClass (transportAlong (plumbedEndHomotopy hu (by decide) (by linarith) hγ₁))
          q₁ r := by
  simp_rw [pantsGlue_pairOfPantsHom_eq_pantsGlue_plumbedReceivingHomRight hL hu hγ₀ hγ₁ hγ]
  rw [productClass_eq_cylinderClass_snd, productClass_eq_cylinderClass_snd]
  -- Unify the right side first, which determines the two cylinders.
  symm
  exact (cylinderClass_comp _ _ (fun γ D ↦ by rw [transport_vadd, pantsGlue_vadd_right]) q₁ r
    q).symm

end Right

end SphericalCapClass

end TauCeti.Floer
