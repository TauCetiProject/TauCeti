/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Angular coefficients of smooth sections of the Möbius line

The transition between the two native trivializations agrees with the sign of the change in
angular lift. Consequently a smooth section of the real Möbius line over the unit circle is
represented by a smooth real function of the angle `t ∈ ℝ`, pulled back along `Circle.exp`
and antiperiodic under `2π`. This gives a concrete section model for spectral computations.
The smooth bundle structure is provided by `TauCeti.Geometry.Manifold.VectorBundle.Moebius.Basic`.

## Main definitions and results

* `moebiusCoordinate`: the coordinate of a section in a standard chart, with
  `moebiusCoordinate_smul_moebiusUnitSection`: there the section is its coordinate times the unit
  section. A section is `Cⁿ`, or differentiable, at a point of a chart iff its coordinate is
  (`contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate`,
  `mdifferentiableAt_section_iff_mdifferentiableAt_moebiusCoordinate`).
* `moebiusAngularLift`: the angular coefficient of a section, with
  `moebiusAngularLift_eventuallyEq_coordinate`: near an angle it is the coordinate in a chart times
  a lift coefficient, whose derivative is zero (`hasDerivAt_moebiusLiftSign_moebiusAngle`).
* `moebiusSectionOfAngularLift`: the inverse construction from an antiperiodic coefficient.
* `moebiusSmoothSectionEquiv`: the ℝ-linear equivalence between smooth sections and smooth
  `2π`-antiperiodic functions.
-/

public noncomputable section

open Bundle Filter Function Manifold Real Set
open scoped ContDiff Manifold Real Topology

namespace TauCeti

/-- The coefficient `cos ((t - θ) / 2)`, which is ±1 when `t` and `θ` lift the same
point of the circle. -/
def moebiusLiftSign (t θ : ℝ) : ℝ := cos ((t - θ) / 2)

theorem moebiusLiftSign_apply (t θ : ℝ) : moebiusLiftSign t θ = cos ((t - θ) / 2) := (rfl)

@[simp]
theorem moebiusLiftSign_self (t : ℝ) : moebiusLiftSign t t = 1 := by
  simp [moebiusLiftSign]

/-- The lift coefficient is symmetric in its two angles. -/
theorem moebiusLiftSign_comm (t θ : ℝ) : moebiusLiftSign t θ = moebiusLiftSign θ t := by
  have hangle : (t - θ) / 2 = -((θ - t) / 2) := by ring
  rw [moebiusLiftSign_apply, moebiusLiftSign_apply, hangle, cos_neg]

/-- Shifting the first lift by one turn reverses the lift coefficient. -/
@[simp]
theorem moebiusLiftSign_add_two_pi (t θ : ℝ) :
    moebiusLiftSign (t + 2 * π) θ = -moebiusLiftSign t θ := by
  rw [moebiusLiftSign_apply, moebiusLiftSign_apply]
  have h : (t + 2 * π - θ) / 2 = (t - θ) / 2 + π := by ring
  rw [h, cos_add_pi]

/-- Shifting the second lift by one turn reverses the lift coefficient. -/
@[simp]
theorem moebiusLiftSign_add_two_pi_right (t θ : ℝ) :
    moebiusLiftSign t (θ + 2 * π) = -moebiusLiftSign t θ := by
  rw [moebiusLiftSign_apply, moebiusLiftSign_apply]
  have h : (t - (θ + 2 * π)) / 2 = (t - θ) / 2 - π := by ring
  rw [h, cos_sub_pi]

/-- Lift coefficients compose when the first two angles lift the same circle point. -/
theorem moebiusLiftSign_mul (t θ r : ℝ) (h : Circle.exp t = Circle.exp θ) :
    moebiusLiftSign t θ * moebiusLiftSign θ r = moebiusLiftSign t r := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hsin : sin ((t - θ) / 2) = 0 := by
    have hangle : (t - θ) / 2 = k * π := by rw [hk]; ring
    rw [hangle, sin_int_mul_pi]
  have hangle : (t - r) / 2 = (t - θ) / 2 + (θ - r) / 2 := by ring
  rw [moebiusLiftSign_apply, moebiusLiftSign_apply, moebiusLiftSign_apply,
    hangle, cos_add, hsin, zero_mul, sub_zero]

/-- The lift coefficient is ±1 for two lifts of the same circle point. -/
theorem moebiusLiftSign_eq_one_or_eq_neg_one (t θ : ℝ) (h : Circle.exp t = Circle.exp θ) :
    moebiusLiftSign t θ = 1 ∨ moebiusLiftSign t θ = -1 := by
  have hsq := moebiusLiftSign_mul t θ t h
  rw [moebiusLiftSign_comm θ t, moebiusLiftSign_self, ← sq] at hsq
  exact sq_eq_one_iff.1 hsq

/-- In the frame of chart `i`, a section is represented by its second coordinate. -/
def moebiusCoordinate (i : Bool) (s : ∀ z, moebiusCore.Fiber z) (z : Circle) : ℝ :=
  (moebiusCore.localTriv i ⟨z, s z⟩).2

theorem moebiusCoordinate_apply (i : Bool) (s : ∀ z, moebiusCore.Fiber z) (z : Circle) :
    moebiusCoordinate i s z = (moebiusCore.localTriv i ⟨z, s z⟩).2 := (rfl)

/-- The standard Möbius unit section has coefficient one on its chart. -/
@[simp] theorem moebiusCoordinate_moebiusUnitSection (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) :
    moebiusCoordinate i (moebiusUnitSection i) z = 1 := by
  have hz' : z ∈ (moebiusCore.localTriv i).baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  rw [moebiusCoordinate_apply, moebiusUnitSection_apply, Trivialization.symmL_apply _ hz',
    (moebiusCore.localTriv i).apply_mk_symm hz']

/-- On chart `i`, a section is its coordinate times the unit section of the chart. -/
theorem moebiusCoordinate_smul_moebiusUnitSection (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (s : ∀ z, moebiusCore.Fiber z) :
    moebiusCoordinate i s z • moebiusUnitSection i z = s z := by
  have hz' : z ∈ (moebiusCore.localTriv i).baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  rw [moebiusUnitSection_apply, ← map_smul, smul_eq_mul, mul_one, Trivialization.symmL_apply _ hz',
    moebiusCoordinate_apply]
  exact (moebiusCore.localTriv i).symm_apply_apply_mk hz' (s z)

/-- A section is Cⁿ at a point of chart `i` iff its chart-`i` coordinate is Cⁿ there. -/
theorem contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate {n : ℕ∞ω} (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (s : ∀ z, moebiusCore.Fiber z) :
    ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) z ↔
      ContMDiffAt (𝓡 1) 𝓘(ℝ) n (moebiusCoordinate i s) z :=
  (moebiusCore.localTriv i).contMDiffAt_section_iff (by simpa using hz)

/-- A section is differentiable at a point of chart `i` iff its chart-`i` coordinate is. -/
theorem mdifferentiableAt_section_iff_mdifferentiableAt_moebiusCoordinate (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (s : ∀ z, moebiusCore.Fiber z) :
    MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) (fun x ↦ TotalSpace.mk' ℝ x (s x)) z ↔
      MDifferentiableAt (𝓡 1) 𝓘(ℝ) (moebiusCoordinate i s) z :=
  (moebiusCore.localTriv i).mdifferentiableAt_section_iff (𝓡 1) s (by simpa using hz)

private theorem moebiusCoordChange_eq_liftSign {i j : Bool} {z : Circle}
    (hi : z ∈ moebiusBaseSet i) (hj : z ∈ moebiusBaseSet j) (v : ℝ) :
    moebiusCore.coordChange i j z v =
      moebiusLiftSign (moebiusAngle j z) (moebiusAngle i z) * v := by
  by_cases h : i = j
  · subst j
    simp
  have hne := im_ne_zero_of_mem_moebiusBaseSet h hi hj
  rcases hne.lt_or_gt with hn | hp
  · cases i <;> cases j <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true]
    all_goals
      rw [moebiusCore_coordChange, ite_eq_right (by decide), moebiusSign_of_neg hn,
        moebiusAngle_false_of_im_neg hn]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      simp only [moebiusLiftSign_add_two_pi, moebiusLiftSign_add_two_pi_right,
        moebiusLiftSign_self]
  · rw [moebiusCore_coordChange, ite_eq_right h, moebiusSign_of_pos hp]
    cases i <;> cases j <;> simp [moebiusAngle_false_of_im_pos hp]

/-- The standard Möbius unit section is smooth to every order on its chart domain. -/
theorem contMDiffAt_moebiusUnitSection (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i)
    (n : ℕ∞ω) : ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n
      (fun x ↦ TotalSpace.mk' ℝ x (moebiusUnitSection i x)) z := by
  simp only [moebiusUnitSection_apply]
  exact ((moebiusCore.localTriv i).contMDiffOn_section_symmL subset_rfl
    contMDiffOn_const).contMDiffAt ((moebiusCore.localTriv i).open_baseSet.mem_nhds
      ((moebiusCore_localTriv_baseSet i).symm ▸ hz))

/-- The antiperiodic angular coefficient of a section of the Möbius line. -/
def moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) (t : ℝ) : ℝ :=
  let z := Circle.exp t
  let j := moebiusCore.indexAt z
  moebiusLiftSign t (moebiusAngle j z) * moebiusCoordinate j s z

theorem moebiusAngularLift_apply (s : ∀ z, moebiusCore.Fiber z) (t : ℝ) :
    moebiusAngularLift s t =
      moebiusLiftSign t (moebiusAngle (moebiusCore.indexAt (Circle.exp t)) (Circle.exp t)) *
        moebiusCoordinate (moebiusCore.indexAt (Circle.exp t)) s (Circle.exp t) := (rfl)

/-- The angular lift can be computed in either local trivialization. -/
theorem moebiusAngularLift_eq_coordinate (s : ∀ z, moebiusCore.Fiber z) (i : Bool) {t : ℝ}
    (ht : Circle.exp t ∈ moebiusBaseSet i) :
    moebiusAngularLift s t = moebiusLiftSign t (moebiusAngle i (Circle.exp t)) *
      moebiusCoordinate i s (Circle.exp t) := by
  let z := Circle.exp t
  let j := moebiusCore.indexAt z
  have hj : z ∈ moebiusCore.baseSet j := moebiusCore.mem_baseSet_at z
  have hj' : z ∈ moebiusBaseSet j := mem_moebiusBaseSet_indexAt z
  have hi : z ∈ moebiusCore.baseSet i := (moebiusCore_baseSet i).symm ▸ ht
  have hsgn := moebiusLiftSign_mul t (moebiusAngle i z) (moebiusAngle j z) (by simp [z])
  rw [moebiusAngularLift_apply]
  have hchange : moebiusCoordinate i s z =
      moebiusCore.coordChange j i z (moebiusCoordinate j s z) := by
    simp only [moebiusCoordinate_apply, VectorBundleCore.localTriv_apply]
    exact (moebiusCore.coordChange_comp j j i z ⟨⟨hj, hj⟩, hi⟩ (s z)).symm
  rw [hchange, moebiusCoordChange_eq_liftSign hj' ht, ← mul_assoc, hsgn]

/-- Near `t`, the angular lift is computed in any local trivialization containing
`Circle.exp t`. -/
theorem moebiusAngularLift_eventuallyEq_coordinate (s : ∀ z, moebiusCore.Fiber z) (i : Bool)
    {t : ℝ} (ht : Circle.exp t ∈ moebiusBaseSet i) :
    moebiusAngularLift s =ᶠ[𝓝 t] fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u)) *
      moebiusCoordinate i s (Circle.exp u) := by
  have hopen := (moebiusCore.isOpen_baseSet i).mem_nhds ((moebiusCore_baseSet i).symm ▸ ht)
  filter_upwards [Circle.exp.continuous.continuousAt.eventually_mem hopen] with u hu
  exact moebiusAngularLift_eq_coordinate s i (moebiusCore_baseSet i ▸ hu)

/-- The lift coefficient between `u` and the chart angle of `Circle.exp u` has derivative zero at
every `t` with `Circle.exp t` in the chart. -/
theorem hasDerivAt_moebiusLiftSign_moebiusAngle (i : Bool) {t : ℝ}
    (ht : Circle.exp t ∈ moebiusBaseSet i) :
    HasDerivAt (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) 0 t := by
  have hθ : HasDerivAt (fun u ↦ moebiusAngle i (Circle.exp u)) _ t :=
    (((contMDiffAt_moebiusAngle i ht 1).comp t
      contMDiff_circleExp.contMDiffAt).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hsin : sin ((t - moebiusAngle i (Circle.exp t)) / 2) = 0 :=
    sin_eq_zero_iff_cos_eq.2 <| moebiusLiftSign_apply _ _ ▸
      moebiusLiftSign_eq_one_or_eq_neg_one t _ (circleExp_moebiusAngle i _).symm
  simpa only [moebiusLiftSign_apply, hsin, neg_zero, zero_mul] using
    (((hasDerivAt_id' t).fun_sub hθ).div_const 2).cos

/-- The angular lift of any section is `2π`-antiperiodic. -/
theorem antiperiodic_moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) :
    Antiperiodic (moebiusAngularLift s) (2 * π) := fun t ↦ by
  simp only [moebiusAngularLift_apply, Circle.exp_add_two_pi,
    moebiusLiftSign_add_two_pi, neg_mul]

/-- The angular lift of a Cⁿ section is a Cⁿ function on ℝ. -/
theorem contDiff_moebiusAngularLift {n : ℕ∞ω} {s : ∀ z, moebiusCore.Fiber z}
    (hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x))) :
    ContDiff ℝ n (moebiusAngularLift s) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let i := moebiusCore.indexAt (Circle.exp t)
  have hi : Circle.exp t ∈ moebiusBaseSet i := mem_moebiusBaseSet_indexAt _
  have hcoord :=
    (contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate i hi s).1 (hs (Circle.exp t))
  have hangle := (contMDiffAt_moebiusAngle i hi n).comp t contMDiff_circleExp.contMDiffAt
  have hsign : ContDiffAt ℝ n (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) t :=
    ((contDiffAt_id.sub hangle.contDiffAt).div_const 2).cos
  have h := hsign.mul (hcoord.comp t contMDiff_circleExp.contMDiffAt).contDiffAt
  exact h.congr_of_eventuallyEq (moebiusAngularLift_eventuallyEq_coordinate s i hi)

end TauCeti

/-- A `2π`-antiperiodic function changes between lifts by the Möbius lift coefficient. -/
theorem Function.Antiperiodic.eq_moebiusLiftSign_mul {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) {t θ : ℝ} (h : Circle.exp t = Circle.exp θ) :
    f t = TauCeti.moebiusLiftSign t θ * f θ := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hangle : (t - θ) / 2 = k * π := by rw [hk]; ring
  rw [TauCeti.moebiusLiftSign, hangle, cos_int_mul_pi, ← Int.cast_negOnePow, hk]
  exact hf.add_int_mul_eq k

namespace TauCeti

/-- Recover a section from a real function of the angle `t ∈ ℝ`, pulled back along
`Circle.exp`; antiperiodicity under `2π` ensures the chart coordinates agree. -/
def moebiusSectionOfAngularLift (f : ℝ → ℝ) (z : Circle) : moebiusCore.Fiber z :=
  let i := moebiusCore.indexAt z
  (moebiusCore.localTriv i).symm z (f (moebiusAngle i z))

theorem moebiusSectionOfAngularLift_apply (f : ℝ → ℝ) (z : Circle) :
    moebiusSectionOfAngularLift f z =
      (moebiusCore.localTriv (moebiusCore.indexAt z)).symm z
        (f (moebiusAngle (moebiusCore.indexAt z) z)) := (rfl)

/-- The section reconstructed from an antiperiodic function has the prescribed chart coordinate. -/
theorem moebiusCoordinate_moebiusSectionOfAngularLift {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    moebiusCoordinate i (moebiusSectionOfAngularLift f) z = f (moebiusAngle i z) := by
  let j := moebiusCore.indexAt z
  have hj : z ∈ moebiusCore.baseSet j := moebiusCore.mem_baseSet_at z
  have hj' : z ∈ moebiusBaseSet j := mem_moebiusBaseSet_indexAt z
  have h : z ∈ (moebiusCore.localTriv j).baseSet := (moebiusCore.baseSet_at j) ▸ hj
  rw [moebiusCoordinate_apply, VectorBundleCore.localTriv_apply,
    moebiusSectionOfAngularLift_apply]
  -- The core fibres are definitionally ℝ; expose projections of TotalSpace.mk for the transition.
  change moebiusCore.coordChange j i z ((moebiusCore.localTriv j).symm z (f (moebiusAngle j z))) =
    f (moebiusAngle i z)
  rw [moebiusCore.localTriv_symm_apply j h,
    moebiusCore.coordChange_self j z hj, moebiusCoordChange_eq_liftSign hj' hz]
  exact (hf.eq_moebiusLiftSign_mul (by simp)).symm

/-- A Cⁿ antiperiodic angular coefficient defines a Cⁿ section of the Möbius line. -/
theorem contMDiff_moebiusSectionOfAngularLift {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hanti : Antiperiodic f (2 * π)) :
    ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n
      (fun z ↦ TotalSpace.mk' ℝ z (moebiusSectionOfAngularLift f z)) := by
  intro z
  let i := moebiusCore.indexAt z
  have hi : z ∈ moebiusCore.baseSet i := moebiusCore.mem_baseSet_at z
  have hz : z ∈ moebiusBaseSet i := mem_moebiusBaseSet_indexAt z
  apply (contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate i hz _).2
  refine (hf.contMDiff.contMDiffAt.comp z
    (contMDiffAt_moebiusAngle i hz n)).congr_of_eventuallyEq ?_
  filter_upwards [(moebiusCore.isOpen_baseSet i).mem_nhds hi] with y hy
  exact moebiusCoordinate_moebiusSectionOfAngularLift hanti i ((moebiusCore_baseSet i) ▸ hy)

/-- Reconstructing a section from its angular lift returns the original section. -/
@[simp]
theorem moebiusSectionOfAngularLift_moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) :
    moebiusSectionOfAngularLift (moebiusAngularLift s) = s := by
  funext z
  let i := moebiusCore.indexAt z
  rw [moebiusSectionOfAngularLift_apply, moebiusAngularLift_apply,
    circleExp_moebiusAngle, moebiusLiftSign_self, one_mul, moebiusCoordinate_apply]
  exact (moebiusCore.localTriv i).symm_apply_apply_mk (moebiusCore.mem_baseSet_at z) (s z)

/-- The angular lift of a section reconstructed from an antiperiodic function is that function. -/
theorem moebiusAngularLift_moebiusSectionOfAngularLift {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) :
    moebiusAngularLift (moebiusSectionOfAngularLift f) = f := by
  funext t
  let z := Circle.exp t
  let i := moebiusCore.indexAt z
  have hi : z ∈ moebiusBaseSet i := mem_moebiusBaseSet_indexAt z
  rw [moebiusAngularLift_apply]
  rw [moebiusCoordinate_moebiusSectionOfAngularLift hf i hi]
  exact (hf.eq_moebiusLiftSign_mul (by simp)).symm

/-- Smooth real functions with antiperiod `2π` in the base-angle coordinate. -/
def smoothTwoPiAntiperiodicFunctions : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Antiperiodic f (2 * π)}
  add_mem' := fun {f g} hf hg ↦ ⟨hf.1.add hg.1, fun t ↦ by
    simp only [Pi.add_apply, hf.2 t, hg.2 t, neg_add]⟩
  zero_mem' := ⟨contDiff_const, fun _ ↦ by simp⟩
  smul_mem' := fun r _ hf ↦ ⟨hf.1.const_smul r, hf.2.smul r⟩

@[simp]
theorem mem_smoothTwoPiAntiperiodicFunctions_iff {f : ℝ → ℝ} :
    f ∈ smoothTwoPiAntiperiodicFunctions ↔ ContDiff ℝ ∞ f ∧ Antiperiodic f (2 * π) := (Iff.rfl)

/-- An element of `smoothTwoPiAntiperiodicFunctions` is smooth. -/
theorem smoothTwoPiAntiperiodicFunctions.contDiff (f : smoothTwoPiAntiperiodicFunctions) :
    ContDiff ℝ ∞ (f : ℝ → ℝ) :=
  (mem_smoothTwoPiAntiperiodicFunctions_iff.1 f.property).1

/-- An element of `smoothTwoPiAntiperiodicFunctions` is `2π`-antiperiodic. -/
theorem smoothTwoPiAntiperiodicFunctions.antiperiodic (f : smoothTwoPiAntiperiodicFunctions) :
    Antiperiodic (f : ℝ → ℝ) (2 * π) :=
  (mem_smoothTwoPiAntiperiodicFunctions_iff.1 f.property).2

@[simp]
theorem moebiusCoordinate_add (i : Bool) (s t : ∀ z, moebiusCore.Fiber z) (z : Circle) :
    moebiusCoordinate i (s + t) z = moebiusCoordinate i s z + moebiusCoordinate i t z := by
  simp only [moebiusCoordinate_apply, VectorBundleCore.localTriv_apply, Pi.add_apply]
  exact map_add (moebiusCore.coordChange (moebiusCore.indexAt z) i z) (s z) (t z)

@[simp]
theorem moebiusCoordinate_smul (i : Bool) (r : ℝ) (s : ∀ z, moebiusCore.Fiber z)
    (z : Circle) : moebiusCoordinate i (r • s) z = r * moebiusCoordinate i s z := by
  simp only [moebiusCoordinate_apply, VectorBundleCore.localTriv_apply, Pi.smul_apply]
  exact map_smul (moebiusCore.coordChange (moebiusCore.indexAt z) i z) r (s z)

/-- Taking chart coordinates preserves negation. -/
@[simp]
theorem moebiusCoordinate_neg (i : Bool) (s : ∀ z, moebiusCore.Fiber z) (z : Circle) :
    moebiusCoordinate i (-s) z = -moebiusCoordinate i s z := by
  rw [← neg_one_smul ℝ s, moebiusCoordinate_smul, neg_one_mul]

/-- Taking angular lifts preserves addition of sections. -/
@[simp]
theorem moebiusAngularLift_add (s u : ∀ z, moebiusCore.Fiber z) (t : ℝ) :
    moebiusAngularLift (s + u) t = moebiusAngularLift s t + moebiusAngularLift u t := by
  simp only [moebiusAngularLift_apply, moebiusCoordinate_add, mul_add]

/-- Taking angular lifts preserves real scalar multiplication. -/
@[simp]
theorem moebiusAngularLift_smul (r : ℝ) (s : ∀ z, moebiusCore.Fiber z) (t : ℝ) :
    moebiusAngularLift (r • s) t = r * moebiusAngularLift s t := by
  simp only [moebiusAngularLift_apply, moebiusCoordinate_smul, mul_left_comm]

/-- Taking angular lifts preserves negation. -/
@[simp]
theorem moebiusAngularLift_neg (s : ∀ z, moebiusCore.Fiber z) (t : ℝ) :
    moebiusAngularLift (-s) t = -moebiusAngularLift s t := by
  rw [← neg_one_smul ℝ s, moebiusAngularLift_smul, neg_one_mul]

/-- Reconstructing sections from angular coefficients preserves addition. -/
@[simp]
theorem moebiusSectionOfAngularLift_add (f g : ℝ → ℝ) (z : Circle) :
    moebiusSectionOfAngularLift (f + g) z =
      moebiusSectionOfAngularLift f z + moebiusSectionOfAngularLift g z := by
  have hz : z ∈ (moebiusCore.localTriv (moebiusCore.indexAt z)).baseSet :=
    (moebiusCore.baseSet_at _).symm ▸ moebiusCore.mem_baseSet_at z
  simp only [moebiusSectionOfAngularLift_apply, Pi.add_apply,
    ← Trivialization.symmₗ_apply (R := ℝ) _ hz, map_add]

/-- Reconstructing sections from angular coefficients preserves real scalar multiplication. -/
@[simp]
theorem moebiusSectionOfAngularLift_smul (r : ℝ) (f : ℝ → ℝ) (z : Circle) :
    moebiusSectionOfAngularLift (r • f) z = r • moebiusSectionOfAngularLift f z := by
  have hz : z ∈ (moebiusCore.localTriv (moebiusCore.indexAt z)).baseSet :=
    (moebiusCore.baseSet_at _).symm ▸ moebiusCore.mem_baseSet_at z
  simp only [moebiusSectionOfAngularLift_apply, Pi.smul_apply,
    ← Trivialization.symmₗ_apply (R := ℝ) _ hz, map_smul]

/-- Reconstructing sections from angular coefficients preserves negation. -/
@[simp]
theorem moebiusSectionOfAngularLift_neg (f : ℝ → ℝ) (z : Circle) :
    moebiusSectionOfAngularLift (-f) z = -moebiusSectionOfAngularLift f z := by
  rw [← neg_one_smul ℝ f, moebiusSectionOfAngularLift_smul, neg_one_smul]

/-- The ℝ-linear equivalence between smooth sections of the Möbius line bundle and smooth
`2π`-antiperiodic functions ℝ → ℝ, sending a section to `moebiusAngularLift`. -/
def moebiusSmoothSectionEquiv :
    Cₛ^∞⟮𝓡 1; ℝ, moebiusCore.Fiber⟯ ≃ₗ[ℝ] smoothTwoPiAntiperiodicFunctions where
  toFun s := ⟨moebiusAngularLift s, contDiff_moebiusAngularLift s.contMDiff,
    antiperiodic_moebiusAngularLift s⟩
  invFun f := ⟨moebiusSectionOfAngularLift f,
    contMDiff_moebiusSectionOfAngularLift f.property.1 f.property.2⟩
  left_inv s := ContMDiffSection.coe_inj (moebiusSectionOfAngularLift_moebiusAngularLift s)
  right_inv f := Subtype.ext (moebiusAngularLift_moebiusSectionOfAngularLift f.property.2)
  map_add' s t := by
    apply Subtype.ext
    funext u
    simp [moebiusAngularLift_add]
  map_smul' r s := by
    apply Subtype.ext
    funext t
    simp [moebiusAngularLift_smul, smul_eq_mul]

@[simp]
theorem moebiusSmoothSectionEquiv_apply
    (s : Cₛ^∞⟮𝓡 1; ℝ, moebiusCore.Fiber⟯) (t : ℝ) :
    (moebiusSmoothSectionEquiv s : ℝ → ℝ) t = moebiusAngularLift s t := (rfl)

@[simp]
theorem moebiusSmoothSectionEquiv_symm_apply
    (f : smoothTwoPiAntiperiodicFunctions) (z : Circle) :
    (moebiusSmoothSectionEquiv.symm f : ∀ z, moebiusCore.Fiber z) z =
      moebiusSectionOfAngularLift f z := (rfl)

end TauCeti
