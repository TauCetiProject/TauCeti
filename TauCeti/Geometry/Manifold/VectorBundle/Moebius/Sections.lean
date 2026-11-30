/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Moebius
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angular coefficients of smooth sections of the Möbius line

The transition between the two native trivializations agrees with the sign of the change in
angular lift. Consequently a smooth section of the real Möbius line over the unit circle is
represented by a smooth real function on the angular double cover, antiperiodic under `2π`.
-/

public noncomputable section

open Bundle Filter Function Manifold Real Set
open scoped ContDiff Manifold Real Topology

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

private theorem eventuallyEq_moebiusCoordChange (i j : Bool) {z : Circle}
    (hz : z ∈ moebiusCore.baseSet i ∩ moebiusCore.baseSet j) :
    moebiusCore.coordChange i j =ᶠ[𝓝 z] fun _ ↦ moebiusCore.coordChange i j z := by
  by_cases h : i = j
  · exact Eventually.of_forall (fun _ ↦ by simp [h])
  have hz' := im_ne_zero_of_mem_moebiusBaseSet h
    (by simpa only [moebiusCore_baseSet] using hz.1)
    (by simpa only [moebiusCore_baseSet] using hz.2)
  have him : Continuous (fun w : Circle ↦ (w : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtypeVal
  rcases hz'.lt_or_gt with hn | hp
  · filter_upwards [him.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    simp [h, moebiusSign_of_neg hw, moebiusSign_of_neg hn]
  · filter_upwards [him.continuousAt.eventually (lt_mem_nhds hp)] with w hw
    simp [h, moebiusSign_of_pos hw, moebiusSign_of_pos hp]

/-- The locally constant Möbius transitions define a smooth vector bundle. -/
instance instIsContMDiffMoebiusCore (n : ℕ∞ω) : moebiusCore.IsContMDiff (𝓡 1) n where
  contMDiffOn_coordChange i j _ hz :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_moebiusCoordChange i j hz)).contMDiffWithinAt

instance instMemTrivializationAtlasMoebiusCore (i : Bool) :
    MemTrivializationAtlas (moebiusCore.localTriv i) := ⟨⟨i, rfl⟩⟩

/-- A smooth angle on each of the two Möbius trivialization domains. -/
def moebiusAngle (i : Bool) (z : Circle) : ℝ :=
  if i then Complex.arg (z : ℂ) else Complex.arg (-(z : ℂ)) + π

@[simp]
theorem circleExp_moebiusAngle (i : Bool) (z : Circle) : Circle.exp (moebiusAngle i z) = z := by
  cases i
  · have hneg : Circle.exp (Complex.arg (-(z : ℂ))) = -z := by
      simpa only [Circle.coe_neg] using Circle.exp_arg (-z)
    have hπ : Circle.exp π = -1 := by
      apply Circle.ext
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp [moebiusAngle, Circle.exp_add, hneg, hπ]
  · exact Circle.exp_arg z

theorem contMDiffAt_moebiusAngle (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i)
    (n : ℕ∞ω) : ContMDiffAt (𝓡 1) 𝓘(ℝ) n (moebiusAngle i) z := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere
  cases i
  · have hslit : -(z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      rcases (Circle.im_coe_eq_zero_iff z).1 (by simpa using h.2) with rfl | rfl
      · exact mem_moebiusBaseSet.1 hz (by simp)
      · norm_num at h
    change ContMDiffAt (𝓡 1) 𝓘(ℝ) n (fun w : Circle ↦ Complex.arg (-(w : ℂ)) + π) z
    exact ((Complex.contDiffAt_arg hslit).contMDiffAt.comp z hcoe.neg.contMDiffAt).add
      contMDiffAt_const
  · have hslit : (z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      rcases (Circle.im_coe_eq_zero_iff z).1 h.2 with rfl | rfl
      · norm_num at h
      · exact mem_moebiusBaseSet.1 hz (by simp)
    exact (Complex.contDiffAt_arg hslit).contMDiffAt.comp z hcoe.contMDiffAt

private theorem moebiusAngle_false_of_im_pos {z : Circle} (hz : 0 < (z : ℂ).im) :
    moebiusAngle false z = moebiusAngle true z := by
  simp [moebiusAngle, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

private theorem moebiusAngle_false_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    moebiusAngle false z = moebiusAngle true z + 2 * π := by
  simp only [moebiusAngle, Bool.false_eq_true, ↓reduceIte,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
  ring

/-- The sign relating lifts of the same point on the circle. -/
def moebiusLiftSign (t θ : ℝ) : ℝ := cos ((t - θ) / 2)

theorem moebiusLiftSign_apply (t θ : ℝ) : moebiusLiftSign t θ = cos ((t - θ) / 2) := (rfl)

@[simp]
theorem moebiusLiftSign_self (t : ℝ) : moebiusLiftSign t t = 1 := by
  simp [moebiusLiftSign]

theorem moebiusLiftSign_mul (t θ r : ℝ) (h : Circle.exp t = Circle.exp θ) :
    moebiusLiftSign t θ * moebiusLiftSign θ r = moebiusLiftSign t r := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hsin : sin ((t - θ) / 2) = 0 := by
    rw [show (t - θ) / 2 = k * π by rw [hk]; ring, sin_int_mul_pi]
  rw [moebiusLiftSign, moebiusLiftSign, moebiusLiftSign,
    show (t - r) / 2 = (t - θ) / 2 + (θ - r) / 2 by ring, cos_add, hsin, zero_mul, sub_zero]

theorem moebiusLiftSign_eq_or_eq_neg (t θ : ℝ) (h : Circle.exp t = Circle.exp θ) :
    moebiusLiftSign t θ = 1 ∨ moebiusLiftSign t θ = -1 := by
  have hsymm : moebiusLiftSign θ t = moebiusLiftSign t θ := by
    rw [moebiusLiftSign, moebiusLiftSign, show (θ - t) / 2 = -((t - θ) / 2) by ring, cos_neg]
  have hsq := moebiusLiftSign_mul t θ t h
  rw [hsymm, moebiusLiftSign_self, ← sq] at hsq
  exact sq_eq_one_iff.1 hsq

/-- In the frame of chart `i`, a section is represented by its second coordinate. -/
def moebiusCoordinate (i : Bool) (s : ∀ z, moebiusCore.Fiber z) (z : Circle) : ℝ :=
  (moebiusCore.localTriv i ⟨z, s z⟩).2

theorem moebiusCoordinate_apply (i : Bool) (s : ∀ z, moebiusCore.Fiber z) (z : Circle) :
    moebiusCoordinate i s z = (moebiusCore.localTriv i ⟨z, s z⟩).2 := (rfl)

theorem contMDiffAt_moebiusCoordinate_iff {n : ℕ∞ω} (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (s : ∀ z, moebiusCore.Fiber z) :
    ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) z ↔
      ContMDiffAt (𝓡 1) 𝓘(ℝ) n (moebiusCoordinate i s) z :=
  (moebiusCore.localTriv i).contMDiffAt_section_iff (by simpa using hz)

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
      unfold moebiusLiftSign
      first
      | rw [show (moebiusAngle true z - (moebiusAngle true z + 2 * π)) / 2 = -π by ring,
          cos_neg, cos_pi]
      | rw [show (moebiusAngle true z + 2 * π - moebiusAngle true z) / 2 = π by ring, cos_pi]
  · rw [moebiusCore_coordChange, ite_eq_right h, moebiusSign_of_pos hp]
    cases i <;> cases j <;> simp [moebiusAngle_false_of_im_pos hp]

/-- The antiperiodic angular coefficient of a section of the Möbius line. -/
def moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) (t : ℝ) : ℝ :=
  let z := Circle.exp t
  let j := moebiusCore.indexAt z
  moebiusLiftSign t (moebiusAngle j z) * moebiusCoordinate j s z

/-- The angular lift can be computed in either local trivialization. -/
theorem moebiusAngularLift_eq_coordinate (s : ∀ z, moebiusCore.Fiber z) (i : Bool) {t : ℝ}
    (ht : Circle.exp t ∈ moebiusBaseSet i) :
    moebiusAngularLift s t = moebiusLiftSign t (moebiusAngle i (Circle.exp t)) *
      moebiusCoordinate i s (Circle.exp t) := by
  let z := Circle.exp t
  let j := moebiusCore.indexAt z
  have hj : z ∈ moebiusCore.baseSet j := moebiusCore.mem_baseSet_at z
  have hj' : z ∈ moebiusBaseSet j := (moebiusCore_baseSet j) ▸ hj
  have hi : z ∈ moebiusCore.baseSet i := (moebiusCore_baseSet i).symm ▸ ht
  have hsgn := moebiusLiftSign_mul t (moebiusAngle i z) (moebiusAngle j z) (by simp [z])
  change moebiusLiftSign t (moebiusAngle j z) * moebiusCoordinate j s z =
    moebiusLiftSign t (moebiusAngle i z) * moebiusCoordinate i s z
  have hchange : moebiusCoordinate i s z =
      moebiusCore.coordChange j i z (moebiusCoordinate j s z) := by
    simp only [moebiusCoordinate, VectorBundleCore.localTriv_apply]
    exact (moebiusCore.coordChange_comp j j i z ⟨⟨hj, hj⟩, hi⟩ (s z)).symm
  rw [hchange, moebiusCoordChange_eq_liftSign hj' ht, ← mul_assoc, hsgn]

theorem antiperiodic_moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) :
    Antiperiodic (moebiusAngularLift s) (2 * π) := fun t ↦ by
  unfold moebiusAngularLift
  simp only [Circle.exp_add_two_pi]
  rw [moebiusLiftSign, show (t + 2 * π - moebiusAngle (moebiusCore.indexAt (Circle.exp t))
      (Circle.exp t)) / 2 =
    (t - moebiusAngle (moebiusCore.indexAt (Circle.exp t)) (Circle.exp t)) / 2 + π by ring,
    cos_add_pi, neg_mul, moebiusLiftSign]

theorem contDiff_moebiusAngularLift {n : ℕ∞} {s : ∀ z, moebiusCore.Fiber z}
    (hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x))) :
    ContDiff ℝ n (moebiusAngularLift s) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let i := moebiusCore.indexAt (Circle.exp t)
  have hi : Circle.exp t ∈ moebiusBaseSet i := by
    simpa only [← moebiusCore_baseSet] using moebiusCore.mem_baseSet_at (Circle.exp t)
  have hcoord := (contMDiffAt_moebiusCoordinate_iff i hi s).1 (hs (Circle.exp t))
  have hangle := (contMDiffAt_moebiusAngle i hi n).comp t contMDiff_circleExp.contMDiffAt
  have hsign : ContDiffAt ℝ n (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) t :=
    ((contDiffAt_id.sub hangle.contDiffAt).div_const 2).cos
  have h := hsign.mul (hcoord.comp t contMDiff_circleExp.contMDiffAt).contDiffAt
  refine h.congr_of_eventuallyEq ?_
  have hopen := (moebiusCore.isOpen_baseSet i).mem_nhds
    (show Circle.exp t ∈ moebiusCore.baseSet i by simpa only [moebiusCore_baseSet] using hi)
  filter_upwards [Circle.exp.continuous.continuousAt.eventually_mem hopen] with u hu
  exact moebiusAngularLift_eq_coordinate s i (by simpa only [moebiusCore_baseSet] using hu)

private theorem apply_eq_moebiusLiftSign_mul {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) {t θ : ℝ} (h : Circle.exp t = Circle.exp θ) :
    f t = moebiusLiftSign t θ * f θ := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hangle : (t - θ) / 2 = k * π := by rw [hk]; ring
  rw [moebiusLiftSign, hangle, cos_int_mul_pi, ← Int.cast_negOnePow, hk]
  exact hf.add_int_mul_eq k

/-- Recover a section from its real coefficient on the angular double cover. -/
def moebiusSectionOfAngularLift (f : ℝ → ℝ) (z : Circle) : moebiusCore.Fiber z :=
  let i := moebiusCore.indexAt z
  (moebiusCore.localTriv i).symm z (f (moebiusAngle i z))

theorem moebiusCoordinate_sectionOfAngularLift {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    moebiusCoordinate i (moebiusSectionOfAngularLift f) z = f (moebiusAngle i z) := by
  let j := moebiusCore.indexAt z
  have hj : z ∈ moebiusCore.baseSet j := moebiusCore.mem_baseSet_at z
  have hj' : z ∈ moebiusBaseSet j := (moebiusCore_baseSet j) ▸ hj
  have h : z ∈ (moebiusCore.localTriv j).baseSet := (moebiusCore.baseSet_at j) ▸ hj
  rw [moebiusCoordinate, VectorBundleCore.localTriv_apply]
  change moebiusCore.coordChange j i z ((moebiusCore.localTriv j).symm z (f (moebiusAngle j z))) =
    f (moebiusAngle i z)
  rw [moebiusCore.localTriv_symm_apply j h,
    moebiusCore.coordChange_self j z hj, moebiusCoordChange_eq_liftSign hj' hz]
  exact (apply_eq_moebiusLiftSign_mul hf (by simp)).symm

theorem contMDiff_moebiusSectionOfAngularLift {n : ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hanti : Antiperiodic f (2 * π)) :
    ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) n
      (fun z ↦ TotalSpace.mk' ℝ z (moebiusSectionOfAngularLift f z)) := by
  intro z
  let i := moebiusCore.indexAt z
  have hi : z ∈ moebiusCore.baseSet i := moebiusCore.mem_baseSet_at z
  have hz : z ∈ moebiusBaseSet i := (moebiusCore_baseSet i) ▸ hi
  apply (contMDiffAt_moebiusCoordinate_iff i hz _).2
  refine (hf.contMDiff.contMDiffAt.comp z
    (contMDiffAt_moebiusAngle i hz n)).congr_of_eventuallyEq ?_
  filter_upwards [(moebiusCore.isOpen_baseSet i).mem_nhds hi] with y hy
  exact moebiusCoordinate_sectionOfAngularLift hanti i ((moebiusCore_baseSet i) ▸ hy)

@[simp]
theorem moebiusSectionOfAngularLift_moebiusAngularLift (s : ∀ z, moebiusCore.Fiber z) :
    moebiusSectionOfAngularLift (moebiusAngularLift s) = s := by
  funext z
  let i := moebiusCore.indexAt z
  let θ := moebiusAngle i z
  change (moebiusCore.localTriv i).symm z
    (moebiusLiftSign θ (moebiusAngle (moebiusCore.indexAt (Circle.exp θ)) (Circle.exp θ)) *
      moebiusCoordinate (moebiusCore.indexAt (Circle.exp θ)) s (Circle.exp θ)) = s z
  rw [show Circle.exp θ = z from circleExp_moebiusAngle i z, moebiusLiftSign_self, one_mul]
  exact (moebiusCore.localTriv i).symm_apply_apply_mk (moebiusCore.mem_baseSet_at z) (s z)

theorem moebiusAngularLift_moebiusSectionOfAngularLift {f : ℝ → ℝ}
    (hf : Antiperiodic f (2 * π)) :
    moebiusAngularLift (moebiusSectionOfAngularLift f) = f := by
  funext t
  let z := Circle.exp t
  let i := moebiusCore.indexAt z
  have hi : z ∈ moebiusBaseSet i := (moebiusCore_baseSet i) ▸ moebiusCore.mem_baseSet_at z
  change moebiusLiftSign t (moebiusAngle i z) * moebiusCoordinate i
    (moebiusSectionOfAngularLift f) z = f t
  rw [moebiusCoordinate_sectionOfAngularLift hf i hi]
  exact (apply_eq_moebiusLiftSign_mul hf (by simp [z])).symm

/-- Smooth real functions with antiperiod `2π` in the base-angle coordinate. -/
def smoothAntiperiodicFunctions : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Antiperiodic f (2 * π)}
  add_mem' := fun {f g} hf hg ↦ ⟨hf.1.add hg.1, fun t ↦ by
    simp only [Pi.add_apply, hf.2 t, hg.2 t, neg_add]⟩
  zero_mem' := ⟨contDiff_const, fun _ ↦ by simp⟩
  smul_mem' := fun r _ hf ↦ ⟨hf.1.const_smul r, hf.2.smul r⟩

theorem mem_smoothAntiperiodicFunctions_iff {f : ℝ → ℝ} :
    f ∈ smoothAntiperiodicFunctions ↔ ContDiff ℝ ∞ f ∧ Antiperiodic f (2 * π) := (Iff.rfl)

private theorem moebiusCoordinate_add (i : Bool) (s t : ∀ z, moebiusCore.Fiber z) (z : Circle) :
    moebiusCoordinate i (s + t) z = moebiusCoordinate i s z + moebiusCoordinate i t z :=
  map_add (moebiusCore.coordChange (moebiusCore.indexAt z) i z) (s z) (t z)

private theorem moebiusCoordinate_smul (i : Bool) (r : ℝ) (s : ∀ z, moebiusCore.Fiber z)
    (z : Circle) : moebiusCoordinate i (r • s) z = r * moebiusCoordinate i s z :=
  map_smul (moebiusCore.coordChange (moebiusCore.indexAt z) i z) r (s z)

/-- Smooth sections of the native Möbius line are smoothly antiperiodic angular coefficients. -/
def moebiusSmoothSectionEquiv :
    Cₛ^∞⟮𝓡 1; ℝ, moebiusCore.Fiber⟯ ≃ₗ[ℝ] smoothAntiperiodicFunctions where
  toFun s := ⟨moebiusAngularLift s, contDiff_moebiusAngularLift s.contMDiff,
    antiperiodic_moebiusAngularLift s⟩
  invFun f := ⟨moebiusSectionOfAngularLift f,
    contMDiff_moebiusSectionOfAngularLift f.property.1 f.property.2⟩
  left_inv s := ContMDiffSection.coe_inj (moebiusSectionOfAngularLift_moebiusAngularLift s)
  right_inv f := Subtype.ext (moebiusAngularLift_moebiusSectionOfAngularLift f.property.2)
  map_add' s t := by
    apply Subtype.ext
    funext u
    simp [moebiusAngularLift, moebiusCoordinate_add, mul_add]
  map_smul' r s := by
    apply Subtype.ext
    funext t
    simp [moebiusAngularLift, moebiusCoordinate_smul, smul_eq_mul, mul_left_comm]

@[simp]
theorem moebiusSmoothSectionEquiv_apply
    (s : Cₛ^∞⟮𝓡 1; ℝ, moebiusCore.Fiber⟯) (t : ℝ) :
    (moebiusSmoothSectionEquiv s : ℝ → ℝ) t = moebiusAngularLift s t := (rfl)

end TauCeti
