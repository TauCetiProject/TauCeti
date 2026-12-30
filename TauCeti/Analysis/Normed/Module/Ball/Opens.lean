/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Open domains defined by the norm

The open unit ball `Metric.ball 0 1` of a normed space `F`, bundled as an element of
`TopologicalSpace.Opens F` (`TauCeti.unitBallOpens`), so that it can serve as the domain of
function spaces indexed by open sets. For a real normed space it is convex, and its closure is the
closed unit ball. The exterior of a closed ball about the origin, the open shell between two
spheres about the origin and the punctured space are also bundled as open subsets.

## Main declarations

* `TauCeti.unitBallOpens`, `TauCeti.ballOpens`: the open unit ball and open balls of any radius.
* `TauCeti.normExterior`: the complement of a closed ball about the origin.
* `TauCeti.normShell`: the open shell `{a < ‖x‖ < b}`. It is monotone in the radii
  (`TauCeti.normShell_mono`), its closure lies in every open shell with strictly wider radii
  (`TauCeti.closure_normShell_subset_normShell`), and in a proper space this closure is compact
  (`TauCeti.isCompact_closure_normShell`).
* `TauCeti.puncturedSpace`: the complement of the origin.
* `TauCeti.sphereWithoutPoles`: the unit sphere with an antipodal pair removed.
* `TauCeti.isBounded_unitBallOpens`, `TauCeti.unitBallOpens_subset_closedBall`,
  `TauCeti.measure_unitBallOpens_ne_zero`: it is bounded, contained in the closed unit ball, and
  has positive measure for any measure positive on open sets.
* `TauCeti.convex_unitBallOpens`, `TauCeti.closure_unitBallOpens`,
  `TauCeti.frontier_unitBallOpens`: in a real normed space it is convex, with closure the closed
  unit ball (`TauCeti.mem_closure_unitBallOpens`) and frontier the unit sphere.
-/

public section

open Metric Set TopologicalSpace

namespace TauCeti

section Punctured

variable (F : Type*) [TopologicalSpace F] [T1Space F] [Zero F]

/-- The punctured space `F ∖ {0}`, as an open subset of `F`. -/
def puncturedSpace : Opens F :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The underlying set of the punctured space is the complement of the origin. -/
@[simp]
theorem coe_puncturedSpace : (puncturedSpace F : Set F) = {0}ᶜ := by
  rw [puncturedSpace, Opens.coe_mk]

variable {F} in
/-- Points in the punctured space are precisely the nonzero points. -/
@[simp]
theorem mem_puncturedSpace {v : F} : v ∈ puncturedSpace F ↔ v ≠ 0 := by
  rw [← SetLike.mem_coe, coe_puncturedSpace, mem_compl_iff, mem_singleton_iff]

end Punctured

section SphereWithoutPoles

variable {F : Type*} [NormedAddCommGroup F]

/-- The open complement of a point and its antipode in the unit sphere. -/
def sphereWithoutPoles (v : sphere (0 : F) 1) : Opens (sphere (0 : F) 1) :=
  ⟨{v}ᶜ ∩ {-v}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton⟩

/-- The underlying set of the unit sphere with both poles removed. -/
@[simp]
theorem coe_sphereWithoutPoles (v : sphere (0 : F) 1) :
    (sphereWithoutPoles v : Set (sphere (0 : F) 1)) = {v}ᶜ ∩ {-v}ᶜ :=
  (rfl)

/-- A point of the unit sphere belongs to the complement of the poles precisely when it is
different from the pole and its antipode. -/
@[simp]
theorem mem_sphereWithoutPoles {v x : sphere (0 : F) 1} :
    x ∈ sphereWithoutPoles v ↔ x ≠ v ∧ x ≠ -v :=
  Iff.rfl

/-- The meet of the open complements of two antipodal points is the sphere without its poles. -/
theorem compl_singleton_inf_compl_singleton_neg_eq_sphereWithoutPoles (v : sphere (0 : F) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens (sphere (0 : F) 1)) ⊓
      ⟨{-v}ᶜ, isOpen_compl_singleton⟩ = sphereWithoutPoles v := by
  apply Opens.ext
  simp only [Opens.coe_inf, Opens.coe_mk, coe_sphereWithoutPoles]

end SphereWithoutPoles

variable (F : Type*) [NormedAddCommGroup F]

/-- The exterior of the closed ball of radius `R` about the origin. -/
def normExterior (R : ℝ) : Opens F :=
  ⟨(closedBall (0 : F) R)ᶜ, isClosed_closedBall.isOpen_compl⟩

/-- The underlying set of the exterior is the complement of the closed ball. -/
@[simp]
theorem coe_normExterior (R : ℝ) :
    (normExterior F R : Set F) = (closedBall (0 : F) R)ᶜ := by
  rw [normExterior, Opens.coe_mk]

/-- Membership in the exterior is the strict lower bound on the norm. -/
@[simp]
theorem mem_normExterior {R : ℝ} (x : F) :
    x ∈ normExterior F R ↔ R < ‖x‖ := by
  rw [← SetLike.mem_coe, coe_normExterior, mem_compl_iff, mem_closedBall_zero_iff, not_le]

variable {F} in
/-- A point outside a closed ball of nonnegative radius has positive norm. -/
theorem norm_pos_of_mem_normExterior {R : ℝ} (hR : 0 ≤ R) {x : F}
    (hx : x ∈ normExterior F R) : 0 < ‖x‖ :=
  hR.trans_lt ((mem_normExterior F x).mp hx)

variable {F} in
/-- The exterior of a closed ball of nonnegative radius lies in the punctured space. -/
theorem normExterior_le_puncturedSpace {R : ℝ} (hR : 0 ≤ R) :
    normExterior F R ≤ puncturedSpace F :=
  fun _ hx ↦ mem_puncturedSpace.mpr (norm_pos_iff.mp (norm_pos_of_mem_normExterior hR hx))

/-- The open shell `{a < ‖x‖ < b}` about the origin. -/
def normShell (a b : ℝ) : Opens F :=
  ⟨(fun x : F ↦ ‖x‖) ⁻¹' Ioo a b, isOpen_preimage_norm_Ioo⟩

/-- The underlying set of the open shell is the preimage of `Ioo a b` under the norm. -/
@[simp]
theorem coe_normShell (a b : ℝ) :
    (normShell F a b : Set F) = (fun x : F ↦ ‖x‖) ⁻¹' Ioo a b := by
  rw [normShell, Opens.coe_mk]

variable {F} in
/-- A point lies in the open shell exactly when its norm lies strictly between the radii. -/
@[simp]
theorem mem_normShell {a b : ℝ} {x : F} : x ∈ normShell F a b ↔ a < ‖x‖ ∧ ‖x‖ < b := by
  rw [← SetLike.mem_coe, coe_normShell, mem_preimage, mem_Ioo]

variable {F} in
/-- Widening the radii enlarges the open shell. -/
theorem normShell_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    normShell F a b ≤ normShell F a' b' :=
  fun _ hx ↦ mem_normShell.2 ((mem_normShell.1 hx).imp ha.trans_lt fun h ↦ h.trans_le hb)

variable {F} in
/-- The closure of the open shell `{a < ‖x‖ < b}` lies in the closed shell `{a ≤ ‖x‖ ≤ b}`. -/
theorem closure_normShell_subset {a b : ℝ} :
    closure (normShell F a b : Set F) ⊆ (fun x : F ↦ ‖x‖) ⁻¹' Icc a b := by
  rw [coe_normShell]
  exact closure_preimage_norm_Ioo_subset

variable {F} in
/-- The closure of an open shell lies in every open shell with strictly wider radii. -/
theorem closure_normShell_subset_normShell {a b a' b' : ℝ} (ha : a' < a) (hb : b < b') :
    closure (normShell F a b : Set F) ⊆ normShell F a' b' := by
  rw [coe_normShell F a' b']
  exact closure_normShell_subset.trans (preimage_mono (Icc_subset_Ioo ha hb))

variable {F} in
/-- In a proper space an open shell has compact closure. -/
theorem isCompact_closure_normShell [ProperSpace F] {a b : ℝ} :
    IsCompact (closure (normShell F a b : Set F)) := by
  rw [coe_normShell]
  exact isCompact_closure_preimage_norm_Ioo

/-- The open unit ball of a normed space, as an open subset. -/
def unitBallOpens : Opens F :=
  ⟨ball 0 1, isOpen_ball⟩

/-- The open unit ball, as a set. -/
@[simp]
theorem coe_unitBallOpens : (unitBallOpens F : Set F) = ball 0 1 := by
  rw [unitBallOpens, Opens.coe_mk]

variable {F} in
/-- A point lies in the open unit ball exactly when its norm is less than `1`. -/
@[simp]
theorem mem_unitBallOpens {v : F} : v ∈ unitBallOpens F ↔ ‖v‖ < 1 := by
  rw [← SetLike.mem_coe, coe_unitBallOpens, mem_ball_zero_iff]

/-- The open ball of radius `r` about the origin. -/
def ballOpens (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Opens E :=
  ⟨ball 0 r, isOpen_ball⟩

/-- The underlying set of the open ball of radius `r`. -/
@[simp]
theorem coe_ballOpens (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    (ballOpens E r : Set E) = ball 0 r := (rfl)

/-- Membership in the open ball of radius `r`. -/
@[simp]
theorem mem_ballOpens {E : Type*} [NormedAddCommGroup E] {v : E} {r : ℝ} :
    v ∈ ballOpens E r ↔ ‖v‖ < r :=
  mem_ball_zero_iff

/-- The open ball of radius one is the open unit ball. -/
@[simp]
theorem ballOpens_one (E : Type*) [NormedAddCommGroup E] :
    ballOpens E 1 = unitBallOpens E := (rfl)

/-- Opening the ball about the origin is monotone in the radius. -/
theorem ballOpens_mono {E : Type*} [NormedAddCommGroup E] {r s : ℝ} (h : r ≤ s) :
    ballOpens E r ≤ ballOpens E s :=
  fun _ hx ↦ mem_ballOpens.2 ((mem_ballOpens.1 hx).trans_le h)

/-- The open unit ball is contained in every open ball of radius at least one about the origin. -/
theorem unitBallOpens_le_ballOpens {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 1 ≤ r) :
    unitBallOpens E ≤ ballOpens E r := by
  simpa only [ballOpens_one] using (ballOpens_mono (E := E) hr)

variable {F} in
/-- A point lies in the open unit ball, as an open subset, exactly when it lies in `ball 0 1`. -/
theorem mem_unitBallOpens_iff_mem_ball {v : F} : v ∈ unitBallOpens F ↔ v ∈ ball 0 1 := by
  rw [← SetLike.mem_coe, coe_unitBallOpens]

/-- The centre of the open unit ball. -/
theorem zero_mem_unitBallOpens : (0 : F) ∈ unitBallOpens F :=
  mem_unitBallOpens.2 (by simp)

/-- The open unit ball is bounded. -/
theorem isBounded_unitBallOpens : Bornology.IsBounded (unitBallOpens F : Set F) := by
  rw [coe_unitBallOpens]
  exact isBounded_ball

/-- The open unit ball lies in the closed unit ball. -/
theorem unitBallOpens_subset_closedBall : (unitBallOpens F : Set F) ⊆ closedBall 0 1 := by
  rw [coe_unitBallOpens]
  exact ball_subset_closedBall

/-- The open unit ball has positive measure for any measure positive on open sets. -/
theorem measure_unitBallOpens_ne_zero [MeasurableSpace F] (μ : MeasureTheory.Measure F)
    [μ.IsOpenPosMeasure] : μ (unitBallOpens F : Set F) ≠ 0 :=
  (unitBallOpens F).isOpen.measure_ne_zero μ ⟨0, zero_mem_unitBallOpens F⟩

variable [NormedSpace ℝ F]

/-- The open unit ball of a real normed space is convex. -/
theorem convex_unitBallOpens : Convex ℝ (unitBallOpens F : Set F) := by
  rw [coe_unitBallOpens]
  exact convex_ball 0 1

/-- The closure of the open unit ball of a real normed space is the closed unit ball. -/
theorem closure_unitBallOpens : closure (unitBallOpens F : Set F) = closedBall 0 1 := by
  rw [coe_unitBallOpens, closure_ball 0 one_ne_zero]

/-- The frontier of the open unit ball of a real normed space is the unit sphere. -/
theorem frontier_unitBallOpens : frontier (unitBallOpens F : Set F) = sphere 0 1 := by
  rw [coe_unitBallOpens, frontier_ball 0 one_ne_zero]

variable {F} in
/-- A point of a real normed space lies in the closure of the open unit ball exactly when its norm
is at most `1`. -/
theorem mem_closure_unitBallOpens {v : F} : v ∈ closure (unitBallOpens F : Set F) ↔ ‖v‖ ≤ 1 := by
  rw [closure_unitBallOpens, mem_closedBall_zero_iff]

end TauCeti
