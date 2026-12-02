/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.LinearAlgebra.Projectivization.AffineChart
import TauCeti.Topology.Algebra.Projectivization

/-!
# The blown-up plane in `ℂP² × ℂP¹` and the fixed points of its circle action

The plane blown up at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`), the image in `ℂP² × ℂP¹` of the homogeneous coordinates
`TauCeti.blownUpPlane`. It is compact (`TauCeti.isCompact_projectiveBlownUpPlane`): every point has
homogeneous coordinates of norm one, which form a compact set. The circle acts on it by

`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`

(`TauCeti.projectiveBlownUpPlaneCircleAction`), the action induced by
`TauCeti.blownUpPlaneCircleAction` on homogeneous coordinates; it is an action of the additive group
`ℝ` by homeomorphisms preserving `B`.

**The fixed points.** The circle action has exactly four fixed points on `B`
(`TauCeti.setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self`): the two poles
`([0 : 1 : 0], [1 : 0])` and `([0 : 1 : 0], [0 : 1])` of the exceptional sphere and the points
`([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. These are the four points around which
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Basic` reads the invariant height in affine
charts, where it has Morse indices `2`, `2`, `0` and `4`. A single rotation by a quarter turn
already has only these fixed points
(`TauCeti.projectiveBlownUpPlaneCircleAction_pi_div_two_eq_self_iff`): the weights `1, 0, -1` of
`ℂP²` and `1, -1` of `ℂP¹` become the distinct eigenvalues `i, 1, -i` and `i, -i`, so a fixed point
has a single nonzero homogeneous coordinate in each factor, and the incidence relation selects four
of the six coordinate pairs.

**The fixed set of the subgroup of order two.** The half turn `t = π` acts by
`([z₀ : z₁ : z₂], [w₀ : w₁]) ↦ ([-z₀ : z₁ : -z₂], [w₀ : w₁])`. Its fixed points on `B` are the
points with `z₁ = 0` or `z₀ = z₂ = 0` (`TauCeti.projectiveBlownUpPlaneCircleAction_pi_eq_self_iff`),
that is, the union of two disjoint spheres:

* the exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹` (`TauCeti.blownUpPlaneExceptionalSphere`), the
  fibre of `B → ℂP²` over the centre of the blow-up;
* the proper transform `{([w₀ : 0 : w₁], [w₀ : w₁])}` of the line `z₁ = 0`
  (`TauCeti.blownUpPlaneProperTransform`).

Both are images of `ℂP¹`, hence compact and connected, so `E` is a connected component of the fixed
set of the half turn (`TauCeti.connectedComponentIn_blownUpPlaneExceptionalSphere`). This is the
input to the classical observation that the invariant height admits no invariant Morse–Smale
metric: an invariant metric makes the gradient of an invariant function tangent to the components
of the fixed set of an isometry, so its gradient lines inside `E` join the two poles, critical
points of the same Morse index. That argument needs the manifold structure of `B` and is not made
here.

## Main declarations

* `TauCeti.projectiveBlownUpPlane`, `TauCeti.mk_mem_projectiveBlownUpPlane_iff`,
  `TauCeti.isCompact_projectiveBlownUpPlane`: the incidence surface and its compactness.
* `TauCeti.projectiveBlownUpPlaneCircleAction`: the circle action, with
  `TauCeti.projectiveBlownUpPlaneCircleAction_add`,
  `TauCeti.continuous_projectiveBlownUpPlaneCircleAction` and
  `TauCeti.mapsTo_projectiveBlownUpPlaneCircleAction`.
* `TauCeti.setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self`: the four fixed points.
* `TauCeti.projectiveBlownUpPlaneCircleAction_pi_eq_self_iff` and
  `TauCeti.connectedComponentIn_blownUpPlaneExceptionalSphere`: the fixed set of the half turn and
  its component `E`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 7 (blowing up and down) and Chapter 5 (circle actions and their
  fixed points).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1 (the
  blow-up of a point of a surface).
-/

public section

open Complex Function Projectivization Set

open scoped LinearAlgebra.Projectivization Real

namespace TauCeti

/-! ### The incidence surface in `ℂP² × ℂP¹` -/

/-- The plane blown up at `[0 : 1 : 0]` as a subset of `ℂP² × ℂP¹`: the pairs of points whose
homogeneous coordinates satisfy the incidence relation `z₀ w₁ = z₂ w₀` of `TauCeti.blownUpPlane`.
Membership does not depend on the homogeneous coordinates
(`TauCeti.mk_mem_projectiveBlownUpPlane_iff`). -/
def projectiveBlownUpPlane : Set (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  {x | (x.1.rep, x.2.rep) ∈ blownUpPlane}

theorem mem_projectiveBlownUpPlane_iff {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} :
    x ∈ projectiveBlownUpPlane ↔ (x.1.rep, x.2.rep) ∈ blownUpPlane :=
  Iff.rfl

/-- A pair of points of `ℂP² × ℂP¹` lies on the blown-up plane exactly when any of its homogeneous
coordinates satisfy the incidence relation. -/
@[simp]
theorem mk_mem_projectiveBlownUpPlane_iff {z : Fin 3 → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0)
    (hw : w ≠ 0) : (mk ℂ z hz, mk ℂ w hw) ∈ projectiveBlownUpPlane ↔ (z, w) ∈ blownUpPlane := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ z hz
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep ℂ w hw
  rw [mem_projectiveBlownUpPlane_iff, ← ha, ← hb, Units.smul_def, Units.smul_def,
    smul_mem_blownUpPlane_iff a.ne_zero b.ne_zero]

/-- **The blown-up plane is compact**: it is the image of its homogeneous coordinates of norm one,
a closed and bounded subset of `ℂ³ × ℂ²`. -/
theorem isCompact_projectiveBlownUpPlane : IsCompact projectiveBlownUpPlane := by
  let K : Set ((Fin 3 → ℂ) × (Fin 2 → ℂ)) :=
    {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.1 0 * p.2 1 = p.1 2 * p.2 0}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) (by fun_prop)))
    · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp ↦ ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨hp.1.le, hp.2.1.le⟩
  have hK₁ (p : K) : p.val.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [p.prop.1]; exact one_ne_zero)
  have hK₂ (p : K) : p.val.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [p.prop.2.1]; exact one_ne_zero)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hrange : projectiveBlownUpPlane =
      range fun p : K ↦ (mk ℂ p.val.1 (hK₁ p), mk ℂ p.val.2 (hK₂ p)) := by
    ext ⟨x₁, x₂⟩
    constructor
    · intro hx
      obtain ⟨z, hz, hz₁, rfl⟩ := exists_norm_eq_one_mk_eq x₁
      obtain ⟨w, hw, hw₁, rfl⟩ := exists_norm_eq_one_mk_eq x₂
      exact ⟨⟨(z, w), hz₁, hw₁,
        (mem_blownUpPlane_iff.1 ((mk_mem_projectiveBlownUpPlane_iff hz hw).1 hx)).2.2⟩, rfl⟩
    · rintro ⟨p, hp⟩
      rw [← hp, mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
      exact ⟨hK₁ p, hK₂ p, p.prop.2.2⟩
  rw [hrange]
  exact isCompact_range ((continuous_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk
    (continuous_mk (continuous_snd.comp continuous_subtypeVal) _))

theorem isClosed_projectiveBlownUpPlane : IsClosed projectiveBlownUpPlane :=
  isCompact_projectiveBlownUpPlane.isClosed

/-! ### The circle action -/

/-- The circle action
`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])` on
`ℂP² × ℂP¹`, induced by `TauCeti.blownUpPlaneCircleAction` on homogeneous coordinates
(`TauCeti.projectiveBlownUpPlaneCircleAction_mk`). It preserves the blown-up plane
(`TauCeti.mapsTo_projectiveBlownUpPlaneCircleAction`). -/
noncomputable def projectiveBlownUpPlaneCircleAction (t : ℝ)
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
        (![exp (t * I), 1, exp (-(t * I))] i) (by fin_cases i <;> simp [exp_ne_zero])).toLinearMap
      (LinearEquiv.injective _) x.1,
    map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
        (![exp (t * I), exp (-(t * I))] i) (by fin_cases i <;> simp [exp_ne_zero])).toLinearMap
      (LinearEquiv.injective _) x.2)

/-- The circle action on `ℂP² × ℂP¹` in homogeneous coordinates. -/
theorem projectiveBlownUpPlaneCircleAction_mk (t : ℝ) {z : Fin 3 → ℂ} {w : Fin 2 → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    projectiveBlownUpPlaneCircleAction t (mk ℂ z hz, mk ℂ w hw) =
      (mk ℂ (blownUpPlaneCircleAction t (z, w)).1 (blownUpPlaneCircleAction_fst_ne_zero t hz),
        mk ℂ (blownUpPlaneCircleAction t (z, w)).2
          (blownUpPlaneCircleAction_snd_ne_zero t hw)) := by
  simp only [projectiveBlownUpPlaneCircleAction, map_mk, LinearEquiv.coe_coe]
  congr 2 <;> funext i <;> fin_cases i <;> simp

@[simp]
theorem projectiveBlownUpPlaneCircleAction_zero (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    projectiveBlownUpPlaneCircleAction 0 x = x := by
  obtain ⟨x₁, x₂⟩ := x
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [projectiveBlownUpPlaneCircleAction_mk]
  simp

/-- The circle action on `ℂP² × ℂP¹` is an action of the additive group `ℝ`. -/
theorem projectiveBlownUpPlaneCircleAction_add (s t : ℝ)
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    projectiveBlownUpPlaneCircleAction (s + t) x =
      projectiveBlownUpPlaneCircleAction s (projectiveBlownUpPlaneCircleAction t x) := by
  obtain ⟨x₁, x₂⟩ := x
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  simp only [projectiveBlownUpPlaneCircleAction_mk, blownUpPlaneCircleAction_add]

theorem continuous_projectiveBlownUpPlaneCircleAction (t : ℝ) :
    Continuous (projectiveBlownUpPlaneCircleAction t) :=
  ((continuous_map _ (LinearMap.continuous_of_finiteDimensional _)).comp continuous_fst).prodMk
    ((continuous_map _ (LinearMap.continuous_of_finiteDimensional _)).comp continuous_snd)

/-- The circle action preserves the blown-up plane. -/
theorem mapsTo_projectiveBlownUpPlaneCircleAction (t : ℝ) :
    MapsTo (projectiveBlownUpPlaneCircleAction t) projectiveBlownUpPlane
      projectiveBlownUpPlane := by
  rintro ⟨x₁, x₂⟩ hx
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [mk_mem_projectiveBlownUpPlane_iff] at hx
  rw [projectiveBlownUpPlaneCircleAction_mk, mk_mem_projectiveBlownUpPlane_iff]
  exact blownUpPlaneCircleAction_mem_blownUpPlane hx t

/-! ### The four fixed points -/

/-- The lower pole `([0 : 1 : 0], [1 : 0])` of the exceptional sphere, the point `u = v = 0` of
`TauCeti.blownUpPlaneLowerPoleChart`. -/
noncomputable def blownUpPlaneLowerPole : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (mk ℂ (Pi.single 1 1) (by simp), mk ℂ (Pi.single 0 1) (by simp))

/-- The upper pole `([0 : 1 : 0], [0 : 1])` of the exceptional sphere, the point `s = w = 0` of
`TauCeti.blownUpPlaneUpperPoleChart`. -/
noncomputable def blownUpPlaneUpperPole : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (mk ℂ (Pi.single 1 1) (by simp), mk ℂ (Pi.single 1 1) (by simp))

/-- The fixed point `([1 : 0 : 0], [1 : 0])`, the centre of `TauCeti.blownUpPlaneMinChart`. -/
noncomputable def blownUpPlaneMinPoint : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (mk ℂ (Pi.single 0 1) (by simp), mk ℂ (Pi.single 0 1) (by simp))

/-- The fixed point `([0 : 0 : 1], [0 : 1])`, the centre of `TauCeti.blownUpPlaneMaxChart`. -/
noncomputable def blownUpPlaneMaxPoint : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (mk ℂ (Pi.single 2 1) (by simp), mk ℂ (Pi.single 1 1) (by simp))

/-- The rotation by a quarter turn in homogeneous coordinates: the weights `1, 0, -1` and `1, -1`
become the eigenvalues `i, 1, -i` and `i, -i`. -/
private theorem blownUpPlaneCircleAction_pi_div_two (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneCircleAction (π / 2) p =
      (![I * p.1 0, p.1 1, -I * p.1 2], ![I * p.2 0, -I * p.2 1]) := by
  ext i <;> fin_cases i <;> simp [exp_neg]

/-- A vector of `ℂ³` spanning a line fixed by the quarter turn `diag(i, 1, -i)` has a single nonzero
coordinate. -/
private theorem eq_zero_of_smul_eq_quarterTurn {z : Fin 3 → ℂ} {a : ℂ}
    (h : a • z = ![I * z 0, z 1, -I * z 2]) :
    (z 1 = 0 ∧ z 2 = 0) ∨ (z 0 = 0 ∧ z 2 = 0) ∨ (z 0 = 0 ∧ z 1 = 0) := by
  have e₀ : a * z 0 = I * z 0 := by simpa using congrFun h 0
  have e₁ : a * z 1 = z 1 := by simpa using congrFun h 1
  have e₂ : a * z 2 = -I * z 2 := by simpa using congrFun h 2
  have h₀ : (a - I) * z 0 = 0 := by linear_combination e₀
  have h₁ : (a - 1) * z 1 = 0 := by linear_combination e₁
  have h₂ : (a + I) * z 2 = 0 := by linear_combination e₂
  rcases mul_eq_zero.1 h₀ with ha | h₀
  · rw [sub_eq_zero.1 ha] at h₁ h₂
    have : I - 1 ≠ 0 := fun h ↦ by simpa using congrArg re h
    have : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
    exact Or.inl ⟨(mul_eq_zero.1 h₁).resolve_left ‹I - 1 ≠ 0›,
      (mul_eq_zero.1 h₂).resolve_left ‹I + I ≠ 0›⟩
  rcases mul_eq_zero.1 h₁ with ha | h₁
  · rw [sub_eq_zero.1 ha] at h₂
    have : (1 : ℂ) + I ≠ 0 := by
      intro h
      have := congrArg re h
      simp at this
    exact Or.inr (Or.inl ⟨h₀, (mul_eq_zero.1 h₂).resolve_left this⟩)
  · exact Or.inr (Or.inr ⟨h₀, h₁⟩)

/-- A vector of `ℂ²` spanning a line fixed by the quarter turn `diag(i, -i)` has a single nonzero
coordinate. -/
private theorem eq_zero_of_smul_eq_quarterTurn' {w : Fin 2 → ℂ} {b : ℂ}
    (h : b • w = ![I * w 0, -I * w 1]) : w 0 = 0 ∨ w 1 = 0 := by
  have e₀ : b * w 0 = I * w 0 := by simpa using congrFun h 0
  have e₁ : b * w 1 = -I * w 1 := by simpa using congrFun h 1
  have h₀ : (b - I) * w 0 = 0 := by linear_combination e₀
  have h₁ : (b + I) * w 1 = 0 := by linear_combination e₁
  rcases mul_eq_zero.1 h₀ with hb | h₀
  · rw [sub_eq_zero.1 hb] at h₁
    have : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
    exact Or.inr ((mul_eq_zero.1 h₁).resolve_left this)
  · exact Or.inl h₀

/-- Each coordinate pair of `ℂP² × ℂP¹` is fixed by the whole circle action. -/
private theorem projectiveBlownUpPlaneCircleAction_mk_single (t : ℝ) (k : Fin 3) (l : Fin 2) :
    projectiveBlownUpPlaneCircleAction t (mk ℂ (Pi.single k 1) (by simp),
      mk ℂ (Pi.single l 1) (by simp)) =
      (mk ℂ (Pi.single k 1) (by simp), mk ℂ (Pi.single l 1) (by simp)) := by
  rw [projectiveBlownUpPlaneCircleAction_mk, Prod.mk.injEq, mk_eq_mk_single_iff,
    mk_eq_mk_single_iff]
  constructor
  · intro i hi
    fin_cases i <;> fin_cases k <;> simp_all
  · intro i hi
    fin_cases i <;> fin_cases l <;> simp_all

/-- **The quarter turn already has only the four fixed points.** A point of the blown-up plane is
fixed by the rotation `t = π / 2` exactly when it is one of the two poles of the exceptional sphere
or one of the points `([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. -/
theorem projectiveBlownUpPlaneCircleAction_pi_div_two_eq_self_iff
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleAction (π / 2) x = x ↔
      x = blownUpPlaneLowerPole ∨ x = blownUpPlaneUpperPole ∨ x = blownUpPlaneMinPoint ∨
        x = blownUpPlaneMaxPoint := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · obtain ⟨x₁, x₂⟩ := x
    induction x₁ using Projectivization.ind with | h z hz =>
    induction x₂ using Projectivization.ind with | h w hw =>
    obtain ⟨-, -, hzw⟩ := mem_blownUpPlane_iff.1 ((mk_mem_projectiveBlownUpPlane_iff hz hw).1 hx)
    rw [projectiveBlownUpPlaneCircleAction_mk, Prod.mk.injEq, mk_eq_mk_iff', mk_eq_mk_iff',
      blownUpPlaneCircleAction_pi_div_two] at hfix
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hfix
    -- Both homogeneous coordinate vectors have a single nonzero entry, and the incidence relation
    -- `z₀ w₁ = z₂ w₀` leaves four of the six coordinate pairs.
    have hz' : ¬ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) := fun h ↦
      hz (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    have hw' : ¬ (w 0 = 0 ∧ w 1 = 0) := fun h ↦
      hw (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    simp only [blownUpPlaneLowerPole, blownUpPlaneUpperPole, blownUpPlaneMinPoint,
      blownUpPlaneMaxPoint, Prod.mk.injEq, mk_eq_mk_single_iff, Fin.forall_fin_succ]
    rcases eq_zero_of_smul_eq_quarterTurn ha with ⟨h₁, h₂⟩ | ⟨h₀, h₂⟩ | ⟨h₀, h₁⟩ <;>
      rcases eq_zero_of_smul_eq_quarterTurn' hb with k₀ | k₁ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> exact projectiveBlownUpPlaneCircleAction_mk_single _ _ _

/-- **The fixed points of the circle action.** A point of the blown-up plane is fixed by the whole
circle exactly when it is one of the two poles of the exceptional sphere or one of the points
`([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. -/
theorem forall_projectiveBlownUpPlaneCircleAction_eq_self_iff
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ projectiveBlownUpPlane) :
    (∀ t, projectiveBlownUpPlaneCircleAction t x = x) ↔
      x = blownUpPlaneLowerPole ∨ x = blownUpPlaneUpperPole ∨ x = blownUpPlaneMinPoint ∨
        x = blownUpPlaneMaxPoint := by
  refine ⟨fun h ↦ (projectiveBlownUpPlaneCircleAction_pi_div_two_eq_self_iff hx).1 (h _), ?_⟩
  rintro (rfl | rfl | rfl | rfl) t <;> exact projectiveBlownUpPlaneCircleAction_mk_single _ _ _

/-- **The circle action on the blown-up plane has exactly four fixed points**: the two poles of the
exceptional sphere and the points `([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. -/
theorem setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self :
    {x ∈ projectiveBlownUpPlane | ∀ t, projectiveBlownUpPlaneCircleAction t x = x} =
      {blownUpPlaneLowerPole, blownUpPlaneUpperPole, blownUpPlaneMinPoint,
        blownUpPlaneMaxPoint} := by
  ext x
  simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ (forall_projectiveBlownUpPlaneCircleAction_eq_self_iff h.1).1 h.2, fun h ↦
    ⟨?_, (forall_projectiveBlownUpPlaneCircleAction_eq_self_iff ?_).2 h⟩⟩ <;>
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [blownUpPlaneLowerPole, blownUpPlaneUpperPole, blownUpPlaneMinPoint, blownUpPlaneMaxPoint,
      mem_blownUpPlane_iff]

/-! ### The fixed set of the half turn -/

/-- The exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹` of the blown-up plane, the fibre over the
centre `[0 : 1 : 0]` of the blow-up, parametrized by `ℂP¹`. -/
noncomputable def blownUpPlaneExceptionalSphere (y : ℙ ℂ (Fin 2 → ℂ)) :
    ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (mk ℂ (Pi.single 1 1) (by simp), y)

/-- The linear embedding `(w₀, w₁) ↦ (w₀, 0, w₁)` of `ℂ²` onto the plane `z₁ = 0` of `ℂ³`. -/
private noncomputable def lineEmbedding : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.pi ![LinearMap.proj 0, 0, LinearMap.proj 1]

private theorem lineEmbedding_apply (w : Fin 2 → ℂ) : lineEmbedding w = ![w 0, 0, w 1] := by
  funext i
  fin_cases i <;> rfl

private theorem injective_lineEmbedding : Injective lineEmbedding := fun u v h ↦ by
  rw [lineEmbedding_apply, lineEmbedding_apply] at h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2

/-- The proper transform `{([w₀ : 0 : w₁], [w₀ : w₁])}` in the blown-up plane of the line `z₁ = 0`
of `ℂP²`, parametrized by `ℂP¹`. -/
noncomputable def blownUpPlaneProperTransform (y : ℙ ℂ (Fin 2 → ℂ)) :
    ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) :=
  (map lineEmbedding injective_lineEmbedding y, y)

theorem continuous_blownUpPlaneExceptionalSphere : Continuous blownUpPlaneExceptionalSphere :=
  continuous_const.prodMk continuous_id

theorem continuous_blownUpPlaneProperTransform : Continuous blownUpPlaneProperTransform :=
  (continuous_map _ (LinearMap.continuous_of_finiteDimensional _)).prodMk continuous_id

theorem range_blownUpPlaneExceptionalSphere_subset :
    range blownUpPlaneExceptionalSphere ⊆ projectiveBlownUpPlane := by
  rintro _ ⟨y, rfl⟩
  induction y using Projectivization.ind with | h w hw =>
  rw [blownUpPlaneExceptionalSphere, mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
  exact ⟨by simp, hw, by simp⟩

theorem range_blownUpPlaneProperTransform_subset :
    range blownUpPlaneProperTransform ⊆ projectiveBlownUpPlane := by
  rintro _ ⟨y, rfl⟩
  induction y using Projectivization.ind with | h w hw =>
  rw [blownUpPlaneProperTransform, map_mk, mk_mem_projectiveBlownUpPlane_iff,
    mem_blownUpPlane_iff, lineEmbedding_apply]
  refine ⟨fun h ↦ hw (funext fun i ↦ ?_), hw, by simp [mul_comm]⟩
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 2

/-- The exceptional sphere and the proper transform of the line `z₁ = 0` are disjoint. -/
theorem disjoint_range_blownUpPlaneExceptionalSphere_range_blownUpPlaneProperTransform :
    Disjoint (range blownUpPlaneExceptionalSphere) (range blownUpPlaneProperTransform) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨y, rfl⟩, ⟨y', hy'⟩⟩
  induction y' using Projectivization.ind with | h w hw =>
  have h := congrArg Prod.fst hy'
  rw [blownUpPlaneExceptionalSphere, blownUpPlaneProperTransform, map_mk,
    mk_eq_mk_single_iff] at h
  refine hw (funext fun i ↦ ?_)
  fin_cases i
  · simpa [lineEmbedding_apply] using h 0 (by decide)
  · simpa [lineEmbedding_apply] using h 2 (by decide)

/-- The half turn in homogeneous coordinates: `diag(-1, 1, -1)` and `-1`. -/
private theorem blownUpPlaneCircleAction_pi (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneCircleAction π p = (![-p.1 0, p.1 1, -p.1 2], ![-p.2 0, -p.2 1]) := by
  ext i <;> fin_cases i <;> simp [exp_neg, exp_pi_mul_I]

/-- A vector of `ℂ³` spanning a line fixed by the half turn `diag(-1, 1, -1)` lies in the plane
`z₁ = 0` or on the line `z₀ = z₂ = 0`. -/
private theorem eq_zero_of_smul_eq_halfTurn {z : Fin 3 → ℂ} {a : ℂ}
    (h : a • z = ![-z 0, z 1, -z 2]) : z 1 = 0 ∨ (z 0 = 0 ∧ z 2 = 0) := by
  have e₀ : a * z 0 = -z 0 := by simpa using congrFun h 0
  have e₁ : a * z 1 = z 1 := by simpa using congrFun h 1
  have e₂ : a * z 2 = -z 2 := by simpa using congrFun h 2
  rcases mul_eq_zero.1 (show (a - 1) * z 1 = 0 by linear_combination e₁) with ha | h₁
  · rw [sub_eq_zero.1 ha] at e₀ e₂
    exact Or.inr ⟨by linear_combination e₀ / 2, by linear_combination e₂ / 2⟩
  · exact Or.inl h₁

/-- A point `[z₀ : 0 : z₂]` of the line `z₁ = 0` incident to `[w₀ : w₁]` is the point
`[w₀ : 0 : w₁]` of the proper transform. -/
private theorem mk_eq_mk_lineEmbedding {z : Fin 3 → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : z 0 * w 1 = z 2 * w 0) (h₁ : z 1 = 0) :
    mk ℂ z hz =
      mk ℂ (lineEmbedding w) (map_zero lineEmbedding ▸ injective_lineEmbedding.ne hw) := by
  rw [mk_eq_mk_iff', lineEmbedding_apply]
  by_cases h₀ : w 0 = 0
  · have hw₁ : w 1 ≠ 0 := fun h ↦ hw (funext fun i ↦ by fin_cases i <;> simp [h₀, h])
    have hz₀ : z 0 = 0 := by simpa [h₀, hw₁] using hzw
    refine ⟨z 2 / w 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [h₀, hz₀]
    · simp [h₁]
    · simp [hw₁]
  · refine ⟨z 0 / w 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [h₀]
    · simp [h₁]
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, Matrix.cons_val, smul_eq_mul]
      field_simp
      linear_combination hzw

/-- **The fixed set of the half turn.** A point of the blown-up plane is fixed by the rotation
`t = π`, which generates the subgroup of order two of the circle, exactly when it lies on the
exceptional sphere or on the proper transform of the line `z₁ = 0`. -/
theorem projectiveBlownUpPlaneCircleAction_pi_eq_self_iff
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleAction π x = x ↔
      x ∈ range blownUpPlaneExceptionalSphere ∨ x ∈ range blownUpPlaneProperTransform := by
  obtain ⟨x₁, x₂⟩ := x
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  obtain ⟨-, -, hzw⟩ := mem_blownUpPlane_iff.1 ((mk_mem_projectiveBlownUpPlane_iff hz hw).1 hx)
  rw [projectiveBlownUpPlaneCircleAction_mk, Prod.mk.injEq, mk_eq_mk_iff', mk_eq_mk_iff',
    blownUpPlaneCircleAction_pi]
  constructor
  · rintro ⟨⟨a, ha⟩, -⟩
    rcases eq_zero_of_smul_eq_halfTurn ha with hz₁ | ⟨hz₀, hz₂⟩
    · exact Or.inr ⟨mk ℂ w hw, by
        rw [blownUpPlaneProperTransform, map_mk, ← mk_eq_mk_lineEmbedding hz hw hzw hz₁]⟩
    · refine Or.inl ⟨mk ℂ w hw, ?_⟩
      rw [blownUpPlaneExceptionalSphere, Prod.mk.injEq, eq_comm, mk_eq_mk_single_iff]
      refine ⟨fun i hi ↦ ?_, rfl⟩
      fin_cases i
      · exact hz₀
      · exact absurd rfl hi
      · exact hz₂
  · -- The second factor is always fixed, by `-1`; so is the first, by `1` on the exceptional
    -- sphere and by `-1` on the proper transform.
    rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;>
      refine ⟨?_, ⟨-1, funext fun i ↦ by fin_cases i <;> simp⟩⟩
    · rw [blownUpPlaneExceptionalSphere, Prod.mk.injEq, eq_comm, mk_eq_mk_single_iff] at hy
      refine ⟨1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [hy.1 0 (by decide)]
      · simp
      · simp [hy.1 2 (by decide)]
    · induction y using Projectivization.ind with | h u hu =>
      rw [blownUpPlaneProperTransform, Prod.mk.injEq, map_mk] at hy
      have hz₁ : z 1 = 0 := by
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 hy.1.symm
        rw [← ha, Pi.smul_apply, lineEmbedding_apply]
        simp
      refine ⟨-1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hz₁]

/-- The fixed set of the half turn on the blown-up plane is the union of the exceptional sphere and
the proper transform of the line `z₁ = 0`. -/
theorem setOf_projectiveBlownUpPlaneCircleAction_pi_eq_self :
    {x ∈ projectiveBlownUpPlane | projectiveBlownUpPlaneCircleAction π x = x} =
      range blownUpPlaneExceptionalSphere ∪ range blownUpPlaneProperTransform := by
  ext x
  refine ⟨fun h ↦ (projectiveBlownUpPlaneCircleAction_pi_eq_self_iff h.1).1 h.2, fun h ↦ ?_⟩
  have hx : x ∈ projectiveBlownUpPlane :=
    h.elim (fun h ↦ range_blownUpPlaneExceptionalSphere_subset h)
      fun h ↦ range_blownUpPlaneProperTransform_subset h
  exact ⟨hx, (projectiveBlownUpPlaneCircleAction_pi_eq_self_iff hx).2 h⟩

/-- **The exceptional sphere is a connected component of the fixed set of the half turn.** The
fixed set of the rotation `t = π` on the blown-up plane is the disjoint union of the exceptional
sphere and the proper transform of the line `z₁ = 0`, two compact connected sets, so the connected
component through any point of the exceptional sphere is the exceptional sphere. -/
theorem connectedComponentIn_blownUpPlaneExceptionalSphere (y : ℙ ℂ (Fin 2 → ℂ)) :
    connectedComponentIn
        {x ∈ projectiveBlownUpPlane | projectiveBlownUpPlaneCircleAction π x = x}
        (blownUpPlaneExceptionalSphere y) =
      range blownUpPlaneExceptionalSphere := by
  rw [setOf_projectiveBlownUpPlaneCircleAction_pi_eq_self]
  refine Subset.antisymm ?_ ((isPreconnected_range continuous_blownUpPlaneExceptionalSphere)
    |>.subset_connectedComponentIn (mem_range_self y) subset_union_left)
  have hE := (isCompact_range continuous_blownUpPlaneExceptionalSphere).isClosed
  have hL := (isCompact_range continuous_blownUpPlaneProperTransform).isClosed
  have hdisj := disjoint_range_blownUpPlaneExceptionalSphere_range_blownUpPlaneProperTransform
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _ hE
    hL (connectedComponentIn_subset _ _) (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (subset_union_left (mem_range_self y))))
      (hdisj.notMem_of_mem_left (mem_range_self y))

end TauCeti
