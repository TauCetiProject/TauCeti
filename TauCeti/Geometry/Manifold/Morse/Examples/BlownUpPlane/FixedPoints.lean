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
`TauCeti.blownUpPlane`. It is closed (`TauCeti.isClosed_projectiveBlownUpPlane`), as its preimage
in the nonzero homogeneous coordinates is cut out by an equation, hence compact
(`TauCeti.isCompact_projectiveBlownUpPlane`). The circle acts on it by

`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`

(`TauCeti.projectiveBlownUpPlaneCircleAction`), the action induced by
`TauCeti.blownUpPlaneCircleAction` on homogeneous coordinates; it is an action of the additive group
`ℝ` by homeomorphisms preserving `B`.

**The fixed points.** The circle action has exactly four fixed points on `B`
(`TauCeti.setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self`): the two poles
`([0 : 1 : 0], [1 : 0])` and `([0 : 1 : 0], [0 : 1])` of the exceptional sphere and the points
`([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. These are the four points around which
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Basic` reads the invariant height in affine
charts, where, for `0 < ε`, it has nondegenerate critical points of Morse indices `2`, `2`, `0`
and `4`. A single rotation by a quarter turn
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
  (`TauCeti.blownUpPlaneProperTransform`), the points of `B` with `z₁ = 0`.

Both are closed, and `E` is connected, so `E` is a connected component of the fixed set of the half
turn (`TauCeti.connectedComponentIn_eq_blownUpPlaneExceptionalSphere`). This is the
input to the classical observation that the invariant height admits no invariant Morse–Smale
metric: the flow of a pseudo-gradient invariant under the half turn commutes with it, so it
preserves the fixed set, and its orbits through `E` stay in `E`
(`TauCeti.coe_flow_mem_blownUpPlaneExceptionalSphere`) and join the two poles, critical points of
the same Morse index (`TauCeti.not_isMorseSmale_projectiveBlownUpPlaneHeight`). That argument
needs the manifold structure of `B` and is made in
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.MorseSmale`.

## Main declarations

* `TauCeti.projectiveBlownUpPlane`, `TauCeti.mk_mem_projectiveBlownUpPlane_iff`,
  `TauCeti.isCompact_projectiveBlownUpPlane`: the incidence surface and its compactness.
* `TauCeti.projectiveBlownUpPlaneCircleAction`: the circle action, with
  `TauCeti.projectiveBlownUpPlaneCircleAction_add`,
  `TauCeti.continuous_projectiveBlownUpPlaneCircleAction` and
  `TauCeti.mapsTo_projectiveBlownUpPlaneCircleAction`.
* `TauCeti.setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self`: the four fixed points.
* `TauCeti.blownUpPlaneExceptionalSphere` and `TauCeti.blownUpPlaneProperTransform`, with the
  membership tests `TauCeti.mk_mem_blownUpPlaneExceptionalSphere_iff` and
  `TauCeti.mk_mem_blownUpPlaneProperTransform_iff`.
* `TauCeti.projectiveBlownUpPlaneCircleAction_pi_eq_self_iff` and
  `TauCeti.connectedComponentIn_eq_blownUpPlaneExceptionalSphere`: the fixed set of the half turn
  and its component `E`.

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

/-- The blown-up plane is closed: its preimage in pairs of nonzero homogeneous coordinate vectors is
cut out by the incidence relation `z₀ w₁ = z₂ w₀`. -/
theorem isClosed_projectiveBlownUpPlane : IsClosed projectiveBlownUpPlane := by
  rw [← (isOpenQuotientMap_mk'.prodMap isOpenQuotientMap_mk').isQuotientMap.isClosed_preimage]
  have h₁ : Continuous fun p : {v : Fin 3 → ℂ // v ≠ 0} × {w : Fin 2 → ℂ // w ≠ 0} ↦ p.1.val :=
    continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous fun p : {v : Fin 3 → ℂ // v ≠ 0} × {w : Fin 2 → ℂ // w ≠ 0} ↦ p.2.val :=
    continuous_subtypeVal.comp continuous_snd
  convert isClosed_eq (((continuous_apply 0).comp h₁).mul ((continuous_apply 1).comp h₂))
    (((continuous_apply 2).comp h₁).mul ((continuous_apply 0).comp h₂)) using 1
  ext ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  simp [mem_blownUpPlane_iff, hv, hw]

/-- **The blown-up plane is compact**, as a closed subset of the compact space `ℂP² × ℂP¹`. -/
theorem isCompact_projectiveBlownUpPlane : IsCompact projectiveBlownUpPlane :=
  isClosed_projectiveBlownUpPlane.isCompact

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

/-- The circle action on `ℂP² × ℂP¹` is the product of the maps of `ℂP²` and `ℂP¹` induced by
the diagonal linear automorphisms with entries `e^{it}, 1, e^{-it}` and `e^{it}, e^{-it}`. -/
theorem projectiveBlownUpPlaneCircleAction_eq_prodMap (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t =
      Prod.map
        (map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
          (![exp (t * I), 1, exp (-(t * I))] i) (by fin_cases i <;> simp [exp_ne_zero])).toLinearMap
          (LinearEquiv.injective _))
        (map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
          (![exp (t * I), exp (-(t * I))] i) (by fin_cases i <;> simp [exp_ne_zero])).toLinearMap
          (LinearEquiv.injective _)) :=
  (rfl)

/-- The circle action on `ℂP² × ℂP¹` in homogeneous coordinates. -/
@[simp]
theorem projectiveBlownUpPlaneCircleAction_mk (t : ℝ) {z : Fin 3 → ℂ} {w : Fin 2 → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    projectiveBlownUpPlaneCircleAction t (mk ℂ z hz, mk ℂ w hw) =
      (mk ℂ (blownUpPlaneCircleAction t (z, w)).1 (blownUpPlaneCircleAction_fst_ne_zero t hz),
        mk ℂ (blownUpPlaneCircleAction t (z, w)).2
          (blownUpPlaneCircleAction_snd_ne_zero t hw)) := by
  simp only [projectiveBlownUpPlaneCircleAction, map_mk, LinearEquiv.coe_toLinearMap]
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


/-! ### Nonzero vectors of `ℂ²` and `ℂ³` -/

/-- A vector of `ℂ²` is nonzero exactly when one of its two coordinates is. -/
private theorem ne_zero_iff_fin_two {w : Fin 2 → ℂ} : w ≠ 0 ↔ w 0 ≠ 0 ∨ w 1 ≠ 0 := by
  simp [Function.ne_iff, Fin.exists_fin_two]

/-- A vector of `ℂ³` is nonzero exactly when one of its three coordinates is. -/
private theorem ne_zero_iff_fin_three {z : Fin 3 → ℂ} :
    z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
  simp [Function.ne_iff, Fin.exists_fin_succ]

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

theorem blownUpPlaneLowerPole_def :
    blownUpPlaneLowerPole = (mk ℂ (Pi.single 1 1) (by simp), mk ℂ (Pi.single 0 1) (by simp)) :=
  (rfl)

theorem blownUpPlaneUpperPole_def :
    blownUpPlaneUpperPole = (mk ℂ (Pi.single 1 1) (by simp), mk ℂ (Pi.single 1 1) (by simp)) :=
  (rfl)

theorem blownUpPlaneMinPoint_def :
    blownUpPlaneMinPoint = (mk ℂ (Pi.single 0 1) (by simp), mk ℂ (Pi.single 0 1) (by simp)) :=
  (rfl)

theorem blownUpPlaneMaxPoint_def :
    blownUpPlaneMaxPoint = (mk ℂ (Pi.single 2 1) (by simp), mk ℂ (Pi.single 1 1) (by simp)) :=
  (rfl)

theorem blownUpPlaneLowerPole_mem_projectiveBlownUpPlane :
    blownUpPlaneLowerPole ∈ projectiveBlownUpPlane := by
  simp [blownUpPlaneLowerPole, mem_blownUpPlane_iff]

theorem blownUpPlaneUpperPole_mem_projectiveBlownUpPlane :
    blownUpPlaneUpperPole ∈ projectiveBlownUpPlane := by
  simp [blownUpPlaneUpperPole, mem_blownUpPlane_iff]

theorem blownUpPlaneMinPoint_mem_projectiveBlownUpPlane :
    blownUpPlaneMinPoint ∈ projectiveBlownUpPlane := by
  simp [blownUpPlaneMinPoint, mem_blownUpPlane_iff]

theorem blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane :
    blownUpPlaneMaxPoint ∈ projectiveBlownUpPlane := by
  simp [blownUpPlaneMaxPoint, mem_blownUpPlane_iff]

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

@[simp]
theorem projectiveBlownUpPlaneCircleAction_blownUpPlaneLowerPole (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t blownUpPlaneLowerPole = blownUpPlaneLowerPole := by
  rw [blownUpPlaneLowerPole]
  exact projectiveBlownUpPlaneCircleAction_mk_single t 1 0

@[simp]
theorem projectiveBlownUpPlaneCircleAction_blownUpPlaneUpperPole (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t blownUpPlaneUpperPole = blownUpPlaneUpperPole := by
  rw [blownUpPlaneUpperPole]
  exact projectiveBlownUpPlaneCircleAction_mk_single t 1 1

@[simp]
theorem projectiveBlownUpPlaneCircleAction_blownUpPlaneMinPoint (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t blownUpPlaneMinPoint = blownUpPlaneMinPoint := by
  rw [blownUpPlaneMinPoint]
  exact projectiveBlownUpPlaneCircleAction_mk_single t 0 0

@[simp]
theorem projectiveBlownUpPlaneCircleAction_blownUpPlaneMaxPoint (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t blownUpPlaneMaxPoint = blownUpPlaneMaxPoint := by
  rw [blownUpPlaneMaxPoint]
  exact projectiveBlownUpPlaneCircleAction_mk_single t 2 1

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
    exact Or.inl ⟨(mul_eq_zero.1 h₁).resolve_left (by norm_num [Complex.ext_iff]),
      (mul_eq_zero.1 h₂).resolve_left (by norm_num [Complex.ext_iff])⟩
  rcases mul_eq_zero.1 h₁ with ha | h₁
  · rw [sub_eq_zero.1 ha] at h₂
    exact Or.inr
      (Or.inl ⟨h₀, (mul_eq_zero.1 h₂).resolve_left (by norm_num [Complex.ext_iff])⟩)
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
    exact Or.inr ((mul_eq_zero.1 h₁).resolve_left (by norm_num [Complex.ext_iff]))
  · exact Or.inl h₀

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
    have hz' := ne_zero_iff_fin_three.1 hz
    have hw' := ne_zero_iff_fin_two.1 hw
    simp only [blownUpPlaneLowerPole, blownUpPlaneUpperPole, blownUpPlaneMinPoint,
      blownUpPlaneMaxPoint, Prod.mk.injEq, mk_eq_mk_single_iff, Fin.forall_fin_succ]
    rcases eq_zero_of_smul_eq_quarterTurn ha with ⟨h₁, h₂⟩ | ⟨h₀, h₂⟩ | ⟨h₀, h₁⟩ <;>
      rcases eq_zero_of_smul_eq_quarterTurn' hb with k₀ | k₁ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneLowerPole _
    · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneUpperPole _
    · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneMinPoint _
    · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneMaxPoint _

/-- **The fixed points of the circle action.** A point of the blown-up plane is fixed by the whole
circle exactly when it is one of the two poles of the exceptional sphere or one of the points
`([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. -/
theorem forall_projectiveBlownUpPlaneCircleAction_eq_self_iff
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ projectiveBlownUpPlane) :
    (∀ t, projectiveBlownUpPlaneCircleAction t x = x) ↔
      x = blownUpPlaneLowerPole ∨ x = blownUpPlaneUpperPole ∨ x = blownUpPlaneMinPoint ∨
        x = blownUpPlaneMaxPoint := by
  refine ⟨fun h ↦ (projectiveBlownUpPlaneCircleAction_pi_div_two_eq_self_iff hx).1 (h _), ?_⟩
  rintro (rfl | rfl | rfl | rfl) t
  · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneLowerPole t
  · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneUpperPole t
  · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneMinPoint t
  · exact projectiveBlownUpPlaneCircleAction_blownUpPlaneMaxPoint t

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
  rcases h with rfl | rfl | rfl | rfl
  all_goals first
    | exact blownUpPlaneLowerPole_mem_projectiveBlownUpPlane
    | exact blownUpPlaneUpperPole_mem_projectiveBlownUpPlane
    | exact blownUpPlaneMinPoint_mem_projectiveBlownUpPlane
    | exact blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane

/-! ### The exceptional sphere and the proper transform of the line `z₁ = 0` -/

/-- The exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹` of the blown-up plane, the fibre over the
centre `[0 : 1 : 0]` of the blow-up. -/
def blownUpPlaneExceptionalSphere : Set (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  {x | x.1 = mk ℂ (Pi.single 1 1) (by simp)}

theorem mem_blownUpPlaneExceptionalSphere_iff {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} :
    x ∈ blownUpPlaneExceptionalSphere ↔ x.1 = mk ℂ (Pi.single 1 1) (by simp) :=
  Iff.rfl

/-- A point of `ℂP² × ℂP¹` lies on the exceptional sphere exactly when its first factor has
homogeneous coordinates with `z₀ = z₂ = 0`. -/
@[simp]
theorem mk_mem_blownUpPlaneExceptionalSphere_iff {z : Fin 3 → ℂ} (hz : z ≠ 0)
    (y : ℙ ℂ (Fin 2 → ℂ)) :
    (mk ℂ z hz, y) ∈ blownUpPlaneExceptionalSphere ↔ z 0 = 0 ∧ z 2 = 0 := by
  rw [mem_blownUpPlaneExceptionalSphere_iff, mk_eq_mk_single_iff]
  simp [Fin.forall_fin_succ]

/-- The linear embedding `(w₀, w₁) ↦ (w₀, 0, w₁)` of `ℂ²` onto the plane `z₁ = 0` of `ℂ³`. -/
private noncomputable def lineEmbedding : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.pi ![LinearMap.proj 0, 0, LinearMap.proj 1]

private theorem lineEmbedding_apply (w : Fin 2 → ℂ) : lineEmbedding w = ![w 0, 0, w 1] := by
  funext i
  fin_cases i <;> simp [lineEmbedding, LinearMap.pi_apply]

private theorem injective_lineEmbedding : Injective lineEmbedding := fun u v h ↦ by
  rw [lineEmbedding_apply, lineEmbedding_apply] at h
  funext i
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 2

/-- The proper transform `{([w₀ : 0 : w₁], [w₀ : w₁])}` in the blown-up plane of the line `z₁ = 0`
of `ℂP²`, the image of `ℂP¹` under `[w₀ : w₁] ↦ ([w₀ : 0 : w₁], [w₀ : w₁])`. Its points are the
points of the blown-up plane with `z₁ = 0` (`TauCeti.mk_mem_blownUpPlaneProperTransform_iff`). -/
noncomputable def blownUpPlaneProperTransform : Set (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  range fun y ↦ (map lineEmbedding injective_lineEmbedding y, y)

/-- A point `[z₀ : 0 : z₂]` of the line `z₁ = 0` incident to `[w₀ : w₁]` is the point
`[w₀ : 0 : w₁]` of the proper transform. -/
private theorem mk_eq_mk_lineEmbedding {z : Fin 3 → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : z 0 * w 1 = z 2 * w 0) (h₁ : z 1 = 0) :
    mk ℂ z hz =
      mk ℂ (lineEmbedding w) (map_zero lineEmbedding ▸ injective_lineEmbedding.ne hw) := by
  rw [mk_eq_mk_iff', lineEmbedding_apply]
  by_cases h₀ : w 0 = 0
  · have hw₁ : w 1 ≠ 0 := (ne_zero_iff_fin_two.1 hw).resolve_left (not_not.2 h₀)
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

/-- A point of `ℂP² × ℂP¹` lies on the proper transform of the line `z₁ = 0` exactly when its
homogeneous coordinates satisfy `z₁ = 0` and the incidence relation `z₀ w₁ = z₂ w₀`. -/
@[simp]
theorem mk_mem_blownUpPlaneProperTransform_iff {z : Fin 3 → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0)
    (hw : w ≠ 0) :
    (mk ℂ z hz, mk ℂ w hw) ∈ blownUpPlaneProperTransform ↔ z 1 = 0 ∧ z 0 * w 1 = z 2 * w 0 := by
  rw [blownUpPlaneProperTransform, mem_range]
  constructor
  · rintro ⟨y, hy⟩
    rw [Prod.mk.injEq] at hy
    obtain ⟨h, rfl⟩ := hy
    rw [map_mk, eq_comm, mk_eq_mk_iff', lineEmbedding_apply] at h
    obtain ⟨a, rfl⟩ := h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, true_and]
    ring
  · rintro ⟨h₁, hzw⟩
    exact ⟨mk ℂ w hw, by rw [map_mk, ← mk_eq_mk_lineEmbedding hz hw hzw h₁]⟩

theorem blownUpPlaneExceptionalSphere_subset_projectiveBlownUpPlane :
    blownUpPlaneExceptionalSphere ⊆ projectiveBlownUpPlane := by
  rintro ⟨x₁, x₂⟩ hx
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [mk_mem_blownUpPlaneExceptionalSphere_iff] at hx
  rw [mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
  exact ⟨hz, hw, by simp [hx.1, hx.2]⟩

theorem blownUpPlaneProperTransform_subset_projectiveBlownUpPlane :
    blownUpPlaneProperTransform ⊆ projectiveBlownUpPlane := by
  rintro ⟨x₁, x₂⟩ hx
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
  exact ⟨hz, hw, ((mk_mem_blownUpPlaneProperTransform_iff hz hw).1 hx).2⟩

/-- The exceptional sphere and the proper transform of the line `z₁ = 0` are disjoint. -/
theorem disjoint_blownUpPlaneExceptionalSphere_blownUpPlaneProperTransform :
    Disjoint blownUpPlaneExceptionalSphere blownUpPlaneProperTransform := by
  rw [Set.disjoint_left]
  rintro ⟨x₁, x₂⟩ hE hL
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [mk_mem_blownUpPlaneExceptionalSphere_iff] at hE
  rw [mk_mem_blownUpPlaneProperTransform_iff] at hL
  rcases ne_zero_iff_fin_three.1 hz with h | h | h
  exacts [h hE.1, h hL.1, h hE.2]

theorem isClosed_blownUpPlaneExceptionalSphere : IsClosed blownUpPlaneExceptionalSphere :=
  isClosed_eq continuous_fst continuous_const

theorem isPreconnected_blownUpPlaneExceptionalSphere :
    IsPreconnected blownUpPlaneExceptionalSphere := by
  have hE : blownUpPlaneExceptionalSphere =
      {mk ℂ (Pi.single 1 1 : Fin 3 → ℂ) (by simp)} ×ˢ (univ : Set (ℙ ℂ (Fin 2 → ℂ))) := by
    ext x
    simp [mem_blownUpPlaneExceptionalSphere_iff]
  rw [hE]
  exact isPreconnected_singleton.prod isPreconnected_univ

theorem isClosed_blownUpPlaneProperTransform : IsClosed blownUpPlaneProperTransform := by
  rw [blownUpPlaneProperTransform]
  exact (isCompact_range ((continuous_map _ (LinearMap.continuous_of_finiteDimensional _)).prodMk
    continuous_id)).isClosed

/-! ### The fixed set of the half turn -/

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

/-- **The fixed set of the half turn.** A point of the blown-up plane is fixed by the rotation
`t = π`, which generates the subgroup of order two of the circle, exactly when it lies on the
exceptional sphere or on the proper transform of the line `z₁ = 0`. -/
theorem projectiveBlownUpPlaneCircleAction_pi_eq_self_iff
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleAction π x = x ↔
      x ∈ blownUpPlaneExceptionalSphere ∨ x ∈ blownUpPlaneProperTransform := by
  obtain ⟨x₁, x₂⟩ := x
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  obtain ⟨-, -, hzw⟩ := mem_blownUpPlane_iff.1 ((mk_mem_projectiveBlownUpPlane_iff hz hw).1 hx)
  rw [mk_mem_blownUpPlaneExceptionalSphere_iff, mk_mem_blownUpPlaneProperTransform_iff,
    projectiveBlownUpPlaneCircleAction_mk, Prod.mk.injEq, mk_eq_mk_iff', mk_eq_mk_iff',
    blownUpPlaneCircleAction_pi]
  constructor
  · rintro ⟨⟨a, ha⟩, -⟩
    rcases eq_zero_of_smul_eq_halfTurn ha with hz₁ | hz₀₂
    · exact Or.inr ⟨hz₁, hzw⟩
    · exact Or.inl hz₀₂
  · -- The second factor is always fixed, by `-1`; so is the first, by `1` on the exceptional
    -- sphere and by `-1` on the proper transform.
    refine fun h ↦ ⟨?_, ⟨-1, funext fun i ↦ by fin_cases i <;> simp⟩⟩
    rcases h with ⟨hz₀, hz₂⟩ | ⟨hz₁, -⟩
    · exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [hz₀, hz₂]⟩
    · exact ⟨-1, funext fun i ↦ by fin_cases i <;> simp [hz₁]⟩

/-- The fixed set of the half turn on the blown-up plane is the union of the exceptional sphere and
the proper transform of the line `z₁ = 0`. -/
theorem setOf_projectiveBlownUpPlaneCircleAction_pi_eq_self :
    {x ∈ projectiveBlownUpPlane | projectiveBlownUpPlaneCircleAction π x = x} =
      blownUpPlaneExceptionalSphere ∪ blownUpPlaneProperTransform := by
  ext x
  refine ⟨fun h ↦ (projectiveBlownUpPlaneCircleAction_pi_eq_self_iff h.1).1 h.2, fun h ↦ ?_⟩
  have hx : x ∈ projectiveBlownUpPlane :=
    h.elim (fun h ↦ blownUpPlaneExceptionalSphere_subset_projectiveBlownUpPlane h)
      fun h ↦ blownUpPlaneProperTransform_subset_projectiveBlownUpPlane h
  exact ⟨hx, (projectiveBlownUpPlaneCircleAction_pi_eq_self_iff hx).2 h⟩

/-- **The exceptional sphere is a connected component of the fixed set of the half turn.** The
fixed set of the rotation `t = π` on the blown-up plane is the disjoint union of the exceptional
sphere and the proper transform of the line `z₁ = 0`, two closed sets of which the first is
connected, so the connected component through any point of the exceptional sphere is the
exceptional sphere. -/
theorem connectedComponentIn_eq_blownUpPlaneExceptionalSphere
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hx : x ∈ blownUpPlaneExceptionalSphere) :
    connectedComponentIn
        {x ∈ projectiveBlownUpPlane | projectiveBlownUpPlaneCircleAction π x = x} x =
      blownUpPlaneExceptionalSphere := by
  rw [setOf_projectiveBlownUpPlaneCircleAction_pi_eq_self]
  refine Subset.antisymm ?_
    (isPreconnected_blownUpPlaneExceptionalSphere.subset_connectedComponentIn hx subset_union_left)
  have hdisj := disjoint_blownUpPlaneExceptionalSphere_blownUpPlaneProperTransform
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    isClosed_blownUpPlaneExceptionalSphere isClosed_blownUpPlaneProperTransform
    (connectedComponentIn_subset _ _) (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (subset_union_left hx)))
      (hdisj.notMem_of_mem_left hx)

end TauCeti
