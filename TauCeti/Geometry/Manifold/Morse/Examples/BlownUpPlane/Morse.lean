/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Manifold
public import TauCeti.Geometry.Manifold.Morse.CWModel.Lacunary
public import TauCeti.Geometry.Manifold.Morse.Perfect
public import TauCeti.Geometry.Manifold.Morse.Projectivization
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The invariant height on the blown-up plane is a perfect Morse function

On the plane blown up at `[0 : 1 : 0]`, the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`), the circle-invariant height

`f = -(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|w₀|² - |w₁|²) / (|w₀|² + |w₁|²)`

(`TauCeti.projectiveBlownUpPlaneHeight ε`) is, for `0 < ε`, a Morse function on the underlying
real manifold of `B` (`TauCeti.isMorse_projectiveBlownUpPlaneHeight`). Its critical points are
exactly the four fixed points of the circle action
(`TauCeti.criticalPoints_projectiveBlownUpPlaneHeight`,
`TauCeti.image_val_criticalPoints_projectiveBlownUpPlaneHeight`):

| fixed point | value | Morse index |
|---|---|---|
| `([1 : 0 : 0], [1 : 0])` | `-1 - ε` | `0` |
| lower pole `([0 : 1 : 0], [1 : 0])` of `E` | `-ε` | `2` |
| upper pole `([0 : 1 : 0], [0 : 1])` of `E` | `ε` | `2` |
| `([0 : 0 : 1], [0 : 1])` | `1 + ε` | `4` |

where `E = {[0 : 1 : 0]} × ℂP¹` is the exceptional sphere. The two poles of `E` are thus
nondegenerate critical points of the same index `2`. This is an input of the classical observation
that the height admits no invariant Morse–Smale metric: the flow of a pseudo-gradient invariant
under the half turn of the circle action preserves `E`
(`TauCeti.coe_flow_mem_blownUpPlaneExceptionalSphere`), so its orbits inside `E` join two critical
points of equal index (`TauCeti.not_isMorseSmale_projectiveBlownUpPlaneHeight`). All the Morse
indices are even, so the height is nevertheless a perfect Morse function
(`TauCeti.isPerfectMorse_projectiveBlownUpPlaneHeight`), and in each degree `n` the homology
`Hₙ(B; R)` is the coproduct of one copy of `R` for each critical point of index `n`, for
coefficients `R` in any abelian category with coproducts, such as `ℤ`
(`TauCeti.nonempty_singularHomology_iso_sigma_projectiveBlownUpPlaneHeight`). In particular the
second Betti number of `B` is `2` (`TauCeti.bettiNumber_projectiveBlownUpPlane_two`), one more than
that of `ℂP²`.

**The proof.** The height on `B` is the moment function of `ℂP²` with weights `(-1, 0, 1)` plus `ε`
times that of `ℂP¹` with weights `(-1, 1)`, so it is smooth
(`TauCeti.contMDiff_projectiveBlownUpPlaneHeight`). The charts of `B` at the four fixed points,
`TauCeti.coe_chartAt_blownUpPlaneLowerPole_symm` and its analogues, cover `B`, and in each of them
the height is the coordinate expression computed in
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Basic`
(`TauCeti.projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm` and its analogues). There, for
`0 < ε`, the centre of each chart is its only critical point
(`TauCeti.fderiv_blownUpPlaneHeight_comp_lowerPoleChart_eq_zero_iff` and its analogues), and the
Hessians at the centres give the nondegeneracy and the Morse indices.

## Main results

* `TauCeti.criticalPoints_projectiveBlownUpPlaneHeight`: for `0 < ε` the critical points are the
  four fixed points.
* `TauCeti.isMorse_projectiveBlownUpPlaneHeight`: for `0 < ε` the height is a Morse function.
* `TauCeti.manifoldMorseIndex_projectiveBlownUpPlaneHeight_lowerPole` and its three analogues: the
  Morse indices `2`, `2`, `0` and `4`.
* `TauCeti.isPerfectMorse_projectiveBlownUpPlaneHeight`: the height is a perfect Morse function.
* `TauCeti.nonempty_singularHomology_iso_sigma_projectiveBlownUpPlaneHeight`: the homology of `B`
  in degree `n` is a coproduct of copies of the coefficients over the critical points of index `n`.
* `TauCeti.bettiNumber_projectiveBlownUpPlane_two`: the second Betti number of `B` is `2`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 7 (complex blowing up).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 (the CW model) and §4 (the example of `ℂℙⁿ`, a perfect Morse function with even
  indices).
* R. Bott, *Lectures on Morse theory, old and new*, Bull. Amer. Math. Soc. (N.S.) 7 (1982),
  331–358, §1 (the lacunary principle).
-/

public section

open Set Function Projectivization
open scoped LinearAlgebra.Projectivization Manifold ContDiff
open AlgebraicTopology CategoryTheory Limits

universe v w

namespace TauCeti

variable {ε : ℝ}

/-! ### The height on the manifold -/

/-- The circle-invariant height on the blown-up plane `B ⊆ ℂP² × ℂP¹`,
`-(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|w₀|² - |w₁|²) / (|w₀|² + |w₁|²)`: the moment
function of `ℂP²` with weights `(-1, 0, 1)` plus `ε` times that of `ℂP¹` with weights `(-1, 1)`. In
homogeneous coordinates it is `TauCeti.blownUpPlaneHeight ε`
(`TauCeti.projectiveBlownUpPlaneHeight_mk`). -/
noncomputable def projectiveBlownUpPlaneHeight (ε : ℝ) (x : projectiveBlownUpPlane) : ℝ :=
  projectiveMomentFunction ℂ ![-1, 0, 1] (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1 +
    ε * projectiveMomentFunction ℂ ![-1, 1] (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2

theorem projectiveBlownUpPlaneHeight_def (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneHeight ε x =
      projectiveMomentFunction ℂ ![-1, 0, 1] (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1 +
        ε * projectiveMomentFunction ℂ ![-1, 1] (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2 :=
  (rfl)

/-- The height of a point of the blown-up plane is `TauCeti.blownUpPlaneHeight` of any of its
homogeneous coordinates. -/
theorem projectiveBlownUpPlaneHeight_eq {x : projectiveBlownUpPlane} {z : Fin 3 → ℂ}
    {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hx : (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) = (mk ℂ z hz, mk ℂ w hw)) :
    projectiveBlownUpPlaneHeight ε x = blownUpPlaneHeight ε (z, w) := by
  rw [projectiveBlownUpPlaneHeight_def, hx, projectiveMomentFunction_mk,
    projectiveMomentFunction_mk, blownUpPlaneHeight_def]
  simp [Fin.sum_univ_succ]
  ring

@[simp]
theorem projectiveBlownUpPlaneHeight_mk {z : Fin 3 → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : (mk ℂ z hz, mk ℂ w hw) ∈ projectiveBlownUpPlane) :
    projectiveBlownUpPlaneHeight ε ⟨(mk ℂ z hz, mk ℂ w hw), h⟩ = blownUpPlaneHeight ε (z, w) :=
  projectiveBlownUpPlaneHeight_eq hz hw rfl

/-- The height is smooth, indeed real-analytic, on the underlying real manifold of the blown-up
plane: it is the restriction of a smooth function on `ℂP² × ℂP¹`. -/
theorem contMDiff_projectiveBlownUpPlaneHeight (ε : ℝ) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) r (projectiveBlownUpPlaneHeight ε) := by
  have hval : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) r
      (Subtype.val : projectiveBlownUpPlane → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff.restrictScalars ℝ
  exact ((contMDiff_projectiveMomentFunction _).comp (contMDiff_fst.comp hval)).add
    (contMDiff_const.mul ((contMDiff_projectiveMomentFunction _).comp (contMDiff_snd.comp hval)))

/-- **The height is invariant under the circle action.** -/
@[simp]
theorem projectiveBlownUpPlaneHeight_projectiveBlownUpPlaneCircleDiffeomorph (t : ℝ)
    (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneHeight ε (projectiveBlownUpPlaneCircleDiffeomorph t x) =
      projectiveBlownUpPlaneHeight ε x := by
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [projectiveBlownUpPlaneHeight_mk, projectiveBlownUpPlaneHeight_eq
    (blownUpPlaneCircleAction_fst_ne_zero t hz) (blownUpPlaneCircleAction_snd_ne_zero t hw)
    (by rw [coe_projectiveBlownUpPlaneCircleDiffeomorph_apply,
      projectiveBlownUpPlaneCircleAction_mk]),
    blownUpPlaneHeight_circleAction]

/-! ### The height in the charts at the four fixed points -/

/-- In the chart of `B` at the lower pole of the exceptional sphere, the height is
`TauCeti.blownUpPlaneHeight ε ∘ TauCeti.blownUpPlaneLowerPoleChart`. -/
theorem projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm :
    projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ)
      (⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ :
        projectiveBlownUpPlane)).symm = blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart :=
  funext fun q ↦ projectiveBlownUpPlaneHeight_eq _ _ (coe_chartAt_blownUpPlaneLowerPole_symm q)

/-- In the chart of `B` at the upper pole of the exceptional sphere, the height is
`TauCeti.blownUpPlaneHeight ε ∘ TauCeti.blownUpPlaneUpperPoleChart`. -/
theorem projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm :
    projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ)
      (⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :
        projectiveBlownUpPlane)).symm = blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart :=
  funext fun q ↦ projectiveBlownUpPlaneHeight_eq _ _ (coe_chartAt_blownUpPlaneUpperPole_symm q)

/-- In the chart of `B` at `([1 : 0 : 0], [1 : 0])`, the height is
`TauCeti.blownUpPlaneHeight ε ∘ TauCeti.blownUpPlaneMinChart`. -/
theorem projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm :
    projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ)
      (⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :
        projectiveBlownUpPlane)).symm = blownUpPlaneHeight ε ∘ blownUpPlaneMinChart :=
  funext fun q ↦ projectiveBlownUpPlaneHeight_eq _ _ (coe_chartAt_blownUpPlaneMinPoint_symm q)

/-- In the chart of `B` at `([0 : 0 : 1], [0 : 1])`, the height is
`TauCeti.blownUpPlaneHeight ε ∘ TauCeti.blownUpPlaneMaxChart`. -/
theorem projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm :
    projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ)
      (⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :
        projectiveBlownUpPlane)).symm = blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart :=
  funext fun q ↦ projectiveBlownUpPlaneHeight_eq _ _ (coe_chartAt_blownUpPlaneMaxPoint_symm q)

/-! ### From the charts to the manifold -/

section Chart

variable {P : projectiveBlownUpPlane} {φ : ℂ × ℂ → ℝ}

private theorem projectiveBlownUpPlaneHeight_comp_extend_symm
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ) :
    projectiveBlownUpPlaneHeight ε ∘ ((chartAt (ℂ × ℂ) P).extend 𝓘(ℝ, ℂ × ℂ)).symm = φ := by
  rw [OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, comp_id, hφ]

private theorem extend_chartAt_apply (x : projectiveBlownUpPlane) :
    (chartAt (ℂ × ℂ) P).extend 𝓘(ℝ, ℂ × ℂ) x = chartAt (ℂ × ℂ) P x := by
  rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_comp]

private theorem chartAt_symm_zero (hP : chartAt (ℂ × ℂ) P P = 0) :
    (chartAt (ℂ × ℂ) P).symm 0 = P := by
  rw [← hP, (chartAt (ℂ × ℂ) P).left_inv (mem_chart_source _ P)]

/-- The height at the centre `P` of a chart is the value at `0` of its coordinate expression. -/
private theorem projectiveBlownUpPlaneHeight_eq_of_chartAt
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ)
    (hP : chartAt (ℂ × ℂ) P P = 0) : projectiveBlownUpPlaneHeight ε P = φ 0 := by
  rw [← chartAt_symm_zero hP]
  exact congrFun hφ 0

/-- A point of a chart of `B` is a critical point of the height exactly when its coordinates are
a critical point of the coordinate expression `φ` of the height. -/
private theorem mvfderiv_chartAt_symm_eq_zero_iff
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ) (q : ℂ × ℂ) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) ((chartAt (ℂ × ℂ) P).symm q) = 0 ↔
      fderiv ℝ φ q = 0 := by
  have hq : q ∈ (chartAt (ℂ × ℂ) P).target := by simp
  rw [mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero (IsManifold.chart_mem_maximalAtlas P)
    ((chartAt (ℂ × ℂ) P).map_target hq), projectiveBlownUpPlaneHeight_comp_extend_symm hφ,
    extend_chartAt_apply, (chartAt (ℂ × ℂ) P).right_inv hq]

/-- If the coordinate expression `φ` of the height in the chart at `P` has the centre `0 = P` as
its only critical point, then `P` is the only critical point of the height in that chart. -/
private theorem mem_criticalPoints_chartAt_symm_iff
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ)
    (hP : chartAt (ℂ × ℂ) P P = 0) (hcrit : ∀ q, fderiv ℝ φ q = 0 ↔ q = 0) (q : ℂ × ℂ) :
    (chartAt (ℂ × ℂ) P).symm q ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) ↔
      (chartAt (ℂ × ℂ) P).symm q = P := by
  rw [mem_criticalPoints, mvfderiv_chartAt_symm_eq_zero_iff hφ, hcrit]
  refine ⟨fun h ↦ h ▸ chartAt_symm_zero hP, fun h ↦ ?_⟩
  have hq : q ∈ (chartAt (ℂ × ℂ) P).target := by simp
  exact (((chartAt (ℂ × ℂ) P).right_inv hq).symm.trans (congrArg _ h)).trans hP

private theorem mem_criticalPoints_of_chartAt
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ)
    (hP : chartAt (ℂ × ℂ) P P = 0) (hcrit : fderiv ℝ φ 0 = 0) :
    P ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) := by
  rw [← chartAt_symm_zero hP, mem_criticalPoints, mvfderiv_chartAt_symm_eq_zero_iff hφ]
  exact hcrit

private theorem isManifoldNondegenerateCriticalPoint_iff_of_chartAt
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ)
    (hP : chartAt (ℂ × ℂ) P P = 0) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) P ↔
      IsNondegenerateCriticalPoint φ 0 := by
  rw [isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas P) (mem_chart_source _ P),
    projectiveBlownUpPlaneHeight_comp_extend_symm hφ,
    extend_chartAt_apply, hP]

private theorem manifoldMorseIndex_eq_of_chartAt
    (hφ : projectiveBlownUpPlaneHeight ε ∘ (chartAt (ℂ × ℂ) P).symm = φ)
    (hP : chartAt (ℂ × ℂ) P P = 0) (hcrit : fderiv ℝ φ 0 = 0) :
    manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) P = morseIndex φ 0 := by
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas P)
    (mem_chart_source _ P) (contMDiff_projectiveBlownUpPlaneHeight ε).contMDiffAt
    (mem_criticalPoints.1 (mem_criticalPoints_of_chartAt hφ hP hcrit)),
    projectiveBlownUpPlaneHeight_comp_extend_symm hφ,
    extend_chartAt_apply, hP]

end Chart

/-! ### The four fixed points -/

/-- The lower pole `([0 : 1 : 0], [1 : 0])` of the exceptional sphere is a critical point of the
height. -/
theorem lowerPole_mem_criticalPoints_projectiveBlownUpPlaneHeight :
    (⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) :=
  mem_criticalPoints_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm
    chartAt_blownUpPlaneLowerPole_self fderiv_blownUpPlaneHeight_comp_lowerPoleChart_zero

/-- The upper pole `([0 : 1 : 0], [0 : 1])` of the exceptional sphere is a critical point of the
height. -/
theorem upperPole_mem_criticalPoints_projectiveBlownUpPlaneHeight :
    (⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) :=
  mem_criticalPoints_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm
    chartAt_blownUpPlaneUpperPole_self fderiv_blownUpPlaneHeight_comp_upperPoleChart_zero

/-- The point `([1 : 0 : 0], [1 : 0])` is a critical point of the height. -/
theorem minPoint_mem_criticalPoints_projectiveBlownUpPlaneHeight :
    (⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) :=
  mem_criticalPoints_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm
    chartAt_blownUpPlaneMinPoint_self fderiv_blownUpPlaneHeight_comp_minChart_zero

/-- The point `([0 : 0 : 1], [0 : 1])` is a critical point of the height. -/
theorem maxPoint_mem_criticalPoints_projectiveBlownUpPlaneHeight :
    (⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) :=
  mem_criticalPoints_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm
    chartAt_blownUpPlaneMaxPoint_self fderiv_blownUpPlaneHeight_comp_maxChart_zero

/-- For `ε ≠ 0`, the lower pole of the exceptional sphere is a nondegenerate critical point of the
height. -/
theorem isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_lowerPole (hε : ε ≠ 0) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ :=
  (isManifoldNondegenerateCriticalPoint_iff_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm
    chartAt_blownUpPlaneLowerPole_self).2
    (isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_lowerPoleChart hε)

/-- For `ε ≠ 0`, the upper pole of the exceptional sphere is a nondegenerate critical point of the
height. -/
theorem isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_upperPole (hε : ε ≠ 0) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :=
  (isManifoldNondegenerateCriticalPoint_iff_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm
    chartAt_blownUpPlaneUpperPole_self).2
    (isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_upperPoleChart hε)

/-- For `ε ≠ -1`, the point `([1 : 0 : 0], [1 : 0])` is a nondegenerate critical point of the
height. -/
theorem isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_minPoint (hε : ε ≠ -1) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :=
  (isManifoldNondegenerateCriticalPoint_iff_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm
    chartAt_blownUpPlaneMinPoint_self).2
    (isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_minChart hε)

/-- For `ε ≠ -1`, the point `([0 : 0 : 1], [0 : 1])` is a nondegenerate critical point of the
height. -/
theorem isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_maxPoint (hε : ε ≠ -1) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :=
  (isManifoldNondegenerateCriticalPoint_iff_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm
    chartAt_blownUpPlaneMaxPoint_self).2
    (isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_maxChart hε)

/-- For `0 ≤ ε`, the height has Morse index `2` at the lower pole of the exceptional sphere. -/
theorem manifoldMorseIndex_projectiveBlownUpPlaneHeight_lowerPole (hε : 0 ≤ ε) :
    manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ = 2 := by
  rw [manifoldMorseIndex_eq_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm
    chartAt_blownUpPlaneLowerPole_self fderiv_blownUpPlaneHeight_comp_lowerPoleChart_zero]
  exact morseIndex_blownUpPlaneHeight_comp_lowerPoleChart hε

/-- For `0 < ε`, the height has Morse index `2` at the upper pole of the exceptional sphere. -/
theorem manifoldMorseIndex_projectiveBlownUpPlaneHeight_upperPole (hε : 0 < ε) :
    manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ = 2 := by
  rw [manifoldMorseIndex_eq_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm
    chartAt_blownUpPlaneUpperPole_self fderiv_blownUpPlaneHeight_comp_upperPoleChart_zero]
  exact morseIndex_blownUpPlaneHeight_comp_upperPoleChart hε

/-- For `-1 ≤ ε`, the height has Morse index `0` at `([1 : 0 : 0], [1 : 0])`. -/
theorem manifoldMorseIndex_projectiveBlownUpPlaneHeight_minPoint (hε : -1 ≤ ε) :
    manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ = 0 := by
  rw [manifoldMorseIndex_eq_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm
    chartAt_blownUpPlaneMinPoint_self fderiv_blownUpPlaneHeight_comp_minChart_zero]
  exact morseIndex_blownUpPlaneHeight_comp_minChart hε

/-- For `-1 < ε`, the height has Morse index `4` at `([0 : 0 : 1], [0 : 1])`. -/
theorem manifoldMorseIndex_projectiveBlownUpPlaneHeight_maxPoint (hε : -1 < ε) :
    manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)
      ⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ = 4 := by
  rw [manifoldMorseIndex_eq_of_chartAt projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm
    chartAt_blownUpPlaneMaxPoint_self fderiv_blownUpPlaneHeight_comp_maxChart_zero]
  exact morseIndex_blownUpPlaneHeight_comp_maxChart hε

/-- The height at the lower pole of the exceptional sphere is `-ε`. -/
@[simp]
theorem projectiveBlownUpPlaneHeight_lowerPole :
    projectiveBlownUpPlaneHeight ε
      ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ = -ε :=
  (projectiveBlownUpPlaneHeight_eq_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm
    chartAt_blownUpPlaneLowerPole_self).trans blownUpPlaneHeight_lowerPoleChart_zero

/-- The height at the upper pole of the exceptional sphere is `ε`. -/
@[simp]
theorem projectiveBlownUpPlaneHeight_upperPole :
    projectiveBlownUpPlaneHeight ε
      ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ = ε :=
  (projectiveBlownUpPlaneHeight_eq_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm
    chartAt_blownUpPlaneUpperPole_self).trans blownUpPlaneHeight_upperPoleChart_zero

/-- The height at `([1 : 0 : 0], [1 : 0])` is `-1 - ε`. -/
@[simp]
theorem projectiveBlownUpPlaneHeight_minPoint :
    projectiveBlownUpPlaneHeight ε
      ⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ = -1 - ε :=
  (projectiveBlownUpPlaneHeight_eq_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm
    chartAt_blownUpPlaneMinPoint_self).trans blownUpPlaneHeight_minChart_zero

/-- The height at `([0 : 0 : 1], [0 : 1])` is `1 + ε`. -/
@[simp]
theorem projectiveBlownUpPlaneHeight_maxPoint :
    projectiveBlownUpPlaneHeight ε
      ⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ = 1 + ε :=
  (projectiveBlownUpPlaneHeight_eq_of_chartAt
    projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm
    chartAt_blownUpPlaneMaxPoint_self).trans blownUpPlaneHeight_maxChart_zero

/-! ### The critical points and the Morse property -/

/-- Every point of the blown-up plane lies in the image of the inverse of one of the charts at the
four fixed points. -/
private theorem exists_chartAt_symm_eq (x : projectiveBlownUpPlane) :
    (∃ q, (chartAt (ℂ × ℂ) (⟨blownUpPlaneLowerPole,
        blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ : projectiveBlownUpPlane)).symm q = x) ∨
      (∃ q, (chartAt (ℂ × ℂ) (⟨blownUpPlaneUpperPole,
        blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ : projectiveBlownUpPlane)).symm q = x) ∨
      (∃ q, (chartAt (ℂ × ℂ) (⟨blownUpPlaneMinPoint,
        blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ : projectiveBlownUpPlane)).symm q = x) ∨
      ∃ q, (chartAt (ℂ × ℂ) (⟨blownUpPlaneMaxPoint,
        blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ : projectiveBlownUpPlane)).symm q = x := by
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
  have hp : (x₁.rep, x₂.rep) ∈ blownUpPlane := mem_projectiveBlownUpPlane_iff.1 hx
  obtain ⟨hz, hw, hzw⟩ := mem_blownUpPlane_iff.1 hp
  simp only at hz hw hzw
  -- a rescaling of homogeneous coordinates gives the same pair of points
  have key {a : Fin 3 → ℂ} {b : Fin 2 → ℂ} {c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
      (h : (x₁.rep, x₂.rep) = (c • a, d • b)) : (x₁, x₂) = (mk ℂ a ha, mk ℂ b hb) := by
    rw [Prod.mk.injEq] at h ⊢
    exact ⟨by rw [← mk_rep x₁, mk_eq_mk_iff']; exact ⟨c, h.1.symm⟩,
      by rw [← mk_rep x₂, mk_eq_mk_iff']; exact ⟨d, h.2.symm⟩⟩
  by_cases h₁ : x₁.rep 1 = 0
  · by_cases h₀ : x₁.rep 0 = 0
    · -- `z₀ = z₁ = 0`, so `z₂ ≠ 0`, and the incidence relation forces `w₀ = 0`, so `w₁ ≠ 0`
      have h₂ : x₁.rep 2 ≠ 0 := fun h₂ ↦ hz (funext fun i ↦ by fin_cases i <;> simpa)
      have h₃ : x₂.rep 1 ≠ 0 := fun h₃ ↦ hw (funext fun i ↦ by
        fin_cases i
        · simpa [h₀, h₂] using hzw
        · simpa)
      obtain ⟨q, c, d, -, -, h⟩ := exists_eq_smul_blownUpPlaneMaxChart hp h₂ h₃
      exact Or.inr (Or.inr (Or.inr ⟨q, Subtype.ext
        ((coe_chartAt_blownUpPlaneMaxPoint_symm q).trans (key _ _ h).symm)⟩))
    · -- `z₁ = 0` and `z₀ ≠ 0`, and the incidence relation forces `w₀ ≠ 0`
      have h₃ : x₂.rep 0 ≠ 0 := fun h₃ ↦ hw (funext fun i ↦ by
        fin_cases i
        · simpa
        · simpa [h₀, h₃] using hzw)
      obtain ⟨q, c, d, -, -, h⟩ := exists_eq_smul_blownUpPlaneMinChart hp h₀ h₃
      exact Or.inr (Or.inr (Or.inl ⟨q, Subtype.ext
        ((coe_chartAt_blownUpPlaneMinPoint_symm q).trans (key _ _ h).symm)⟩))
  · by_cases h₃ : x₂.rep 0 = 0
    · have h₄ : x₂.rep 1 ≠ 0 := fun h₄ ↦ hw (funext fun i ↦ by fin_cases i <;> simpa)
      obtain ⟨q, c, d, -, -, h⟩ := exists_eq_smul_blownUpPlaneUpperPoleChart hp h₁ h₄
      exact Or.inr (Or.inl ⟨q, Subtype.ext
        ((coe_chartAt_blownUpPlaneUpperPole_symm q).trans (key _ _ h).symm)⟩)
    · obtain ⟨q, c, d, -, -, h⟩ := exists_eq_smul_blownUpPlaneLowerPoleChart hp h₁ h₃
      exact Or.inl ⟨q, Subtype.ext
        ((coe_chartAt_blownUpPlaneLowerPole_symm q).trans (key _ _ h).symm)⟩

/-- **The critical points of the height.** For `0 < ε`, the critical points of the height on the
blown-up plane are exactly the four fixed points of the circle action: the two poles of the
exceptional sphere and the points `([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`. -/
theorem criticalPoints_projectiveBlownUpPlaneHeight (hε : 0 < ε) :
    criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) =
      Subtype.val ⁻¹' {blownUpPlaneLowerPole, blownUpPlaneUpperPole, blownUpPlaneMinPoint,
        blownUpPlaneMaxPoint} := by
  ext ⟨x, hxB⟩
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    rcases exists_chartAt_symm_eq ⟨x, hxB⟩ with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      rw [← hq] at hx
    · rw [mem_criticalPoints_chartAt_symm_iff
        projectiveBlownUpPlaneHeight_comp_chartAt_lowerPole_symm chartAt_blownUpPlaneLowerPole_self
        (fderiv_blownUpPlaneHeight_comp_lowerPoleChart_eq_zero_iff hε)] at hx
      exact Or.inl (congrArg Subtype.val (hq.symm.trans hx))
    · rw [mem_criticalPoints_chartAt_symm_iff
        projectiveBlownUpPlaneHeight_comp_chartAt_upperPole_symm chartAt_blownUpPlaneUpperPole_self
        (fderiv_blownUpPlaneHeight_comp_upperPoleChart_eq_zero_iff hε)] at hx
      exact Or.inr (Or.inl (congrArg Subtype.val (hq.symm.trans hx)))
    · rw [mem_criticalPoints_chartAt_symm_iff
        projectiveBlownUpPlaneHeight_comp_chartAt_minPoint_symm chartAt_blownUpPlaneMinPoint_self
        (fderiv_blownUpPlaneHeight_comp_minChart_eq_zero_iff hε)] at hx
      exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val (hq.symm.trans hx))))
    · rw [mem_criticalPoints_chartAt_symm_iff
        projectiveBlownUpPlaneHeight_comp_chartAt_maxPoint_symm chartAt_blownUpPlaneMaxPoint_self
        (fderiv_blownUpPlaneHeight_comp_maxChart_eq_zero_iff hε)] at hx
      exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val (hq.symm.trans hx))))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [lowerPole_mem_criticalPoints_projectiveBlownUpPlaneHeight,
      upperPole_mem_criticalPoints_projectiveBlownUpPlaneHeight,
      minPoint_mem_criticalPoints_projectiveBlownUpPlaneHeight,
      maxPoint_mem_criticalPoints_projectiveBlownUpPlaneHeight]

/-- For `0 < ε`, a point of the blown-up plane is a critical point of the height exactly when it is
one of the four fixed points of the circle action. -/
theorem mem_criticalPoints_projectiveBlownUpPlaneHeight_iff (hε : 0 < ε)
    {x : projectiveBlownUpPlane} :
    x ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) ↔
      x = ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ ∨
        x = ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ ∨
        x = ⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ ∨
        x = ⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ := by
  simp only [criticalPoints_projectiveBlownUpPlaneHeight hε, mem_preimage, mem_insert_iff,
    mem_singleton_iff, Subtype.ext_iff]

/-- **The critical points of the height are the fixed points of the circle action**, for `0 < ε`. -/
theorem image_val_criticalPoints_projectiveBlownUpPlaneHeight (hε : 0 < ε) :
    Subtype.val '' criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) =
      {x ∈ projectiveBlownUpPlane | ∀ t, projectiveBlownUpPlaneCircleAction t x = x} := by
  rw [criticalPoints_projectiveBlownUpPlaneHeight hε, Subtype.image_preimage_coe,
    setOf_forall_projectiveBlownUpPlaneCircleAction_eq_self, inter_eq_right]
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [blownUpPlaneLowerPole_mem_projectiveBlownUpPlane,
    blownUpPlaneUpperPole_mem_projectiveBlownUpPlane,
    blownUpPlaneMinPoint_mem_projectiveBlownUpPlane,
    blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane]

/-- **The invariant height on the blown-up plane is a Morse function** for `0 < ε`. -/
theorem isMorse_projectiveBlownUpPlaneHeight (hε : 0 < ε) :
    IsMorse 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
  refine ⟨(contMDiff_projectiveBlownUpPlaneHeight ε).contMDiffOn, fun x _ hx ↦ ?_⟩
  rcases (mem_criticalPoints_projectiveBlownUpPlaneHeight_iff hε).1 hx with rfl | rfl | rfl | rfl
  · exact isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_lowerPole hε.ne'
  · exact isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_upperPole hε.ne'
  · exact isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_minPoint (by linarith)
  · exact isManifoldNondegenerateCriticalPoint_projectiveBlownUpPlaneHeight_maxPoint (by linarith)

/-- For `0 < ε`, every critical point of the height has even Morse index: `2` at the poles of the
exceptional sphere, `0` and `4` at the other two fixed points. -/
theorem even_manifoldMorseIndex_projectiveBlownUpPlaneHeight (hε : 0 < ε)
    {x : projectiveBlownUpPlane}
    (hx : x ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε)) :
    Even (manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) x) := by
  rcases (mem_criticalPoints_projectiveBlownUpPlaneHeight_iff hε).1 hx with rfl | rfl | rfl | rfl
  · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_lowerPole hε.le]
    exact even_two
  · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_upperPole hε]
    exact even_two
  · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_minPoint (by linarith)]
    decide
  · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_maxPoint (by linarith)]
    decide

/-- **The invariant height on the blown-up plane is a perfect Morse function** for `0 < ε`, for
every division ring of coefficients: all its Morse indices are even. -/
theorem isPerfectMorse_projectiveBlownUpPlaneHeight (hε : 0 < ε) (k : Type) [DivisionRing k] :
    IsPerfectMorse 𝓘(ℝ, ℂ × ℂ) k (projectiveBlownUpPlaneHeight ε) :=
  (isMorse_projectiveBlownUpPlaneHeight hε).isPerfectMorse_of_even fun _ ↦
    even_manifoldMorseIndex_projectiveBlownUpPlaneHeight hε

/-- **The homology of the blown-up plane from the invariant height.** For `0 < ε` all Morse indices
of the height are even, so in every degree `n` the homology `Hₙ(B; R)` is the coproduct of one copy
of `R` for each critical point of index `n`, for coefficients `R` in any abelian category with
coproducts; for `R = ℤ` this is the integral homology. -/
theorem nonempty_singularHomology_iso_sigma_projectiveBlownUpPlaneHeight (hε : 0 < ε)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{0} A] (R : A) (n : ℕ) :
    Nonempty (((singularHomologyFunctor A n).obj R).obj (TopCat.of projectiveBlownUpPlane) ≅
      ∐ fun _ : ↥{x ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) |
        manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) x = n} ↦ R) :=
  (isMorse_projectiveBlownUpPlaneHeight hε).nonempty_singularHomology_iso_sigma_of_even
    (fun _ ↦ even_manifoldMorseIndex_projectiveBlownUpPlaneHeight hε) R n

/-- **The second Betti number of the blown-up plane is `2`**, over every division ring of
coefficients, one more than that of `ℂP²`. -/
theorem bettiNumber_projectiveBlownUpPlane_two (k : Type) [DivisionRing k] :
    bettiNumber k projectiveBlownUpPlane 2 = 2 := by
  have hset : {x ∈ criticalPoints 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight 1) |
      manifoldMorseIndex 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight 1) x = 2} =
      {⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩,
        ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩} := by
    ext x
    rw [mem_sep_iff, mem_criticalPoints_projectiveBlownUpPlaneHeight_iff one_pos, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_minPoint (by norm_num)] at h
        exact absurd h (by norm_num)
      · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_maxPoint (by norm_num)] at h
        exact absurd h (by norm_num)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, manifoldMorseIndex_projectiveBlownUpPlaneHeight_lowerPole zero_le_one⟩
      · exact ⟨Or.inr (Or.inl rfl),
          manifoldMorseIndex_projectiveBlownUpPlaneHeight_upperPole one_pos⟩
  rw [(isPerfectMorse_projectiveBlownUpPlaneHeight one_pos k).bettiNumber_eq_ncard, hset]
  -- the two poles are distinct, since the height takes the values `-1` and `1` there
  refine ncard_pair fun h ↦ ?_
  have h' := congrArg (projectiveBlownUpPlaneHeight 1) h
  rw [projectiveBlownUpPlaneHeight_lowerPole, projectiveBlownUpPlaneHeight_upperPole] at h'
  norm_num at h'

end TauCeti
