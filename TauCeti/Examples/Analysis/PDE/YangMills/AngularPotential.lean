/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

/-!
# A flat potential with a line singularity is not a rough potential

On `ℝ³`, let `θ` be the angle around the axis `x₀ = x₁ = 0` and let `ρ = (x₀² + x₁²)^{1/2}` be the
distance to it. For an element `X` of the Lie algebra of a compact matrix structure group, the
potential `A = X dθ`, where `dθ = ρ⁻² (x₀ dx₁ - x₁ dx₀)`, is smooth and flat off the axis. For
`G = U(1)` and `X = i` it is `i dθ`.

The size of `A` is `|X| ρ⁻¹`, which is not in `L³` near any point of the axis, because
`∫ ρ⁻³ dx = ∞` there. As `W^{1,3/2}_loc ⊆ L³_loc` in dimension three, `A` is not of the critical
class `W^{1,3/2}_loc` on any open set meeting the axis, unless `X = 0`. So the class of rough
connections excludes line singularities, even flat ones.

## Main declarations

* `TauCeti.AngularPotentialExample.angularPotential`: the potential `X dθ`.
* `TauCeti.AngularPotentialExample.hasCurvatureOn_angularPotential`: it is flat off the axis.
* `TauCeti.AngularPotentialExample.isRoughPotential_angularPotential_iff`: it is a rough
  potential on `U` exactly when `X = 0` or `U` does not meet the axis.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti.CompactMatrixStructureGroup
open scoped ENNReal

namespace TauCeti.AngularPotentialExample

/-- The complement in `ℝ³` of the axis `x₀ = x₁ = 0`. -/
def offAxis : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | x 0 ^ 2 + x 1 ^ 2 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩

@[simp]
theorem mem_offAxis {x : EuclideanSpace ℝ (Fin 3)} : x ∈ offAxis ↔ x 0 ^ 2 + x 1 ^ 2 ≠ 0 :=
  Iff.rfl

/-- The coordinate `xᵢ` on `ℝ³`. -/
private abbrev coord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

variable {n : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}

/-- The bilinear map `(x, v) ↦ (x₀ v₁ - x₁ v₀) X`, which is `X ρ² dθ`. -/
private def rotationForm (X : S.NormedLieAlgebra) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] S.NormedLieAlgebra :=
  (coord 0).smulRight ((coord 1).smulRight X) - (coord 1).smulRight ((coord 0).smulRight X)

private theorem rotationForm_apply (X : S.NormedLieAlgebra) (x v : EuclideanSpace ℝ (Fin 3)) :
    rotationForm X x v = (x 0 * v 1 - x 1 * v 0) • X := by
  simp [rotationForm, sub_smul, mul_smul]

/-- The potential `X dθ = X ρ⁻² (x₀ dx₁ - x₁ dx₀)` on `ℝ³`, where `θ` is the angle around the axis
`x₀ = x₁ = 0` and `ρ` the distance to it. On the axis its value is `0`. -/
def angularPotential (X : S.NormedLieAlgebra) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] S.NormedLieAlgebra :=
  (x 0 ^ 2 + x 1 ^ 2)⁻¹ • rotationForm X x

variable {X : S.NormedLieAlgebra}

theorem angularPotential_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    angularPotential X x v = ((x 0 ^ 2 + x 1 ^ 2)⁻¹ * (x 0 * v 1 - x 1 * v 0)) • X := by
  simp [angularPotential, rotationForm_apply, smul_smul]

@[simp]
theorem angularPotential_zero : angularPotential (0 : S.NormedLieAlgebra) = 0 := by
  ext x v : 2
  simp [angularPotential_apply]

/-! ### The potential off the axis -/

/-- The potential `X dθ` is smooth off the axis. -/
theorem contDiffOn_angularPotential {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (angularPotential X) offAxis :=
  (ContDiffOn.inv (((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2)).contDiffOn
    fun _ hx => mem_offAxis.1 hx).smul (rotationForm X).contDiff.contDiffOn

/-- The derivative of the coefficient `x ↦ A_w(x)` of the angular potential. -/
private theorem fderiv_angularPotential_apply {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ offAxis)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (angularPotential X) x v w =
      ((x 0 ^ 2 + x 1 ^ 2)⁻¹ * (v 0 * w 1 - v 1 * w 0) -
        ((x 0 ^ 2 + x 1 ^ 2) ^ 2)⁻¹ * (2 * (x 0 * v 0 + x 1 * v 1)) *
          (x 0 * w 1 - x 1 * w 0)) • X := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2) _ x :=
    ((coord 0).hasFDerivAt.pow 2).fun_add ((coord 1).hasFDerivAt.pow 2)
  have h := ((hasDerivAt_inv (mem_offAxis.1 hx)).comp_hasFDerivAt x hsq).fun_smul
    (rotationForm X).hasFDerivAt
  refine (congrArg (fun L => L v w) h.fderiv).trans ?_
  simp only [Function.comp_apply, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat, smul_add, smul_smul, neg_mul, neg_smul, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, rotationForm_apply, ← add_smul]
  congr 1
  ring

/-- **The angular potential is flat off the axis.** -/
theorem hasCurvatureOn_angularPotential :
    S.HasCurvatureOn offAxis (angularPotential X) 0 := by
  refine contDiffOn_angularPotential.hasCurvatureOn.congr_ae_curvature ?_
  refine ae_restrict_of_forall_mem offAxis.isOpen.measurableSet fun x hx => ?_
  ext1 v; ext1 w
  have h0 := mem_offAxis.1 hx
  rw [curvatureOfFDeriv_apply, fderiv_angularPotential_apply hx, fderiv_angularPotential_apply hx,
    angularPotential_apply, angularPotential_apply, smul_lie, lie_smul, lie_self, smul_zero,
    smul_zero, add_zero, ← sub_smul]
  convert zero_smul ℝ X using 2
  field_simp
  ring

/-! ### The potential near the axis -/

/-- The projection `x ↦ (x₀, x₁)` of `ℝ³` along the axis. -/
private def axisProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![coord 0, coord 1]

private theorem axisProj_apply (x : EuclideanSpace ℝ (Fin 3)) : axisProj x = !₂[x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private theorem axisProj_surjective : Function.Surjective axisProj := fun y =>
  ⟨!₂[y 0, y 1, 0], by ext i; fin_cases i <;> simp [axisProj_apply]⟩

private theorem norm_axisProj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖axisProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [axisProj_apply, EuclideanSpace.norm_sq_eq]

/-- At distance `ρ > 0` from the axis, the size of `X dθ` is at least `|X| / ρ`. -/
private theorem norm_le_norm_axisProj_mul_norm_angularPotential {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ offAxis) : ‖X‖ ≤ ‖axisProj x‖ * ‖angularPotential X x‖ := by
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-x 1, x 0, 0]
  have hv : ‖v‖ = ‖axisProj x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_axisProj_sq]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, v, add_comm]
  have hX : angularPotential X x v = X := by
    have h0 := mem_offAxis.1 hx
    rw [angularPotential_apply]
    convert one_smul ℝ X
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  calc ‖X‖ = ‖angularPotential X x v‖ := by rw [hX]
    _ ≤ ‖angularPotential X x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖axisProj x‖ * ‖angularPotential X x‖ := by rw [hv, mul_comm]

/-- **`X dθ` is not in `L³` near a point of the axis**, for `X ≠ 0`. -/
theorem not_memLpLoc_angularPotential (hX : X ≠ 0) {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hpU : p ∈ U) (hp : p ∉ offAxis) :
    ¬MemLpLoc 3 U (angularPotential X) := by
  intro h
  have hPp : axisProj p = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_axisProj_sq]
    simpa using hp
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hpU)
  have hint : IntegrableOn (fun x => ‖angularPotential X x‖ ^ (3 : ℝ)) (Metric.closedBall p r) := by
    simpa [IntegrableOn] using
      (memLpLoc_iff.1 h _ hrU (isCompact_closedBall p r)).integrable_norm_rpow
        (by norm_num) (by norm_num)
  -- `ρ⁻³ ≤ |X|⁻³ |A|³`, where `ρ = ‖axisProj x‖`; on the axis the left side is `0` in Lean.
  have hpow : IntegrableOn ((fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (-3 : ℝ)) ∘ axisProj)
      (Metric.closedBall p r) := by
    refine (hint.const_mul (‖X‖ ^ (-3 : ℝ))).mono'
      (by fun_prop : Measurable ((fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (-3 : ℝ)) ∘
        axisProj)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    rcases (norm_nonneg (axisProj x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
      positivity
    · have hx : x ∈ offAxis := mem_offAxis.2 (norm_axisProj_sq x ▸ (pow_pos h0 2).ne')
      rw [Real.rpow_neg h0.le, Real.rpow_neg (norm_nonneg X),
        le_inv_mul_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hX) _),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos h0 _), ← Real.mul_rpow (by positivity) h0.le,
        mul_comm]
      gcongr
      exact norm_le_norm_axisProj_mul_norm_angularPotential hx
  -- So `‖y‖⁻³` would be integrable near the origin of the plane.
  obtain ⟨t, ht, hgt⟩ := hpow.exists_mem_nhds_integrableOn_of_comp_surjective (ν := volume)
    (Metric.closedBall_mem_nhds p hr) axisProj_surjective
  rw [hPp] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  have := (integrableOn_norm_rpow_ball_iff hδ).1 (hgt.mono_set hball)
  rw [finrank_euclideanSpace_fin] at this
  norm_num at this

/-- **Line singularities are not rough.** The potential `X dθ` is of the critical class
`W^{1,3/2}_loc` on an open subset `U` of `ℝ³` exactly when `X = 0` or `U` does not meet the axis. -/
theorem isRoughPotential_angularPotential_iff {U : Opens (EuclideanSpace ℝ (Fin 3))} :
    S.IsRoughPotential U (angularPotential X) ↔ X = 0 ∨ U ≤ offAxis := by
  constructor
  · intro h
    by_contra! hX
    obtain ⟨p, hpU, hp⟩ := not_le_iff_exists_mem_notMem.1 hX.2
    exact not_memLpLoc_angularPotential hX.1 hpU hp (by simpa using h.memLpLoc_finrank)
  · rintro (rfl | hU)
    · rw [angularPotential_zero]
      exact isRoughPotential_zero
    · exact (contDiffOn_angularPotential.mono hU).isRoughPotential

end TauCeti.AngularPotentialExample
