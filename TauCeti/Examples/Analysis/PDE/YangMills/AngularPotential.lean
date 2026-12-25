/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import TauCeti.Analysis.Distribution.TestFunction.CubicalGrid
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

/-!
# The flat potential `X dθ` is not a rough potential near its axis

On `ℝ³`, let `θ` be the angle around the axis `x₀ = x₁ = 0` and let `ρ = (x₀² + x₁²)^{1/2}` be the
distance to it. For an element `X` of the Lie algebra of a compact matrix structure group, the
potential `A = X dθ`, where `dθ = ρ⁻² (x₀ dx₁ - x₁ dx₀)`, is smooth and flat off the axis. For
`G = U(1)` and `X = i` it is `i dθ`.

The size of `A` is `|X| ρ⁻¹`, which is not in `L³` near any point of the axis, because
`∫ ρ⁻³ dx = ∞` there. As `W^{1,3/2}_loc ⊆ L³_loc` in dimension three, `A` is not of the critical
class `W^{1,3/2}_loc` on any open set meeting the axis, unless `X = 0`. So a flat potential
with a `ρ⁻¹` singularity along a line, such as `X dθ`, need not be a rough potential.

## Main declarations

* `TauCeti.AngularPotentialExample.angularPotential`: the potential `X dθ`.
* `TauCeti.AngularPotentialExample.hasCurvatureOn_angularPotential`: it is flat off the axis.
* `TauCeti.AngularPotentialExample.norm_angularPotential`: its size is `|X| / ρ`.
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

/-- **The size of `X dθ` is `|X| / ρ`**, where `ρ` is the distance to the axis. On the axis both
sides are `0`. -/
theorem norm_angularPotential (x : EuclideanSpace ℝ (Fin 3)) :
    ‖angularPotential X x‖ = ‖X‖ / √(x 0 ^ 2 + x 1 ^ 2) := by
  set ρ := √(x 0 ^ 2 + x 1 ^ 2)
  have hρsq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) ?_
  · have hv : |x 0 * v 1 - x 1 * v 0| ≤ ρ * ‖v‖ := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hρsq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 * v 0 + x 1 * v 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (v 2)),
        mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (v 2))]
    rw [angularPotential_apply, norm_smul, Real.norm_eq_abs, abs_mul, ← hρsq, abs_inv, abs_sq]
    calc (ρ ^ 2)⁻¹ * |x 0 * v 1 - x 1 * v 0| * ‖X‖ ≤ (ρ ^ 2)⁻¹ * (ρ * ‖v‖) * ‖X‖ := by gcongr
      _ = ‖X‖ / ρ * ‖v‖ := by
        rcases hρ0.eq_or_lt with h | h
        · simp [← h]
        · field_simp
  · rcases hρ0.eq_or_lt with h | h
    · simp [← h]
    -- The unnormalised angular direction `v` has length `ρ` and `X dθ` takes the value `X` on it.
    let v : EuclideanSpace ℝ (Fin 3) := !₂[-x 1, x 0, 0]
    have hv : ‖v‖ = ρ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hρ0, hρsq]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, v, add_comm]
    have hX : angularPotential X x v = X := by
      have : x 0 * v 1 - x 1 * v 0 = ρ ^ 2 := by simp [v, hρsq]; ring
      rw [angularPotential_apply, this, ← hρsq, inv_mul_cancel₀ (by positivity), one_smul]
    rw [div_le_iff₀ h, ← hv]
    simpa only [hX] using (angularPotential X x).le_opNorm v

/-- The projection `x ↦ (x₀, x₁)` of `ℝ³` along the axis. -/
private abbrev axisProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  coordProj (Fin.castLEEmb (by decide : 2 ≤ 3))

private theorem norm_axisProj (x : EuclideanSpace ℝ (Fin 3)) :
    ‖axisProj x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (axisProj x)), norm_coordProj_sq, Fin.sum_univ_two]
  rfl

/-- **`X dθ` is not in `L³` near a point of the axis**, for `X ≠ 0`. -/
theorem not_memLpLoc_angularPotential (hX : X ≠ 0) {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hpU : p ∈ U) (hp : p ∉ offAxis) :
    ¬MemLpLoc 3 U (angularPotential X) := by
  intro h
  have hPp : axisProj p = 0 := by
    rw [← norm_eq_zero, norm_axisProj, not_not.1 (mem_offAxis.not.1 hp), Real.sqrt_zero]
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hpU)
  have hint : IntegrableOn (fun x => ‖angularPotential X x‖ ^ (3 : ℝ)) (Metric.closedBall p r) := by
    simpa [IntegrableOn] using
      (memLpLoc_iff.1 h _ hrU (isCompact_closedBall p r)).integrable_norm_rpow
        (by norm_num) (by norm_num)
  -- `ρ⁻³ = |X|⁻³ |A|³`, where `ρ = ‖axisProj x‖`; on the axis both sides are `0` in Lean.
  have hpow : IntegrableOn ((fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (-3 : ℝ)) ∘ axisProj)
      (Metric.closedBall p r) := by
    refine (hint.const_mul (‖X‖ ^ (-3 : ℝ))).congr (ae_of_all _ fun x => ?_)
    have hX0 : ‖X‖ ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hX) _).ne'
    simp only [Function.comp_apply]
    rw [norm_angularPotential, ← norm_axisProj,
      Real.div_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
      Real.rpow_neg (norm_nonneg _), div_eq_mul_inv, inv_mul_cancel_left₀ hX0]
  -- So `‖y‖⁻³` would be integrable near the origin of the plane.
  obtain ⟨t, ht, hgt⟩ := hpow.exists_mem_nhds_integrableOn_of_comp_surjective (ν := volume)
    (Metric.closedBall_mem_nhds p hr) (coordProj_surjective _)
  rw [hPp] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  have := (integrableOn_norm_rpow_ball_iff hδ).1 (hgt.mono_set hball)
  rw [finrank_euclideanSpace_fin] at this
  norm_num at this

/-- **The angular potential is not rough across the axis.** The potential `X dθ` is of the critical
class `W^{1,3/2}_loc` on an open subset `U` of `ℝ³` exactly when `X = 0` or `U` does not meet the
axis. -/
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
