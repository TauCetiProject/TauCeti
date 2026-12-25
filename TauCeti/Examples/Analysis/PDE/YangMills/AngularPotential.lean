/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import TauCeti.MeasureTheory.Function.MemLpLoc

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

/-- At distance at most `2 ε` from the axis, the size of `X dθ` is at least `|X| / (2 ε)`. -/
private theorem norm_le_mul_norm_angularPotential {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ offAxis) {ε : ℝ} (hε : 0 ≤ ε) (h : x 0 ^ 2 + x 1 ^ 2 ≤ (2 * ε) ^ 2) :
    ‖X‖ ≤ 2 * ε * ‖angularPotential X x‖ := by
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-x 1, x 0, 0]
  have hv : ‖v‖ ≤ 2 * ε := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (le_trans (le_of_eq ?_) h)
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
    _ ≤ ‖angularPotential X x‖ * (2 * ε) := by gcongr
    _ = 2 * ε * ‖angularPotential X x‖ := mul_comm _ _

/-- The closed box in `ℝ³` with corners `a` and `b`. -/
private def box (a b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.ofLp ⁻¹' Icc a b

private theorem mem_box {a b : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ box a b ↔ ∀ i, x i ∈ Icc (a i) (b i) :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem volume_box (a b : Fin 3 → ℝ) :
    volume (box a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

/-- **`X dθ` is not in `L³` near a point of the axis**, for `X ≠ 0`. -/
theorem not_memLpLoc_angularPotential (hX : X ≠ 0) {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hpU : p ∈ U) (hp : p ∉ offAxis) :
    ¬MemLpLoc 3 U (angularPotential X) := by
  intro h
  have hp' : p 0 ^ 2 + p 1 ^ 2 = 0 := by simpa using hp
  have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hpU)
  -- The integral of `|A|³` over the ball is finite, say at most `M`.
  have hL := memLpLoc_iff.1 h _ hrU (isCompact_closedBall p r)
  have hM := hL.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hL.aestronglyMeasurable] at hM
  set M := (∫⁻ x in Metric.closedBall p r, ‖angularPotential X x‖ₑ ^ (3 : ℝ≥0∞).toReal).toReal
  -- Take `ε ≤ s = r / 2` with `|X|³ s / (4 ε) > M`.
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let s := r / 2
  let c := ‖X‖ ^ 3 * s / 4
  let ε := min s (c / (M + 1))
  have hs : 0 < s := by positivity
  have hc : 0 < c := by positivity
  have hε : 0 < ε := lt_min hs (div_pos hc (by positivity))
  -- On the box `ε / 2 ≤ x₀ ≤ ε`, `|x₁| ≤ ε`, `|x₂ - p₂| ≤ s`, of volume `2 ε² s`, the size of `A`
  -- is at least `|X| / (2 ε)`.
  let a : Fin 3 → ℝ := ![ε / 2, -ε, p 2 - s]
  let b : Fin 3 → ℝ := ![ε, ε, p 2 + s]
  have hbox {x} (hx : x ∈ box a b) : (ε / 2 ≤ x 0 ∧ x 0 ≤ ε) ∧ (-ε ≤ x 1 ∧ x 1 ≤ ε) ∧
      p 2 - s ≤ x 2 ∧ x 2 ≤ p 2 + s :=
    ⟨mem_box.1 hx 0, mem_box.1 hx 1, mem_box.1 hx 2⟩
  have hsub : box a b ⊆ Metric.closedBall p r := by
    intro x hx
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := hbox hx
    have hεs : ε ≤ s := min_le_left _ _
    rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1, sub_zero]
    have e0 : x 0 ^ 2 ≤ s ^ 2 := by nlinarith
    have e1 : x 1 ^ 2 ≤ s ^ 2 := by nlinarith
    have e2 : (x 2 - p 2) ^ 2 ≤ s ^ 2 := by nlinarith
    have : r ^ 2 = 4 * s ^ 2 := by simp only [s]; ring
    nlinarith [sq_nonneg s]
  have hlow {x} (hx : x ∈ box a b) :
      ENNReal.ofReal ((‖X‖ / (2 * ε)) ^ 3) ≤ ‖angularPotential X x‖ₑ ^ (3 : ℝ≥0∞).toReal := by
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, -⟩ := hbox hx
    have hx0 : 0 < x 0 := lt_of_lt_of_le (by positivity) h0
    have hρ : x 0 ^ 2 + x 1 ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith
    have hle := norm_le_mul_norm_angularPotential (X := X) (mem_offAxis.2 (by positivity)) hε.le hρ
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    gcongr
    rwa [div_le_iff₀' (by positivity)]
  have hvol : volume (box a b) = ENNReal.ofReal (2 * ε ^ 2 * s) := by
    have h0 : b 0 - a 0 = ε / 2 := sub_half ε
    have h1 : b 1 - a 1 = 2 * ε := by simp [a, b, two_mul]
    have h2 : b 2 - a 2 = 2 * s := by simp [a, b, two_mul]
    rw [volume_box, Fin.prod_univ_three, h0, h1, h2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hint : ENNReal.ofReal (c / ε) ≤ ENNReal.ofReal M := by
    calc ENNReal.ofReal (c / ε)
        = ENNReal.ofReal ((‖X‖ / (2 * ε)) ^ 3) * volume (box a b) := by
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [c]
          field_simp
          ring
      _ = ∫⁻ _ in box a b, ENNReal.ofReal ((‖X‖ / (2 * ε)) ^ 3) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in box a b, ‖angularPotential X x‖ₑ ^ (3 : ℝ≥0∞).toReal :=
          setLIntegral_mono' (measurableSet_Icc.preimage (by fun_prop)) fun x hx => hlow hx
      _ ≤ ∫⁻ x in Metric.closedBall p r, ‖angularPotential X x‖ₑ ^ (3 : ℝ≥0∞).toReal :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hM.ne).symm
  have hcε : M + 1 ≤ c / ε := by
    rw [le_div_iff₀ hε, ← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  linarith [(ENNReal.ofReal_le_ofReal_iff hM0).1 hint]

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
