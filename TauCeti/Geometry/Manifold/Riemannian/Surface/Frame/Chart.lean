/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Orientation.Rotation
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
public import TauCeti.Analysis.InnerProductSpace.ComplexPairCoordinates
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Orthonormal frames aligned with a chart

The differential of a parametrization extends each constant vector in its coordinate space
to a vector field on its target. On an oriented Riemannian surface, normalizing the first
coordinate field and rotating it by a right angle gives an oriented orthonormal frame.
The second coordinate field has a positive second component in this frame whenever the
parametrization preserves orientation.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Set TauCeti
open scoped ComplexConjugate ContDiff Manifold

namespace PartialDiffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section OrthonormalFrame

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The first frame vector is the normalized real coordinate field. The second is its positive
right-angle rotation. -/
def alignedOrthonormalFrame (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞)
    (o : Manifold.Orientation I M (Fin 2)) (i : Fin 2) (x : M) : TangentSpace I x :=
  letI := o.fact_finrank_tangentSpace x
  let u := NormedSpace.normalize (Φ.coordinateVectorField 1 x)
  ![u, (o.orientationAt x).rightAngleRotation u] i

/-- The first frame vector is the normalized real coordinate field. -/
@[simp]
theorem alignedOrthonormalFrame_zero (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞)
    (o : Manifold.Orientation I M (Fin 2)) (x : M) :
    Φ.alignedOrthonormalFrame o 0 x = NormedSpace.normalize (Φ.coordinateVectorField 1 x) := by
  simp [alignedOrthonormalFrame]

/-- The second frame vector is the positive right-angle rotation of the first. -/
@[simp]
theorem alignedOrthonormalFrame_one (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞)
    (o : Manifold.Orientation I M (Fin 2)) (x : M) :
    Φ.alignedOrthonormalFrame o 1 x =
      (letI := o.fact_finrank_tangentSpace x;
        (o.orientationAt x).rightAngleRotation (Φ.alignedOrthonormalFrame o 0 x)) :=
  by simp [alignedOrthonormalFrame]

variable (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞) (o : Manifold.Orientation I M (Fin 2))

private theorem norm_alignedOrthonormalFrame_zero {x : M} (hx : x ∈ Φ.target) :
    ‖Φ.alignedOrthonormalFrame o 0 x‖ = 1 := by
  rw [alignedOrthonormalFrame_zero]
  exact NormedSpace.norm_normalize (Φ.coordinateVectorField_ne_zero (by simp) one_ne_zero hx)

/-- The aligned frame is orthonormal at every point in the target. -/
theorem orthonormal_alignedOrthonormalFrame {x : M} (hx : x ∈ Φ.target) :
    Orthonormal ℝ (fun i ↦ Φ.alignedOrthonormalFrame o i x) := by
  let := o.fact_finrank_tangentSpace x
  have hnorm := Φ.norm_alignedOrthonormalFrame_zero o hx
  have hnorm' : ‖Φ.alignedOrthonormalFrame o 1 x‖ = 1 := by
    simpa only [alignedOrthonormalFrame_one, LinearIsometryEquiv.norm_map] using hnorm
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · -- The finite index in this diagonal branch reduces to the literal `0` in `hnorm`.
    change inner ℝ (Φ.alignedOrthonormalFrame o 0 x) (Φ.alignedOrthonormalFrame o 0 x) = 1
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  · simp
  · simp
  · -- The finite index in this diagonal branch reduces to the literal `1` in `hnorm'`.
    change inner ℝ (Φ.alignedOrthonormalFrame o 1 x) (Φ.alignedOrthonormalFrame o 1 x) = 1
    rw [real_inner_self_eq_norm_sq, hnorm', one_pow]

/-- In the aligned frame, the real coordinate field has positive real component equal to its
norm and zero second component. -/
theorem inner_alignedOrthonormalFrame_coordinateVectorField_one {x : M} (hx : x ∈ Φ.target) :
    inner ℝ (Φ.alignedOrthonormalFrame o 0 x) (Φ.coordinateVectorField 1 x) =
        ‖Φ.coordinateVectorField 1 x‖ ∧
      0 < ‖Φ.coordinateVectorField 1 x‖ ∧
      inner ℝ (Φ.alignedOrthonormalFrame o 1 x) (Φ.coordinateVectorField 1 x) = 0 := by
  let X := Φ.coordinateVectorField 1 x
  let s := Φ.alignedOrthonormalFrame o
  have horth := Φ.orthonormal_alignedOrthonormalFrame o hx
  have hp : 0 < ‖X‖ := norm_pos_iff.mpr
    (Φ.coordinateVectorField_ne_zero (by simp) (one_ne_zero : (1 : ℂ) ≠ 0) hx)
  have hscale : X = ‖X‖ • s 0 x := by
    have hf : s 0 x = ‖X‖⁻¹ • X := Φ.alignedOrthonormalFrame_zero o x
    rw [hf, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  refine ⟨?_, hp, ?_⟩
  · calc
      _ = inner ℝ (s 0 x) (‖X‖ • s 0 x) := congrArg (inner ℝ (s 0 x)) hscale
      _ = _ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, horth.norm_eq_one, one_pow, mul_one]
  · exact (congrArg (inner ℝ (s 1 x)) hscale).trans (by
      rw [real_inner_smul_right, horth.2 (by decide : (1 : Fin 2) ≠ 0), mul_zero])

/-- The real coordinate field has positive real complex coordinate in the aligned frame. -/
theorem innerPairCoordinates_alignedOrthonormalFrame_coordinateVectorField_one
    {x : M} (hx : x ∈ Φ.target) :
    innerPairCoordinates (Φ.alignedOrthonormalFrame o · x) (Φ.coordinateVectorField 1 x) =
      (‖Φ.coordinateVectorField 1 x‖ : ℂ) := by
  obtain ⟨hreal, _, himag⟩ := Φ.inner_alignedOrthonormalFrame_coordinateVectorField_one o hx
  simp only [innerPairCoordinates_eq_inner_add_mul_I, hreal, himag,
    Complex.ofReal_zero, zero_mul, add_zero]

/-- The oriented Riemannian area of the aligned frame is one. -/
theorem riemannianVolumeForm_alignedOrthonormalFrame {x : M} (hx : x ∈ Φ.target) :
    riemannianVolumeForm o x
      ![Φ.alignedOrthonormalFrame o 0 x, Φ.alignedOrthonormalFrame o 1 x] = 1 :=
  (Manifold.Orientation.eq_rightAngleRotation_iff_riemannianVolumeForm_eq_one o
    ((Φ.orthonormal_alignedOrthonormalFrame o hx).norm_eq_one 0)
    ((Φ.orthonormal_alignedOrthonormalFrame o hx).norm_eq_one 1)).mp
    (Φ.alignedOrthonormalFrame_one o x)

/-- The two coordinate fields, in real then imaginary order, have positive oriented area
where the parametrization preserves orientation. -/
theorem riemannianVolumeForm_coordinateVectorField_pos
    {x : M} (hx : x ∈ Φ.target)
    (hΦ : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o Φ (Φ.symm x)) :
    0 < riemannianVolumeForm o x
      ![Φ.coordinateVectorField 1 x, Φ.coordinateVectorField Complex.I x] := by
  have hsymm := hΦ.partialDiffeomorph_symm hx (by simp)
  have hX := Φ.mfderiv_symm_coordinateVectorField (by simp) 1 hx
  have hY := Φ.mfderiv_symm_coordinateVectorField (by simp) Complex.I hx
  rw [o.riemannianVolumeForm_eq_areaForm]
  apply (hsymm.im_conj_mvfderiv_mul_pos_iff
    (Φ.coordinateVectorField 1 x) (Φ.coordinateVectorField Complex.I x)).mp
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, hX, hY]
  -- For the normed-space model, the tangent-space identification sends `1` and `I` to themselves.
  change 0 < (conj (1 : ℂ) * Complex.I).im
  simp

/-- The differential of an orientation-preserving parametrization sends the ordered complex
basis to a pair with positive oriented area. -/
theorem riemannianVolumeForm_mfderiv_basisOneI_pos {z : ℂ} (hz : z ∈ Φ.source)
    (hΦ : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o Φ z) :
    0 < riemannianVolumeForm o (Φ z)
      (fun i ↦ mfderiv 𝓘(ℝ, ℂ) I Φ z (Complex.basisOneI i)) := by
  have hpres : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o Φ (Φ.symm (Φ z)) :=
    (Φ.left_inv hz).symm ▸ hΦ
  have harea := Φ.riemannianVolumeForm_coordinateVectorField_pos o (Φ.map_source hz) hpres
  have hvec : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) I Φ z (Complex.basisOneI i)) =
      ![mfderiv 𝓘(ℝ, ℂ) I Φ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I Φ z Complex.I] := by
    funext i
    rw [Complex.coe_basisOneI]
    fin_cases i <;> rfl
  simpa only [hvec, Φ.coordinateVectorField_apply_image _ hz] using harea

/-- When the parametrization preserves orientation, the imaginary coordinate field has positive
component in the second frame direction. -/
theorem inner_alignedOrthonormalFrame_one_coordinateVectorField_I_pos
    {x : M} (hx : x ∈ Φ.target)
    (hΦ : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o Φ (Φ.symm x)) :
    0 < inner ℝ (Φ.alignedOrthonormalFrame o 1 x) (Φ.coordinateVectorField Complex.I x) := by
  let := o.fact_finrank_tangentSpace x
  rw [alignedOrthonormalFrame_one, _root_.Orientation.inner_rightAngleRotation_left,
    alignedOrthonormalFrame_zero, NormedSpace.normalize, map_smul, LinearMap.smul_apply,
    ← o.riemannianVolumeForm_eq_areaForm]
  have hne := Φ.coordinateVectorField_ne_zero (by simp) (one_ne_zero : (1 : ℂ) ≠ 0) hx
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne))
    (Φ.riemannianVolumeForm_coordinateVectorField_pos o hx hΦ)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiffOn_alignedOrthonormalFrame_zero :
    CMDiff[Φ.target] ∞ (T% (Φ.alignedOrthonormalFrame o 0)) := by
  intro x hx
  have hne := Φ.coordinateVectorField_ne_zero (by simp) (one_ne_zero : (1 : ℂ) ≠ 0) hx
  have hli : LinearIndepOn ℝ (fun _ : ℕ ↦ Φ.coordinateVectorField 1 x) (Set.Iic ⊥) := by
    rw [Set.Iic_bot, linearIndepOn_singleton_iff]
    exact hne
  have hg := ContMDiffWithinAt.gramSchmidtNormed_bundle
    (b := id) (v := fun _ : ℕ ↦ Φ.coordinateVectorField 1) (⊥ : ℕ)
    (fun _ _ ↦ Φ.contMDiffOn_coordinateVectorField (m := ∞) (by simp) (1 : ℂ) x hx) hli
  simpa only [InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidt_bot,
    alignedOrthonormalFrame_zero, NormedSpace.normalize, RCLike.ofReal_real_eq_id, id_eq] using hg

/-- The chart-aligned orthonormal frame is smooth on the target. -/
theorem isLocalFrameOn_alignedOrthonormalFrame :
    IsLocalFrameOn I E ∞ (Φ.alignedOrthonormalFrame o) Φ.target where
  linearIndependent hx := (Φ.orthonormal_alignedOrthonormalFrame o hx).linearIndependent
  generating {x} hx := by
    have hli := (Φ.orthonormal_alignedOrthonormalFrame o hx).linearIndependent
    exact (hli.span_eq_top_of_card_eq_finrank' (o.finrank_tangentSpace_eq x).symm).ge
  contMDiffOn i := by
    fin_cases i
    · exact Φ.contMDiffOn_alignedOrthonormalFrame_zero o
    · intro x hx
      -- The second `fin_cases` branch is the literal frame index `1`.
      change CMDiffAt[Φ.target] ∞ (T% (Φ.alignedOrthonormalFrame o 1)) x
      rw [funext (Φ.alignedOrthonormalFrame_one o)]
      exact (o.contMDiffAt_rightAngleRotation
        ((Φ.contMDiffOn_alignedOrthonormalFrame_zero o x hx).contMDiffAt
          (Φ.open_target.mem_nhds hx))).contMDiffWithinAt

end OrthonormalFrame

end PartialDiffeomorph
