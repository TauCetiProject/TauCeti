/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Dynamics.HardSphere.TwoBody.CollisionTime
import TauCeti.MeasureTheory.Measure.Haar.Submersion
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Null exceptional sets for the Euclidean two-body map

The reduced collision discriminant has nonzero differential at a grazing state with
nonzero velocity and positive radius. At the tangent contact point, a displacement
variation along the contact point leaves the radial inner product unchanged and changes
the squared displacement. Thus grazing states are null by the Haar submersion theorem.

Free contact at a prescribed time is also null, since the free displacement map is a
surjective continuous linear map and the contact sphere is Haar-null.
-/

public section

open MeasureTheory Measure Set Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_collisionDiscriminant_apply_fst (ε : ℝ) (p : E × E) (v : E) :
    fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p (v, 0) =
      2 * inner ℝ p.fst p.snd * inner ℝ v p.snd -
        ‖p.snd‖ ^ 2 * (2 * inner ℝ p.fst v) := by
  have hi := (hasFDerivAt_fst (p := p)).inner ℝ hasFDerivAt_snd
  have hu := (hasFDerivAt_snd (p := p)).norm_sq
  have ha := (hasFDerivAt_fst (p := p)).norm_sq
  have hp := (hi.pow 2).sub (hu.mul (ha.sub (hasFDerivAt_const (ε ^ 2) p)))
  have h : HasFDerivAt (𝕜 := ℝ) (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) _ p :=
    hp.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      collisionDiscriminant_def ε z.fst z.snd)
  rw [h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply, innerSL_apply_apply]
  simp [smul_eq_mul]

private theorem surjective_fderiv_collisionDiscriminant_of_grazing {ε : ℝ} (hε : 0 < ε)
    {p : E × E} (hu : p.snd ≠ 0) (hD : collisionDiscriminant ε p.fst p.snd = 0) :
    Function.Surjective (fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p) := by
  let t := collisionTime ε p.fst p.snd
  let q := p.fst + t • p.snd
  have hqu : inner ℝ q p.snd = 0 := by
    dsimp only [q, t]
    rw [inner_collisionTime_velocity ε p.fst hu, hD, Real.sqrt_zero, neg_zero]
  have hn : ‖q‖ = ε := norm_collisionTime hε.le hu (by rw [hD])
  have ha : p.fst = q - t • p.snd := (add_sub_cancel_right _ _).symm
  have haq : inner ℝ p.fst q = ε ^ 2 := by
    rw [ha, inner_sub_left, real_inner_smul_left, real_inner_comm q p.snd, hqu, mul_zero,
      sub_zero, real_inner_self_eq_norm_sq, hn]
  let f := fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p
  have hf : f (q, 0) ≠ 0 := by
    dsimp only [f]
    rw [fderiv_collisionDiscriminant_apply_fst, hqu, haq, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hε.ne')))
  intro y
  exact ⟨(y / f (q, 0)) • (q, 0), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf]⟩

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Grazing states with nonzero relative velocity have zero product phase volume at positive
collision radius. This version also covers zero-dimensional position spaces. -/
theorem volume_grazing_nonzeroVelocity_eq_zero {ε : ℝ} (hε : 0 < ε) :
    volume {p : E × E | p.snd ≠ 0 ∧ collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  let D (z : E × E) := collisionDiscriminant ε z.fst z.snd
  let := Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  have hD : ContDiff ℝ 1 D := by
    simp only [D, collisionDiscriminant_def]
    exact ((contDiff_fst.inner ℝ contDiff_snd).pow 2).sub
      ((contDiff_snd.norm_sq ℝ).mul ((contDiff_fst.norm_sq ℝ).sub contDiff_const))
  have hs : volume ({0} : Set ℝ) = 0 := measure_singleton _
  have h := TauCeti.addHaar_preimage_inter_eq_zero_of_surjective_fderiv
    (μ₀ := (volume : Measure (E × E))) (A := {p : E × E | p.snd ≠ 0 ∧ D p = 0})
    (θ := D) (fun _ _ ↦ hD.contDiffAt)
    (fun _ hp ↦ surjective_fderiv_collisionDiscriminant_of_grazing hε hp.left hp.right) hs
  have he : D ⁻¹' ({0} : Set ℝ) ∩ {p | p.snd ≠ 0 ∧ D p = 0} =
      {p | p.snd ≠ 0 ∧ D p = 0} :=
    inter_eq_right.mpr (fun _ hp ↦ hp.right)
  rw [he] at h
  exact h

private theorem volume_preimage_eq_zero_of_surjective {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (L : (E × E) →L[ℝ] F) (hL : Function.Surjective L)
    {s : Set F} (hs : volume s = 0) : volume (L ⁻¹' s) = 0 := by
  let := Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
  simpa only [inter_univ] using TauCeti.addHaar_preimage_inter_eq_zero_of_surjective_fderiv
    (μ₀ := (volume : Measure (E × E))) (A := univ) (θ := L)
    (fun _ _ ↦ L.contDiff.contDiffAt)
    (fun _ _ ↦ by simpa [L.hasFDerivAt.fderiv] using hL) hs

/-- The zero-discriminant set has zero product phase volume in positive dimension. -/
theorem volume_grazing_eq_zero [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    volume {p : E × E | collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  have hzero : volume {p : E × E | p.snd = 0} = 0 :=
    volume_preimage_eq_zero_of_surjective (snd ℝ E E) (fun y ↦ ⟨(0, y), rfl⟩)
      (measure_singleton (0 : E))
  refine measure_mono_null (t := {p : E × E | p.snd = 0} ∪
    {p : E × E | p.snd ≠ 0 ∧ collisionDiscriminant ε p.fst p.snd = 0}) ?_
    (measure_union_null hzero (volume_grazing_nonzeroVelocity_eq_zero hε))
  intro p hp
  by_cases hz : p.snd = 0
  · exact Or.inl hz
  · exact Or.inr ⟨hz, hp⟩

/-- Free trajectories at distance exactly the nonzero radius at one fixed time form a null set
for product phase volume. -/
theorem volume_freeContact_atTime_eq_zero {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    volume {p : E × E | ‖p.fst + s • p.snd‖ = ε} = 0 := by
  let L : (E × E) →L[ℝ] E := fst ℝ E E + s • snd ℝ E E
  have hL : Function.Surjective L := fun x ↦ ⟨(x, 0), by simp [L]⟩
  have h := volume_preimage_eq_zero_of_surjective L hL
    (Measure.addHaar_sphere_of_ne_zero (volume : Measure E) 0 hε)
  have he : {p : E × E | ‖p.fst + s • p.snd‖ = ε} = L ⁻¹' Metric.sphere (0 : E) ε := by
    ext p
    simp [L]
  rw [he]
  exact h

end TauCeti.HardSphere
