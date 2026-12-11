/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Time
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.MeasureTheory.Measure.Haar.Submersion
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Null exceptional sets for the Euclidean two-body map

The reduced collision discriminant has nonzero differential at a grazing state with
nonzero velocity and nonzero radius. At the tangent contact point, a displacement
variation along the contact point leaves the radial inner product unchanged and changes
the squared displacement. Thus grazing states are null by the Haar submersion theorem.

Free contact at a prescribed time is also null, since the free displacement map is a
surjective continuous linear map and the contact sphere is Haar-null. In positive dimension the
same holds for the relative positions on any sphere, including the radius `0`.
-/

public section

open MeasureTheory Measure Set Filter ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti.HardSphere

section Grazing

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

private theorem surjective_fderiv_collisionDiscriminant_of_grazing {ε : ℝ} (hε : ε ≠ 0)
    {p : E × E} (hu : p.snd ≠ 0) (hD : collisionDiscriminant ε p.fst p.snd = 0) :
    Function.Surjective (fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p) := by
  let t := collisionTime ε p.fst p.snd
  let q := p.fst + t • p.snd
  have hqu : inner ℝ q p.snd = 0 := by
    dsimp only [q, t]
    rw [← collisionPoint_def, inner_collisionPoint_velocity ε p.fst hu, hD, Real.sqrt_zero,
      neg_zero]
  have hn : ‖q‖ ^ 2 = ε ^ 2 := by
    have h : ‖p.snd‖ ^ 2 * (‖q‖ ^ 2 - ε ^ 2) =
        inner ℝ q p.snd ^ 2 - collisionDiscriminant ε p.fst p.snd :=
      norm_sq_sub_radius_sq_mul_velocity_sq ε p.fst p.snd t
    rw [hqu, hD, zero_pow two_ne_zero, sub_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)))
  have ha : p.fst = q - t • p.snd := (add_sub_cancel_right _ _).symm
  have haq : inner ℝ p.fst q = ε ^ 2 := by
    rw [ha, inner_sub_left, real_inner_smul_left, real_inner_comm q p.snd, hqu, mul_zero,
      sub_zero, real_inner_self_eq_norm_sq, hn]
  let f := fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p
  have hf : f (q, 0) ≠ 0 := by
    dsimp only [f]
    rw [fderiv_collisionDiscriminant_apply_fst, hqu, haq, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hε)))
  exact LinearMap.surjective_iff_ne_zero (f := f.toLinearMap) |>.mpr fun h ↦
    hf (by rw [← ContinuousLinearMap.coe_coe, h, LinearMap.zero_apply])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (E × E)) [μ.IsAddHaarMeasure]

/-- Grazing states with nonzero relative velocity are null for every additive Haar measure on
phase space at nonzero collision radius. This version also covers zero-dimensional position
spaces. -/
theorem addHaar_grazing_nonzeroVelocity_eq_zero {ε : ℝ} (hε : ε ≠ 0) :
    μ {p : E × E | p.snd ≠ 0 ∧ collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  let D (z : E × E) := collisionDiscriminant ε z.fst z.snd
  have hs : volume ({0} : Set ℝ) = 0 := measure_singleton _
  have h := TauCeti.addHaar_preimage_inter_eq_zero_of_surjective_fderiv
    μ (A := {p : E × E | p.snd ≠ 0 ∧ D p = 0}) (θ := D)
    (fun _ _ ↦ (contDiff_collisionDiscriminant ε).contDiffAt)
    (fun _ hp ↦ surjective_fderiv_collisionDiscriminant_of_grazing hε hp.left hp.right) hs
  have he : D ⁻¹' ({0} : Set ℝ) ∩ {p | p.snd ≠ 0 ∧ D p = 0} =
      {p | p.snd ≠ 0 ∧ D p = 0} :=
    inter_eq_right.mpr (fun _ hp ↦ hp.right)
  rw [he] at h
  exact h

/-- The zero-discriminant set is null for every additive Haar measure on phase space in
positive dimension at nonzero collision radius. -/
theorem addHaar_grazing_eq_zero [Nontrivial E] {ε : ℝ} (hε : ε ≠ 0) :
    μ {p : E × E | collisionDiscriminant ε p.fst p.snd = 0} = 0 := by
  have hzero : μ {p : E × E | p.snd ≠ 0}ᶜ = 0 := by
    rw [compl_ofPred]
    simp only [not_not]
    exact ((LinearMap.snd ℝ E E).quasiMeasurePreserving_of_surjective LinearMap.snd_surjective
      μ addHaar).preimage_null (measure_singleton (0 : E))
  rw [← measure_inter_conull hzero]
  refine measure_mono_null ?_ (addHaar_grazing_nonzeroVelocity_eq_zero μ hε)
  exact fun _ hp ↦ ⟨hp.2, hp.1⟩

end Grazing

section FixedTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure (E × E)) [μ.IsAddHaarMeasure]

/-- Free trajectories at distance exactly the nonzero radius at one fixed time form a null set
for every additive Haar measure on phase space. -/
theorem addHaar_freeContact_atTime_eq_zero {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    μ {p : E × E | ‖p.fst + s • p.snd‖ = ε} = 0 := by
  let L : (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ E).coprod (s • ContinuousLinearMap.id ℝ E)
  have hL : Function.Surjective L := fun x ↦ ⟨(x, 0), by simp [L]⟩
  have h := (L.toLinearMap.quasiMeasurePreserving_of_surjective hL μ addHaar).preimage_null
    (Measure.addHaar_sphere_of_ne_zero (addHaar : Measure E) 0 hε)
  have he : {p : E × E | ‖p.fst + s • p.snd‖ = ε} = L ⁻¹' Metric.sphere (0 : E) ε := by
    ext p
    simp [L]
  rw [he]
  exact h

/-- In positive dimension, the relative positions at distance exactly `ε` form a null set for
every additive Haar measure on phase space. Unlike `addHaar_freeContact_atTime_eq_zero` at time
`0`, this includes the radius `ε = 0`. -/
theorem addHaar_norm_fst_eq_eq_zero [Nontrivial E] (ε : ℝ) :
    μ {p : E × E | ‖p.fst‖ = ε} = 0 := by
  have h := ((LinearMap.fst ℝ E E).quasiMeasurePreserving_of_surjective LinearMap.fst_surjective
    μ addHaar).preimage_null (addHaar_sphere (addHaar : Measure E) 0 ε)
  convert h using 2
  ext p
  simp

end FixedTime

end TauCeti.HardSphere
