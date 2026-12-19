/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.Algebra.Group.AutomorphyFactor.ZPowers
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Regularity of changes of frame and cyclic automorphy factors

Changing frame preserves the regularity of an automorphy factor on a smooth group action. On a
cyclic subgroup `Subgroup.zpowers q`, regularity of an automorphy factor and equivariance of an
operator family both reduce to checking the generator `q`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE} {E G : Type*} [TopologicalSpace E] [ChartedSpace HE E]

section Monoid

variable [Monoid G] [MulAction G E] {n : ℕ∞ω}

/-- If the factor `J` and the invertible frame `u` are `C^n`, then each component of
`J.changeFrame u` is `C^n`. -/
theorem contMDiff_changeFrame [ContMDiffConstSMul IE n G E]
    {ι : Type*} [Fintype ι] (J : AutomorphyFactor G E ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (u y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n
      fun y ↦ (J.changeFrame u g y).val := fun g ↦
  (((hu.comp (contMDiff_const_smul g)).clm_comp (hJ g)).clm_comp hu.units_inv_pi).congr
    fun y ↦ by simp [AutomorphyFactor.changeFrame_apply, ContinuousLinearMap.mul_def]

end Monoid

section ZPowers

variable [Group G] [MulAction G E] {n : ℕ∞ω} {q : G}

/-- An automorphy factor on `Subgroup.zpowers q` is `C^n` whenever its value at the generator `q`
is `C^n`. -/
theorem contMDiff_of_gen_zpowers [ContMDiffConstSMul IE n (Subgroup.zpowers q) E]
    {ι : Type*} [Fintype ι]
    (J : AutomorphyFactor (Subgroup.zpowers q) E ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hgen : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n
      fun y ↦ (J ⟨q, Subgroup.mem_zpowers q⟩ y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (J g y).val := by
  let S : Subgroup (Subgroup.zpowers q) :=
    { carrier := {g | ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (J g y).val}
      one_mem' := by
        simpa [AutomorphyFactor.map_one] using
          (contMDiff_const (c := (1 : (ι → 𝕜) →L[𝕜] ι → 𝕜)))
      mul_mem' := fun {a b} ha hb ↦
        ((ha.comp (contMDiff_const_smul b)).clm_comp hb).congr fun y ↦ by
          simp [AutomorphyFactor.map_mul, ContinuousLinearMap.mul_def]
      inv_mem' := fun {a} ha ↦
        ((ha.comp (contMDiff_const_smul a⁻¹)).units_inv_pi).congr fun y ↦ by
          have h := J.map_inv_smul a (a⁻¹ • y)
          simp only [smul_inv_smul] at h
          exact congrArg Units.val h }
  intro g
  exact (S.eq_top_of_zpowers_gen_mem hgen).ge (Subgroup.mem_top g)

/-- The cyclic automorphy factor `ofZPowers hq B` is `C^n` whenever `B` is `C^n`. -/
theorem contMDiff_ofZPowers [ContMDiffConstSMul IE n (Subgroup.zpowers q) E]
    (hq : ¬ IsOfFinOrder q) {ι : Type*} [Fintype ι] (B : E → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hB : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (B y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (ofZPowers hq B g y).val :=
  contMDiff_of_gen_zpowers (ofZPowers hq B) (by simpa only [ofZPowers_gen] using hB)

end ZPowers

end TauCeti.AutomorphicBundles.AutomorphyFactor
