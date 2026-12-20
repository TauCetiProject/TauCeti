/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.Algebra.Group.AutomorphyFactor.ZPowers
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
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
  refine Subgroup.zpowers_induction (q := q)
    (P := fun g ↦ ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (J g y).val)
    hgen ?_ ?_ ?_
  · simpa [AutomorphyFactor.map_one] using
        (contMDiff_const (c := (1 : (ι → 𝕜) →L[𝕜] ι → 𝕜)))
  · exact fun {a b} ha hb ↦
      ((ha.comp (contMDiff_const_smul b)).clm_comp hb).congr fun y ↦ by
        simp [AutomorphyFactor.map_mul, ContinuousLinearMap.mul_def]
  · exact fun {a} ha ↦
      ((ha.comp (contMDiff_const_smul a⁻¹)).units_inv_pi).congr fun y ↦ by
        have h := J.map_inv_smul a (a⁻¹ • y)
        simp only [smul_inv_smul] at h
        exact congrArg Units.val h

/-- The cyclic automorphy factor `ofZPowers hq B` is `C^n` whenever `B` is `C^n`. -/
theorem contMDiff_ofZPowers [ContMDiffConstSMul IE n (Subgroup.zpowers q) E]
    (hq : ¬ IsOfFinOrder q) {ι : Type*} [Fintype ι] (B : E → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hB : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (B y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (ofZPowers hq B g y).val :=
  contMDiff_of_gen_zpowers (ofZPowers hq B) (by simpa only [ofZPowers_gen] using hB)

/-- Intertwining invertible operators also intertwines their inverses. -/
theorem _root_.ContinuousLinearMap.comp_units_inv_eq_of_comp_eq {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {u : (U →L[𝕜] U)ˣ} {v : (V →L[𝕜] V)ˣ}
    {H H' : U →L[𝕜] V} (h : H'.comp u.val = v.val.comp H) :
    H.comp u⁻¹.val = v⁻¹.val.comp H' := by
  have hu : u.val.comp u⁻¹.val = ContinuousLinearMap.id 𝕜 _ := Units.mul_inv u
  have hv : v⁻¹.val.comp v.val = ContinuousLinearMap.id 𝕜 _ := Units.inv_mul v
  rw [← ContinuousLinearMap.id_comp (H.comp _), ← hv, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc v.val, ← h, ContinuousLinearMap.comp_assoc, hu,
    ContinuousLinearMap.comp_id]

omit [TopologicalSpace E] in
/-- Equivariance of an operator family for two automorphy factors on `Subgroup.zpowers q` reduces
to checking the equation at the generator `q`. -/
theorem forall_zpowers_comp_eq_iff {r s : ℕ}
    (J : AutomorphyFactor (Subgroup.zpowers q) E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor (Subgroup.zpowers q) E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) :
    (∀ (g : Subgroup.zpowers q) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) ↔
      ∀ y : E, (H (q • y)).comp (J ⟨q, Subgroup.mem_zpowers q⟩ y).val =
        (K ⟨q, Subgroup.mem_zpowers q⟩ y).val.comp (H y) := by
  refine ⟨fun h y ↦ by simpa [Subgroup.smul_def] using h ⟨q, Subgroup.mem_zpowers q⟩ y,
    fun h g y ↦ ?_⟩
  refine Subgroup.zpowers_induction (q := q)
    (P := fun g ↦ ∀ y, (H (g • y)).comp (J g y).val = (K g y).val.comp (H y))
    (fun y ↦ by simpa [Subgroup.smul_def] using h y) ?_ ?_ ?_ g y
  · exact fun y ↦ by simp [ContinuousLinearMap.one_def]
  · exact fun {a b} ha hb y ↦ by
      simp only [mul_smul, AutomorphyFactor.map_mul, Units.val_mul, ContinuousLinearMap.mul_def]
      rw [← ContinuousLinearMap.comp_assoc, ha (b • y), ContinuousLinearMap.comp_assoc, hb y,
        ← ContinuousLinearMap.comp_assoc]
  · exact fun {a} ha y ↦ by
      have hstep := ha (a⁻¹ • y)
      simp only [smul_inv_smul] at hstep
      have hJ := J.map_inv_smul a (a⁻¹ • y)
      have hK := K.map_inv_smul a (a⁻¹ • y)
      simp only [smul_inv_smul] at hJ hK
      rw [hJ, hK]
      exact ContinuousLinearMap.comp_units_inv_eq_of_comp_eq hstep

end ZPowers

end TauCeti.AutomorphicBundles.AutomorphyFactor
