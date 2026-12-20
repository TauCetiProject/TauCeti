/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.ZPowers
public import TauCeti.Algebra.Group.AutomorphyFactor.Operator
import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords
import TauCeti.Geometry.Manifold.ContMDiff.Kronecker
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Regularity of changes of frame and cyclic automorphy factors

Changing frame preserves the regularity of an automorphy factor on a smooth group action. On a
cyclic subgroup `Subgroup.zpowers q`, regularity reduces to checking the generator `q`.
The tensor, dual and determinant operations preserve regularity.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE} {E G : Type*} [TopologicalSpace E] [ChartedSpace HE E]

/-- The product obtained by changing frame along a smooth base map is smooth. -/
theorem contMDiff_changeFrame_comp {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    {f : E → E} (hf : ContMDiff IE IE n f)
    {B u : E → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ}
    (hB : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (B y).val)
    (hu : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (u y).val) :
    ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n
      (fun y ↦ (u (f y) * B y * (u y)⁻¹).val) := by
  simpa only [Units.val_mul, ContinuousLinearMap.mul_def, Function.comp_apply] using
    ((hu.comp hf).clm_comp hB).clm_comp hu.units_inv_pi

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
  by
    simpa only [changeFrame_apply] using
      contMDiff_changeFrame_comp (contMDiff_const_smul g) (hJ g) hu

/-- Taking tensor products preserves componentwise `C^n` regularity. -/
theorem contMDiff_tensor {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin (r * s) → 𝕜) →L[𝕜] Fin (r * s) → 𝕜) n
      fun y ↦ (J.tensor K g y).val :=
  fun g ↦ by simpa only [tensor_val] using (hJ g).clm_kronecker (hK g)

/-- Taking duals preserves componentwise `C^n` regularity. -/
theorem contMDiff_dual [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J.dual g y).val := fun g ↦
  ((ContinuousLinearMap.piTransposeL 𝕜 (Fin r) (Fin r)).contMDiff.comp (hJ g).units_inv_pi).congr
    fun _ ↦ by simp only [Function.comp_apply, ContinuousLinearMap.piTransposeL_apply, dual_val]

/-- Taking determinants preserves componentwise `C^n` regularity. -/
theorem contMDiff_det {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜) n fun y ↦ (J.det g y).val :=
  fun g ↦ by
    -- Read the determinant by applying the top exterior power to 1 at its sole coordinate.
    let i : Fin (r.choose r) := ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
    have hpower := ContinuousLinearMap.contDiff_exteriorPowerCoords (𝕜 := 𝕜) r r r (k := n)
    have hvec := (hpower.contMDiff.comp (hJ g)).clm_apply
      (contMDiff_const (c := (fun _ : Fin (r.choose r) ↦ (1 : 𝕜))))
    have hdet : ContMDiff IE 𝓘(𝕜) n
        (fun y ↦ LinearMap.det ((J g y).val : (Fin r → 𝕜) →ₗ[𝕜] Fin r → 𝕜)) := by
      refine ((ContinuousLinearMap.proj i : (Fin (r.choose r) → 𝕜) →L[𝕜] 𝕜).contMDiff.comp
        hvec).congr fun y ↦ ?_
      simp only [Function.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.exteriorPowerCoords_self, ContinuousLinearMap.det, _root_.smul_apply,
        ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact (hdet.smul (contMDiff_const (c := ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)))).congr
      (det_val J g)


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
    (motive := fun g ↦ ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (J g y).val)
    hgen ?_ ?_ ?_
  · simpa [AutomorphyFactor.map_one] using
        (contMDiff_const (c := (1 : (ι → 𝕜) →L[𝕜] ι → 𝕜)))
  · exact fun {a b} ha hb ↦
      ((ha.comp (contMDiff_const_smul b)).clm_comp hb).congr fun y ↦ by
        simp [AutomorphyFactor.map_mul, ContinuousLinearMap.mul_def]
  · exact fun {a} ha ↦
      ((ha.comp (contMDiff_const_smul a⁻¹)).units_inv_pi).congr fun y ↦ by
        exact congrArg Units.val (J.map_inv a y)

/-- The cyclic automorphy factor `ofZPowers hq B` is `C^n` whenever `B` is `C^n`. -/
theorem contMDiff_ofZPowers [ContMDiffConstSMul IE n (Subgroup.zpowers q) E]
    (hq : ¬ IsOfFinOrder q) {ι : Type*} [Fintype ι] (B : E → ((ι → 𝕜) →L[𝕜] ι → 𝕜)ˣ)
    (hB : ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (B y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (ι → 𝕜) →L[𝕜] ι → 𝕜) n fun y ↦ (ofZPowers hq B g y).val :=
  contMDiff_of_gen_zpowers (ofZPowers hq B) (by simpa only [ofZPowers_gen] using hB)

end ZPowers

end TauCeti.AutomorphicBundles.AutomorphyFactor
