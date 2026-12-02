/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hamilton
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Separation

/-!
# The unit cosphere bundle of the line

This file works out the unit cosphere bundle `S*ℝ` of the real line with its Euclidean metric,
its two contact forms, their Reeb fields and the Reeb flow of `α_g`, in the global coordinates
`(q, p) = (q, p 1)` of `T*ℝ ≃ ℝ × ℝ` (`TauCeti.CotangentBundle.lineDiffeomorph`).

* The norm of a covector `p` of the line is `|p 1|`
  (`TauCeti.CotangentBundle.norm_snd_real`), so `S*ℝ` is the pair of lines `p = 1` and `p = -1`
  (`TauCeti.CotangentBundle.mem_cosphereBundle_real_iff`,
  `TauCeti.CotangentBundle.lineDiffeomorph_image_cosphereBundle`), and the kinetic energy is
  `p² / 2` (`TauCeti.CotangentBundle.kineticEnergy_real`).
* The contact form `α_g = λ|S*ℝ` is `p dq`, that is `dq` on the line `p = 1` and `-dq` on the line
  `p = -1` (`TauCeti.CotangentBundle.mpullback_liouvilleForm_cosphereBundle_real_apply`).
* The cogeodesic field, the Hamiltonian vector field of the kinetic energy, is `p ∂_q`
  (`TauCeti.CotangentBundle.mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real`),
  and its flow is `(q, p) ↦ (q + t p, p)`
  (`TauCeti.CotangentBundle.lineDiffeomorph_flowOf_kineticEnergy_real`): it moves `q` with
  velocity `p`.
* Hence the Reeb field of `α_g` is `∂_q` on the line `p = 1` and `-∂_q` on the line `p = -1`
  (`TauCeti.CotangentBundle.mfderiv_lineDiffeomorph_reebVectorField_cosphereBundle_real`),
  and the Reeb field of `α_b = -λ|S*ℝ` is its opposite
  (`TauCeti.CotangentBundle.mfderiv_lineDiffeomorph_reebVectorField_neg_cosphereBundle_real`).
  The Reeb flow of `α_g` is complete
  (`TauCeti.CotangentBundle.isCompleteVectorField_reebVectorField_cosphereBundle_real`) and moves
  each point of `S*ℝ` along its line with velocity `p = ±1`
  (`TauCeti.CotangentBundle.lineDiffeomorph_coe_flowOf_reebVectorField_cosphereBundle_real`).

The Reeb statements specialize the identification of the Reeb field of `λ|S*M` with the cogeodesic
field (`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_cosphereBundle`). The Reeb flow is
found by lifting the explicit cogeodesic trajectories, which stay in `S*ℝ`, through the smooth
embedding of `S*ℝ` into `T*ℝ` (`IsMIntegralCurve.of_comp_of_injective_mfderiv`).

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (the unit cotangent bundle and the geodesic flow).
-/

public section

noncomputable section

open Bundle Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle

/-! ### Covectors of the line -/

/-- A covector `p` of the line is multiplication by `p 1`. -/
theorem snd_apply_real (z : CotangentBundle 𝓘(ℝ) ℝ) (v : TangentSpace 𝓘(ℝ) z.proj) :
    z.snd v = NormedSpace.fromTangentSpace _ v * z.snd (1 : ℝ) := by
  -- Read in `ℝ` through `NormedSpace.fromTangentSpace`, the tangent vector `v` is `v • 1`.
  have hv : NormedSpace.fromTangentSpace _ v • (NormedSpace.fromTangentSpace z.proj).symm 1 = v :=
    (NormedSpace.fromTangentSpace z.proj).injective (by simp)
  have h := z.snd.map_smul (NormedSpace.fromTangentSpace _ v)
    ((NormedSpace.fromTangentSpace z.proj).symm 1)
  rw [hv] at h
  rw [h, smul_eq_mul]
  -- The statement evaluates `z.snd` at `1 : ℝ`, which is the tangent vector
  -- `(NormedSpace.fromTangentSpace z.proj).symm 1` by definition.
  rfl

/-- For the Euclidean metric of the line, the norm of a covector `p` is `|p 1|`. -/
@[simp]
theorem norm_snd_real (z : CotangentBundle 𝓘(ℝ) ℝ) : ‖z.snd‖ = |z.snd (1 : ℝ)| := by
  -- For the Euclidean metric of the line, a tangent vector `v` has norm `|v|`.
  have hv (v : TangentSpace 𝓘(ℝ) z.proj) : ‖v‖ = |NormedSpace.fromTangentSpace _ v| :=
    norm_tangentSpace_vectorSpace.trans (Real.norm_eq_abs _)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_) ?_
  · rw [hv, snd_apply_real, Real.norm_eq_abs, abs_mul, mul_comm]
  · have h := z.snd.le_opNorm 1
    have h1 : NormedSpace.fromTangentSpace z.proj (1 : TangentSpace 𝓘(ℝ) z.proj) = 1 :=
      NormedSpace.fromTangentSpace_apply _ _
    rwa [hv, h1, abs_one, mul_one, Real.norm_eq_abs] at h

/-- **The unit cosphere bundle of the line.** A covector `p` of the line has norm one exactly when
`p 1 = 1` or `p 1 = -1`. -/
theorem mem_cosphereBundle_real_iff {z : CotangentBundle 𝓘(ℝ) ℝ} :
    z ∈ cosphereBundle 𝓘(ℝ) ℝ ↔ z.snd (1 : ℝ) = 1 ∨ z.snd (1 : ℝ) = -1 := by
  rw [mem_cosphereBundle, norm_snd_real, abs_eq zero_le_one]

/-- In the coordinates `(q, p 1)` of `T*ℝ ≃ ℝ × ℝ`, a covector of the line lies in `S*ℝ` exactly
when its `p` coordinate is `1` or `-1`. -/
private theorem mem_cosphereBundle_real_iff_lineDiffeomorph {z : CotangentBundle 𝓘(ℝ) ℝ} :
    z ∈ cosphereBundle 𝓘(ℝ) ℝ ↔ (lineDiffeomorph ℝ z).2 ∈ ({1, -1} : Set ℝ) := by
  rw [mem_cosphereBundle_real_iff, lineDiffeomorph_apply, mem_insert_iff, mem_singleton_iff]

/-- **The unit cosphere bundle of the line is two lines.** In the coordinates `(q, p 1)` of
`T*ℝ ≃ ℝ × ℝ`, the unit cosphere bundle is the union of the lines `p = 1` and `p = -1`. -/
theorem lineDiffeomorph_image_cosphereBundle :
    lineDiffeomorph ℝ '' cosphereBundle 𝓘(ℝ) ℝ = univ ×ˢ {1, -1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_univ _, mem_cosphereBundle_real_iff_lineDiffeomorph.1 hz⟩
  · rintro ⟨-, hp⟩
    refine ⟨(lineDiffeomorph ℝ).symm w, ?_, (lineDiffeomorph ℝ).apply_symm_apply w⟩
    rwa [mem_cosphereBundle_real_iff_lineDiffeomorph, Diffeomorph.apply_symm_apply]

/-- The kinetic energy of a covector `p` of the line is `(p 1)² / 2`. -/
theorem kineticEnergy_real (z : CotangentBundle 𝓘(ℝ) ℝ) :
    kineticEnergy 𝓘(ℝ) ℝ z = z.snd (1 : ℝ) ^ 2 / 2 := by
  rw [kineticEnergy_apply, norm_snd_real, sq_abs]

/-! ### The cogeodesic flow -/

/-- **The cogeodesic field of the line is `p ∂_q`.** In the coordinates `(q, p 1)`, the
Hamiltonian vector field of the kinetic energy is `(p 1, 0)`. -/
theorem mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real
    (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z
        ((symplecticForm 𝓘(ℝ) ℝ).hamiltonianVectorField (kineticEnergy 𝓘(ℝ) ℝ) z) =
      (z.snd (1 : ℝ), 0) := by
  have hK : kineticEnergy 𝓘(ℝ) ℝ =
      fun z : CotangentBundle 𝓘(ℝ) ℝ ↦ z.snd (1 : ℝ) ^ 2 / (2 * 1) + (fun _ : ℝ ↦ (0 : ℝ)) z.proj :=
    funext fun w ↦ by rw [kineticEnergy_real, mul_one, add_zero]
  rw [hK, mfderiv_lineDiffeomorph_symplecticForm_hamiltonianVectorField_sq_div_add
    (differentiableAt_const _), div_one, deriv_const, neg_zero]

/-- `lineDiffeomorph` carries the cogeodesic field of the line to the field `(q, p) ↦ (p, 0)` of
the plane. -/
private theorem mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real_eq_snd
    (z : CotangentBundle 𝓘(ℝ) ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z
        ((symplecticForm 𝓘(ℝ) ℝ).hamiltonianVectorField (kineticEnergy 𝓘(ℝ) ℝ) z) =
      (fun y : ℝ × ℝ ↦ ((y.2, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y)) (lineDiffeomorph ℝ z) := by
  rw [mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real, lineDiffeomorph_apply]

/-- The straight line `t ↦ (q + t p, p)` is an integral curve of the field `(q, p) ↦ (p, 0)` of
the plane. -/
private theorem isMIntegralCurve_add_mul_prodMk (q p : ℝ) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ)) (fun t : ℝ ↦ (q + t * p, p))
      (fun y : ℝ × ℝ ↦ ((y.2, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y)) := by
  refine isMIntegralCurve_iff_isMIntegralCurveOn.2
    (isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦ ?_)
  have h : HasDerivAt (fun t : ℝ ↦ (q + t * p, p)) (p, 0) t :=
    (((hasDerivAt_id t).mul_const p).const_add q).prodMk (hasDerivAt_const t p) |>.congr_deriv
      (by simp)
  exact h.hasDerivWithinAt

/-- **The cogeodesic trajectories of the line.** The curve which reads `t ↦ (q + t p, p)` in the
coordinates `(q, p 1)` is an integral curve of the Hamiltonian vector field of the kinetic
energy. -/
theorem isMIntegralCurve_hamiltonianVectorField_kineticEnergy_real (z : CotangentBundle 𝓘(ℝ) ℝ) :
    IsMIntegralCurve
      (fun t ↦ (lineDiffeomorph ℝ).symm (z.proj + t * z.snd (1 : ℝ), z.snd (1 : ℝ)))
      ((symplecticForm 𝓘(ℝ) ℝ).hamiltonianVectorField (kineticEnergy 𝓘(ℝ) ℝ)) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn,
    ← (lineDiffeomorph ℝ).isMIntegralCurveOn_comp_iff (by simp)
      (Y := fun y : ℝ × ℝ ↦ ((y.2, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y))
      mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real_eq_snd]
  have h := isMIntegralCurve_iff_isMIntegralCurveOn.1
    (isMIntegralCurve_add_mul_prodMk z.proj (z.snd (1 : ℝ)))
  simpa only [Function.comp_def, Diffeomorph.apply_symm_apply] using h

/-- **The cogeodesic flow of the line moves `q` with velocity `p`.** In the coordinates
`(q, p 1)`, the Hamiltonian flow of the kinetic energy is `(q, p) ↦ (q + t p, p)`. -/
theorem lineDiffeomorph_flowOf_kineticEnergy_real (t : ℝ) (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ
        (flowOf ((symplecticForm 𝓘(ℝ) ℝ).hamiltonianVectorField (kineticEnergy 𝓘(ℝ) ℝ)) t z) =
      (z.proj + t * z.snd (1 : ℝ), z.snd (1 : ℝ)) := by
  have hY : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun y : ℝ × ℝ ↦ (⟨y, ((y.2, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id
      (contDiff_snd.prodMk contDiff_const).contMDiff
  rw [(lineDiffeomorph ℝ).apply_flowOf (by simp) hY
    mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real_eq_snd t z]
  simpa using flowOf_eq_of_isMIntegralCurve hY (isMIntegralCurve_add_mul_prodMk z.proj
    (z.snd (1 : ℝ))) t

/-! ### The contact forms and Reeb flows of the cosphere bundle -/

/-- **The contact form `λ|S*ℝ` is `p dq`.** Restricted to the unit cosphere bundle of the line,
the Liouville form is `p 1` times the differential of the base point: it is `dq` on the line
`p = 1` and `-dq` on the line `p = -1`. -/
theorem mpullback_liouvilleForm_cosphereBundle_real_apply (z : cosphereBundle 𝓘(ℝ) ℝ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ) z) :
    (SmoothForm.mpullback (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
      (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
      (liouvilleForm 𝓘(ℝ) ℝ)).val z v =
      z.val.snd (1 : ℝ) * mvfderiv 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ)
        (fun w : cosphereBundle 𝓘(ℝ) ℝ ↦ w.val.proj) z (v 0) := by
  rw [SmoothForm.coe_mpullback, mpullback_liouvilleForm_apply_of_proj_comp_eq
    (g := fun w : cosphereBundle 𝓘(ℝ) ℝ ↦ w.val.proj) (fun _ ↦ rfl)
    ((isSmoothEmbedding_coe_cosphereBundle.contMDiff z).mdifferentiableAt (by simp)),
    snd_apply_real, mvfderiv_apply_eq_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The tangent spaces of `ℝ` are `ℝ` itself.
  exact mul_comm _ _

/-- **The Reeb field of `λ|S*ℝ` is `p ∂_q`.** In the coordinates `(q, p 1)`, the Reeb vector field
of the contact form `λ|S*ℝ` is `(p 1, 0)`: it is `∂_q` on the line `p = 1` and `-∂_q` on the line
`p = -1`. -/
theorem mfderiv_lineDiffeomorph_reebVectorField_cosphereBundle_real
    (z : cosphereBundle 𝓘(ℝ) ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
          (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ) z
          ((SmoothForm.mpullback (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
            (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
            (liouvilleForm 𝓘(ℝ) ℝ)).reebVectorField z)) =
      (z.val.snd (1 : ℝ), 0) := by
  rw [mfderiv_coe_reebVectorField_cosphereBundle,
    mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real]

/-- **The Reeb field of `-λ|S*ℝ` is `-p ∂_q`.** In the coordinates `(q, p 1)`, the Reeb vector
field of the contact form `-λ|S*ℝ` is `(-p 1, 0)`. -/
theorem mfderiv_lineDiffeomorph_reebVectorField_neg_cosphereBundle_real
    (z : cosphereBundle 𝓘(ℝ) ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) z
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
          (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ) z
          ((SmoothForm.mpullback (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
            (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
            (-liouvilleForm 𝓘(ℝ) ℝ)).reebVectorField z)) =
      (-z.val.snd (1 : ℝ), 0) := by
  rw [mfderiv_coe_reebVectorField_neg_cosphereBundle, map_neg,
    mfderiv_lineDiffeomorph_hamiltonianVectorField_kineticEnergy_real]
  -- The tangent spaces of `ℝ × ℝ` are `ℝ × ℝ` itself, with the same negation.
  exact (Prod.neg_mk _ _).trans (congrArg _ neg_zero)

/-- The cogeodesic trajectory through a point of `S*ℝ` stays in `S*ℝ` and is a Reeb trajectory of
`λ|S*ℝ` there. -/
private theorem exists_isMIntegralCurve_reebVectorField_cosphereBundle_real
    (z : cosphereBundle 𝓘(ℝ) ℝ) :
    ∃ γ : ℝ → cosphereBundle 𝓘(ℝ) ℝ, γ 0 = z ∧
      IsMIntegralCurve γ ((SmoothForm.mpullback
        (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
        (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
        (liouvilleForm 𝓘(ℝ) ℝ)).reebVectorField) ∧
      ∀ t, lineDiffeomorph ℝ (γ t).val =
        (z.val.proj + t * z.val.snd (1 : ℝ), z.val.snd (1 : ℝ)) := by
  set δ := fun t ↦ (lineDiffeomorph ℝ).symm (z.val.proj + t * z.val.snd (1 : ℝ), z.val.snd (1 : ℝ))
  have hδ (t : ℝ) :
      lineDiffeomorph ℝ (δ t) = (z.val.proj + t * z.val.snd (1 : ℝ), z.val.snd (1 : ℝ)) :=
    (lineDiffeomorph ℝ).apply_symm_apply _
  have hmem (t : ℝ) : δ t ∈ cosphereBundle 𝓘(ℝ) ℝ := by
    have hz := mem_cosphereBundle_real_iff_lineDiffeomorph.1 z.property
    rw [lineDiffeomorph_apply] at hz
    -- The `p` coordinate of `(q + t p, p)` is the `p` coordinate of `z`.
    rwa [mem_cosphereBundle_real_iff_lineDiffeomorph, hδ]
  set γ : ℝ → cosphereBundle 𝓘(ℝ) ℝ := fun t ↦ ⟨δ t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ) ∞ γ := by
    rw [isSmoothEmbedding_coe_cosphereBundle.contMDiff_iff_comp]
    exact (lineDiffeomorph ℝ).symm.contMDiff.comp
      ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const).contMDiff
  refine ⟨γ, Subtype.ext ((lineDiffeomorph ℝ).injective (by simp [γ, hδ])), ?_, hδ⟩
  exact IsMIntegralCurve.of_comp_of_injective_mfderiv (hγ.mdifferentiable (by simp))
    (fun _ ↦ isSmoothEmbedding_coe_cosphereBundle.isImmersion.mfderiv_injective (by simp) _)
    (fun _ ↦ mfderiv_coe_reebVectorField_cosphereBundle _)
    (isMIntegralCurve_hamiltonianVectorField_kineticEnergy_real z.val)

/-- **The Reeb flow of `λ|S*ℝ` is complete.** -/
theorem isCompleteVectorField_reebVectorField_cosphereBundle_real :
    IsCompleteVectorField ((SmoothForm.mpullback
      (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
      (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
      (liouvilleForm 𝓘(ℝ) ℝ)).reebVectorField) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦
    let ⟨γ, h0, hγ, _⟩ := exists_isMIntegralCurve_reebVectorField_cosphereBundle_real z
    ⟨γ, h0, hγ⟩

/-- **The Reeb flow of `λ|S*ℝ` is the cogeodesic flow.** In the coordinates `(q, p 1)`, the Reeb
flow of the contact form `λ|S*ℝ` moves a point `(q, p)` of the unit cosphere bundle, where
`p = ±1`, to `(q + t p, p)`. -/
theorem lineDiffeomorph_coe_flowOf_reebVectorField_cosphereBundle_real (t : ℝ)
    (z : cosphereBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (flowOf ((SmoothForm.mpullback
      (Subtype.val : cosphereBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) ℝ)
      (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
      (liouvilleForm 𝓘(ℝ) ℝ)).reebVectorField) t z).val =
      (z.val.proj + t * z.val.snd (1 : ℝ), z.val.snd (1 : ℝ)) := by
  obtain ⟨γ, h0, hγ, hγt⟩ := exists_isMIntegralCurve_reebVectorField_cosphereBundle_real z
  have h := flowOf_eq_of_isMIntegralCurve
    (isContactForm_mpullback_liouvilleForm_cosphereBundle.contMDiff_reebVectorField.of_le
      (by simp)) hγ t
  rw [h0] at h
  rw [h]
  exact hγt t

end TauCeti.CotangentBundle
