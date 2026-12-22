/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yangyang Li, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The positive-radius parametrization of a cone

This file constructs the open radial domain `radiusDomain`, its logarithmic coordinate
`radiusLogDiffeomorph`, its unit coordinate vector
`radialVector`, and the cone parametrization `(r, x) ↦ r • f x`, with smoothness and
differential formulas. The map `radialChange` reparametrizes the positive radial domain by a
real function with positive values there. For a link of locally constant unit length, the cone
differential pairs the radial and link components orthogonally. These formulas apply to the
regular part of a cone over
an immersion.
For the unit sphere inclusion, the parametrization is injective, the norm of the parametrized
point is its radius, and the image is the punctured space.
The intrinsic metric is constructed separately in `TauCeti.Geometry.Manifold.Riemannian.Cone`.

Adapted from Yangyang Li's formalization, ported by Riccardo Brasca.
-/

public noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff InnerProductSpace TauCeti Topology

namespace TauCeti.Manifold.Cone

/-- The open positive-radius parameter domain. -/
def radiusDomain : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- Membership in the radial domain is positivity. -/
@[simp]
theorem mem_radiusDomain {r : ℝ} : r ∈ radiusDomain ↔ 0 < r :=
  (Iff.rfl)

/-- The radial domain consists of positive real numbers. -/
@[simp]
theorem coe_radiusDomain : (radiusDomain : Set ℝ) = Ioi 0 :=
  (rfl)

/-- Every radius in the regular cone domain is positive. -/
theorem coe_radiusDomain_pos (r : radiusDomain) : 0 < (r : ℝ) :=
  r.property

/-- The logarithm identifies the positive radial domain with the real line. -/
def radiusLogDiffeomorph : radiusDomain ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := (Equiv.subtypeEquivRight (fun _ ↦ mem_radiusDomain)).trans
    Real.expOrderIso.symm.toEquiv
  contMDiff_toFun := by
    have hlog : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : radiusDomain ↦ Real.log (r : ℝ)) :=
      fun r ↦ contMDiffAt_subtype_iff.mpr
        ((Real.contDiffAt_log.mpr (coe_radiusDomain_pos r).ne').contMDiffAt)
    exact hlog.congr fun r ↦ (Real.log_of_pos (coe_radiusDomain_pos r)).symm
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff radiusDomain _).1
    Real.contDiff_exp.contMDiff

/-- The logarithmic radial coordinate is the logarithm of the radius. -/
@[simp]
theorem radiusLogDiffeomorph_apply (r : radiusDomain) :
    radiusLogDiffeomorph r = Real.log (r : ℝ) :=
  (Real.log_of_pos (coe_radiusDomain_pos r)).symm

/-- The inverse logarithmic radial coordinate is the exponential. -/
@[simp]
theorem coe_radiusLogDiffeomorph_symm_apply (t : ℝ) :
    (radiusLogDiffeomorph.symm t : ℝ) = Real.exp t :=
  Real.coe_expOrderIso_apply t

/-- Restrict a real function that preserves positivity to the positive radial domain. -/
def radialChange (g : ℝ → ℝ) (hg : ∀ s > 0, 0 < g s) (s : radiusDomain) :
    radiusDomain :=
  ⟨g s, mem_radiusDomain.mpr (hg s (coe_radiusDomain_pos s))⟩

/-- The ambient coordinate of a changed radius is the value of the real function. -/
@[simp]
theorem coe_radialChange {g : ℝ → ℝ} (hg : ∀ s > 0, 0 < g s) (s : radiusDomain) :
    (radialChange g hg s : ℝ) = g s :=
  (rfl)

/-- Restricting a real function to the radial domain preserves its regularity. -/
theorem contMDiffAt_radialChange {g : ℝ → ℝ} {k : ℕ∞ω} (hg : ∀ s > 0, 0 < g s)
    (s : radiusDomain) (hs : ContDiffAt ℝ k g s) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) k (radialChange g hg) s :=
  (TauCeti.ContMDiffAt.subtypeVal_comp_iff radiusDomain _ s).mp
    (hs.contMDiffAt.comp s (contMDiff_subtypeVal s))

/-- The differential of a radial change multiplies by the scalar derivative. -/
theorem mfderiv_radialChange_apply {g : ℝ → ℝ} (hg : ∀ s > 0, 0 < g s)
    (s : radiusDomain) (v : TangentSpace 𝓘(ℝ) s) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (radialChange g hg) s v = deriv g s • v := by
  rw [mfderiv_apply_of_subtype_val_comp_eq (A := g) rfl v, mfderiv_eq_fderiv]
  -- The tangent space to the open real radius domain has model space ℝ.
  have h : fderiv ℝ g (s : ℝ) (show ℝ from v) = deriv g s * (show ℝ from v) :=
    fderiv_eq_deriv_mul
  exact h.trans (smul_eq_mul (deriv g s) (show ℝ from v)).symm

/-- The outward radial tangent vector with coordinate velocity one. -/
def radialVector (r : radiusDomain) : TangentSpace 𝓘(ℝ) r :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r).symm
    ((NormedSpace.fromTangentSpace (r : ℝ)).symm 1)

/-- The radial vector is the inverse image of coordinate velocity one. -/
theorem radialVector_def (r : radiusDomain) :
    radialVector r = (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r).symm
      ((NormedSpace.fromTangentSpace (r : ℝ)).symm 1) :=
  (rfl)

/-- The radial vector has coordinate velocity one. -/
@[simp high]
theorem mvfderiv_subtype_val_radialVector (r : radiusDomain) :
    mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) r (radialVector r) = 1 := by
  simp only [radialVector, mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- The radial vector field is `C^k` for every regularity order. -/
theorem contMDiff_radialVector {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent k (T% radialVector) := by
  intro r
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
  let t := trivializationAt ℝ (TangentSpace 𝓘(ℝ) : radiusDomain → Type) r
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ)) r,
    t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℝ _ r)] with s hs hst
  have hr : radialVector s = t.symmL ℝ s 1 := by
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) s).injective
    rw [radialVector, ContinuousLinearEquiv.apply_symm_apply, hs]
    simp only [TangentBundle.symmL_model_space]
    -- The model-space tangent equivalence and the identity linear map both act as identity.
    rfl
  rw [hr, ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hst]
  exact t.continuousLinearMapAt_symmL hst 1

/-- The positive-radius cone parametrization of a vector-valued map. -/
def parametrization {M F : Type*} [SMul ℝ F] (f : M → F) (p : radiusDomain × M) : F :=
  (p.1 : ℝ) • f p.2

/-- Evaluation of the cone parametrization. -/
theorem parametrization_def {M F : Type*} [SMul ℝ F] (f : M → F)
    (p : radiusDomain × M) :
    parametrization f p = (p.1 : ℝ) • f p.2 :=
  (rfl)

/-- The radius-one slice of a cone parametrization is its link map. -/
@[simp]
theorem parametrization_one {M F : Type*} [MulAction ℝ F] (f : M → F) (x : M) :
    parametrization f (⟨1, by simp⟩, x) = f x := by
  simp [parametrization_def]

section Sphere

open Metric (sphere)

/-- A positive radius and a unit direction are determined by their polar parametrization. -/
theorem parametrization_coe_sphere_injective {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    Function.Injective (parametrization ((↑) : sphere (0 : E) 1 → E)) := by
  intro p q h
  apply Prod.swap_injective
  apply (radiusDomain.isOpen.isOpenEmbedding_subtypeVal.smul_coe_sphere
    (E := E) coe_radiusDomain_pos).injective
  simpa only [parametrization_def, Prod.swap] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On the cone over the unit sphere, the norm of the parametrized point is its radius. -/
@[simp]
theorem norm_parametrization_coe_sphere (p : radiusDomain × sphere (0 : F) 1) :
    ‖parametrization ((↑) : sphere (0 : F) 1 → F) p‖ = (p.1 : ℝ) :=
  norm_smul_of_mem_sphere (coe_radiusDomain_pos p.1).le p.2

/-- The positive-radius cone over the unit sphere parametrizes the nonzero vectors. -/
theorem range_parametrization_coe_sphere :
    range (parametrization ((↑) : sphere (0 : F) 1 → F)) = {0}ᶜ := by
  ext x
  rw [mem_compl_singleton_iff]
  constructor
  · rintro ⟨p, rfl⟩
    apply norm_ne_zero_iff.mp
    rw [norm_parametrization_coe_sphere]
    exact (coe_radiusDomain_pos p.1).ne'
  · intro hx
    obtain ⟨r, hr, u, rfl⟩ := (eq_zero_or_exists_eq_smul_coe_sphere x).resolve_left hx
    exact ⟨(⟨r, mem_radiusDomain.mpr hr⟩, u), rfl⟩

/-- A nonzero vector has polar coordinates on the unit sphere with radius its norm. -/
theorem exists_parametrization_coe_sphere_eq {x : F} (hx : x ≠ 0) :
    ∃ p : radiusDomain × sphere (0 : F) 1,
      parametrization ((↑) : sphere (0 : F) 1 → F) p = x ∧ (p.1 : ℝ) = ‖x‖ := by
  have hx' : x ∈ range (parametrization ((↑) : sphere (0 : F) 1 → F)) := by
    rw [range_parametrization_coe_sphere]
    exact mem_compl_singleton_iff.mpr hx
  obtain ⟨p, rfl⟩ := hx'
  exact ⟨p, rfl, (norm_parametrization_coe_sphere p).symm⟩

end Sphere

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


section Differential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local smoothness of a cone parametrization follows from local smoothness of its link. -/
theorem contMDiffAt_parametrization {f : M → F} {p : radiusDomain × M} {k : ℕ∞ω}
    (hf : ContMDiffAt I 𝓘(ℝ, F) k f p.2) :
    ContMDiffAt ((𝓘(ℝ)).prod I) 𝓘(ℝ, F) k (parametrization f) p := by
  exact ((contMDiff_subtypeVal p.1).comp p contMDiffAt_fst).smul
    (hf.comp p contMDiffAt_snd)

/-- Smoothness of a cone parametrization follows from smoothness of its link. -/
theorem contMDiff_parametrization {f : M → F} {k : ℕ∞ω}
    (hf : ContMDiff I 𝓘(ℝ, F) k f) :
    ContMDiff ((𝓘(ℝ)).prod I) 𝓘(ℝ, F) k (parametrization f) := by
  exact fun p ↦ contMDiffAt_parametrization (hf p.2)

/-- Local differentiability of a cone parametrization only requires local differentiability
of its link. -/
theorem mdifferentiableAt_parametrization {f : M → F} {p : radiusDomain × M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2) :
    MDifferentiableAt ((𝓘(ℝ)).prod I) 𝓘(ℝ, F) (parametrization f) p := by
  unfold parametrization
  exact ((contMDiff_subtypeVal.comp contMDiff_fst).mdifferentiableAt one_ne_zero).smul
    (hf.comp p mdifferentiableAt_snd)

/-- Differentiability of a cone parametrization follows from differentiability of its link. -/
theorem mdifferentiable_parametrization {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) :
    MDifferentiable ((𝓘(ℝ)).prod I) 𝓘(ℝ, F) (parametrization f) := by
  exact fun p ↦ mdifferentiableAt_parametrization (hf p.2)

/-- The differential of the cone parametrization is the sum of its radial and link parts. -/
theorem mvfderiv_parametrization_apply {f : M → F} {p : radiusDomain × M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    (v : TangentSpace ((𝓘(ℝ)).prod I) p) :
    mvfderiv ((𝓘(ℝ)).prod I) (parametrization f) p v =
      (p.1 : ℝ) • mvfderiv I f p.2 (tangentSpaceProdEquiv p v).2 +
        mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1
          (tangentSpaceProdEquiv p v).1 • f p.2 := by
  have hr : MDifferentiableAt ((𝓘(ℝ)).prod I) 𝓘(ℝ)
      (fun q : radiusDomain × M ↦ (q.1 : ℝ)) p := by
    exact (contMDiff_subtypeVal.comp contMDiff_fst).mdifferentiableAt one_ne_zero
  have hF : MDifferentiableAt ((𝓘(ℝ)).prod I) 𝓘(ℝ, F)
      (fun q : radiusDomain × M ↦ f q.2) p := hf.comp p mdifferentiableAt_snd
  have h₁ := TauCeti.mvfderiv_comp_fst_apply (Subtype.val : radiusDomain → ℝ) p v
  have h₂ := TauCeti.mvfderiv_comp_snd_apply f p v
  unfold parametrization
  rw [mvfderiv_fun_smul hr hF]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁, h₂, tangentSpaceProdEquiv_apply]

/-- The differential of the cone parametrization `(r, x) ↦ r • φ x` of a curve `φ`. -/
theorem mvfderiv_parametrization_apply_of_hasDerivAt {φ : ℝ → F} {φ' : F} {p : radiusDomain × ℝ}
    (hφ : HasDerivAt φ φ' p.2) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (parametrization φ) p v =
      NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) • φ p.2 +
        ((p.1 : ℝ) * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) • φ' := by
  have h (c : ℝ) : fderiv ℝ φ p.2 c = c • φ' := by
    rw [hφ.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  -- In `e1` and `e2`, `NormedSpace.fromTangentSpace` is the identity on the model space `ℝ`.
  have e1 : mvfderiv 𝓘(ℝ) φ p.2 (tangentSpaceProdEquiv p v).2 =
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 • φ' :=
    (mvfderiv_eq_fderiv_apply _ _ _).trans (h _)
  have e2 : mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p v).1 =
      NormedSpace.fromTangentSpace (p.1 : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) :=
    (mvfderiv_subtype_val_apply _ _).trans (tangentSpaceOpenEquiv_apply _ _).symm
  rw [mvfderiv_parametrization_apply
    (mdifferentiableAt_iff_differentiableAt.mpr hφ.differentiableAt) v, e1, e2, smul_smul, add_comm]

/-- The outward radial direction maps to the link's position vector. -/
theorem mvfderiv_parametrization_radial {f : M → F} {p : radiusDomain × M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2) :
    mvfderiv ((𝓘(ℝ)).prod I) (parametrization f) p
      ((tangentSpaceProdEquiv p).symm (radialVector p.1, 0)) = f p.2 := by
  rw [mvfderiv_parametrization_apply hf, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, smul_zero, zero_add, mvfderiv_subtype_val_radialVector, one_smul]

/-- The differential in a link direction is the link differential scaled by the radius. -/
theorem mvfderiv_parametrization_link {f : M → F} {p : radiusDomain × M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2) (w : TangentSpace I p.2) :
    mvfderiv ((𝓘(ℝ)).prod I) (parametrization f) p
      ((tangentSpaceProdEquiv p).symm (0, w)) = (p.1 : ℝ) • mvfderiv I f p.2 w := by
  rw [mvfderiv_parametrization_apply hf, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, zero_smul, add_zero]

end Differential

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At a point where the link has unit length locally, the cone pullback
pairs radial components with the flat real metric and link components with
the link pullback metric multiplied by the squared radius. -/
theorem inner_mvfderiv_parametrization
    {f : M → F} {p : radiusDomain × M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    (h_unit : ∀ᶠ y in 𝓝 p.2, ‖f y‖ = 1) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    ⟪mvfderiv (𝓘(ℝ).prod I) (parametrization f) p v,
        mvfderiv (𝓘(ℝ).prod I) (parametrization f) p w⟫_ℝ =
      mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
        mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p w).1 +
      (p.1 : ℝ) ^ 2 * ⟪mvfderiv I f p.2 (tangentSpaceProdEquiv p v).2,
        mvfderiv I f p.2 (tangentSpaceProdEquiv p w).2⟫_ℝ := by
  have hz (a : TangentSpace I p.2) : ⟪f p.2, mvfderiv I f p.2 a⟫_ℝ = 0 :=
    inner_mvfderiv_eq_zero_of_eventually_norm_eq hf h_unit a
  have hz' (a : TangentSpace I p.2) : ⟪mvfderiv I f p.2 a, f p.2⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hz a)
  simp only [mvfderiv_parametrization_apply hf, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hz, hz', mul_zero, add_zero, zero_add,
    real_inner_self_eq_norm_sq, h_unit.self_of_nhds, one_pow, mul_one]
  ring

end TauCeti.Manifold.Cone
