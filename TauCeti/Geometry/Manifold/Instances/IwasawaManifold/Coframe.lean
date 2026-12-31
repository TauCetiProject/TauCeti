/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.IwasawaManifold.Cover
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The global coframe of the Iwasawa manifold

The three left-invariant one-forms on the complex Heisenberg group descend to the quotient
by its Gaussian-integer lattice. Pullback along the local biholomorphism identifies the
descended forms with the original coframe and detects their structure equations.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IwasawaManifold

open SmoothAlmostComplexStructure

local notation "Iᵣ" => 𝓘(ℝ, Cover)
local notation "I𝕔" => 𝓘(ℂ, Cover)
local notation "W" => SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)

local instance : ContMDiffConstSMul Iᵣ ∞ DeckGroup Cover where
  contMDiff_const_smul g :=
    Cover.contMDiff_smul_real (HeisenbergGroup.map GaussianInt.toComplex g)

/-- The quotient projection as a smooth map of real manifolds. -/
theorem contMDiff_mk_real : ContMDiff Iᵣ Iᵣ ∞ mk :=
  (isLocalDiffeomorph_mk (n := ∞)).restrictScalars ℝ |>.contMDiff

/-- The descended first invariant form, with pullback `dx`. -/
def alpha : SmoothForm Iᵣ IwasawaManifold ℂ 1 :=
  SmoothForm.descend Cover.alpha fun g : DeckGroup ↦
    Cover.mpullback_alpha (HeisenbergGroup.map GaussianInt.toComplex g)

/-- The descended second invariant form, with pullback `dy`. -/
def beta : SmoothForm Iᵣ IwasawaManifold ℂ 1 :=
  SmoothForm.descend Cover.beta fun g : DeckGroup ↦
    Cover.mpullback_beta (HeisenbergGroup.map GaussianInt.toComplex g)

/-- The descended central form, with pullback `dz - x dy`. -/
def gamma : SmoothForm Iᵣ IwasawaManifold ℂ 1 :=
  SmoothForm.descend Cover.gamma fun g : DeckGroup ↦
    Cover.mpullback_gamma (HeisenbergGroup.map GaussianInt.toComplex g)

@[simp] theorem mpullback_mk_alpha :
    SmoothForm.mpullback mk contMDiff_mk_real alpha = Cover.alpha := by
  rw [alpha]
  exact SmoothForm.mpullback_quotientMk_descend

@[simp] theorem mpullback_mk_beta :
    SmoothForm.mpullback mk contMDiff_mk_real beta = Cover.beta := by
  rw [beta]
  exact SmoothForm.mpullback_quotientMk_descend

@[simp] theorem mpullback_mk_gamma :
    SmoothForm.mpullback mk contMDiff_mk_real gamma = Cover.gamma := by
  rw [gamma]
  exact SmoothForm.mpullback_quotientMk_descend

/-- The first invariant form on the Iwasawa manifold is closed. -/
@[simp] theorem mextDerivₗ_alpha : mextDerivₗ Iᵣ 1 alpha = 0 := by
  apply SmoothForm.mpullback_quotientMk_injective (G := DeckGroup)
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_alpha, Cover.mextDerivₗ_alpha, map_zero]

/-- The second invariant form on the Iwasawa manifold is closed. -/
@[simp] theorem mextDerivₗ_beta : mextDerivₗ Iᵣ 1 beta = 0 := by
  apply SmoothForm.mpullback_quotientMk_injective (G := DeckGroup)
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_beta, Cover.mextDerivₗ_beta, map_zero]

/-- The central invariant form satisfies `dγ = -α ∧ β` on the quotient. -/
@[simp] theorem mextDerivₗ_gamma : mextDerivₗ Iᵣ 1 gamma = -W alpha beta := by
  apply SmoothForm.mpullback_quotientMk_injective (G := DeckGroup)
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_gamma, Cover.mextDerivₗ_gamma, map_neg,
    SmoothForm.mpullback_wedgeWith, mpullback_mk_alpha, mpullback_mk_beta]

/-- Evaluate a one-form on the complex derivative of the projection using its real pullback. -/
theorem eval_mfderiv_mk (η : SmoothForm Iᵣ IwasawaManifold ℂ 1) (p v : Cover) :
    η.val (mk p) ![mfderiv I𝕔 I𝕔 mk p v] =
      (SmoothForm.mpullback mk contMDiff_mk_real η).val p ![v] := by
  refine Eq.trans ?_ (SmoothForm.mpullback_apply_one mk contMDiff_mk_real η p v).symm
  exact congrArg (fun w : Cover ↦ η.val (mk p) ![w])
    ((mdifferentiable_mk p).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm

private theorem coframe_eval_mk (p v : Cover) :
    Cover.coframe p v =
      (alpha.val (mk p) ![mfderiv I𝕔 I𝕔 mk p v], beta.val (mk p) ![mfderiv I𝕔 I𝕔 mk p v],
        gamma.val (mk p) ![mfderiv I𝕔 I𝕔 mk p v]) := by
  rw [eval_mfderiv_mk, eval_mfderiv_mk, eval_mfderiv_mk, mpullback_mk_alpha,
    mpullback_mk_beta, mpullback_mk_gamma, Cover.coframe_apply]

private theorem exists_coframe (x : IwasawaManifold) :
    ∃ e : TangentSpace I𝕔 x ≃L[ℂ] ℂ × ℂ × ℂ, ∀ v : Cover,
      e v = (alpha.val x ![v], beta.val x ![v], gamma.val x ![v]) := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨D, hD⟩ := (isLocalDiffeomorph_mk (n := ∞)).isInvertible_mfderiv (by simp) p
  refine ⟨D.symm.trans (Cover.coframe p), fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := D.surjective v
  refine (congrArg (Cover.coframe p) (D.symm_apply_apply u)).trans ?_
  refine (coframe_eval_mk p u).trans ?_
  exact congrArg (fun w : Cover ↦
    (alpha.val (mk p) ![w], beta.val (mk p) ![w], gamma.val (mk p) ![w]))
    (DFunLike.congr_fun hD u).symm

/-- **The invariant coframe of the Iwasawa manifold.** At every point the three evaluations
identify the complex tangent space with `ℂ³`. -/
def coframe (x : IwasawaManifold) : TangentSpace I𝕔 x ≃L[ℂ] ℂ × ℂ × ℂ :=
  (exists_coframe x).choose

/-- Evaluation of the coframe is independent of the lift of the point to the cover. -/
theorem coframe_apply (x : IwasawaManifold) (v : Cover) :
    coframe x v = (alpha.val x ![v], beta.val x ![v], gamma.val x ![v]) :=
  (exists_coframe x).choose_spec v

/-- The derivative of the projection identifies the two coframes. -/
theorem coframe_mfderiv_mk (p v : Cover) :
    coframe (mk p) (mfderiv I𝕔 I𝕔 mk p v) = Cover.coframe p v :=
  (coframe_apply _ _).trans (coframe_eval_mk p v).symm

/-- The dual frame evaluates the three invariant forms to the given coordinates. -/
theorem coframe_symm_apply (x : IwasawaManifold) (w : ℂ × ℂ × ℂ) :
    (alpha.val x ![(coframe x).symm w], beta.val x ![(coframe x).symm w],
      gamma.val x ![(coframe x).symm w]) = w :=
  (coframe_apply x _).symm.trans ((coframe x).apply_symm_apply w)

end TauCeti.IwasawaManifold
