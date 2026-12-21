/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.InertiaIndex
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Comparison of the inertia index and Leray form

For a triple with complementary outer Lagrangians, completing the square in the inertia form
splits off the pairing of those complementary subspaces. Its positive and negative indices
agree. The remaining form is twice the Leray graph form on the middle subspace. Passing to the
symplectic reduction does not change its signature.

## References

* M. Kashiwara, P. Schapira, *Sheaves on manifolds*, Springer (1990), Section A.3.
* S. Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, arXiv:1905.07341,
  Section 1.4.
-/

public section

open LinearMap Submodule
open QuadraticMap

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (σ : SymplecticForm V) {L₁ L₂ L₃ : Submodule ℝ V}

/-- Completing the square in the inertia form identifies it with twice the Leray graph form
plus a pairing of the complementary outer isotropic subspaces. -/
theorem inertiaIndex_eq_signature_lerayGraphForm (h₁ : σ.IsIsotropic L₁)
    (h₃ : σ.IsIsotropic L₃) (h : IsCompl L₁ L₃) :
    σ.inertiaIndex L₁ L₂ L₃ =
      (sigPos (σ.toBilinForm.lerayGraphForm h L₂) : ℤ) -
        sigNeg (σ.toBilinForm.lerayGraphForm h L₂) := by
  let A : L₂ →ₗ[ℝ] L₁ := L₁.projectionOnto L₃ h ∘ₗ L₂.subtype
  let C : L₂ →ₗ[ℝ] L₃ := L₃.projectionOnto L₁ h.symm ∘ₗ L₂.subtype
  let P : QuadraticForm ℝ (L₁ × L₃) := LinearMap.BilinMap.toQuadraticMap
    (σ.toBilinForm.compl₁₂ (L₃.subtype ∘ₗ LinearMap.snd ℝ L₁ L₃)
      (L₁.subtype ∘ₗ LinearMap.fst ℝ L₁ L₃))
  let Q := σ.toBilinForm.lerayGraphForm h L₂
  let e :=
    (LinearEquiv.refl ℝ L₂).skewProd (LinearEquiv.refl ℝ (L₁ × L₃)) (A.prod C) ≪≫ₗ
      (LinearEquiv.prodAssoc ℝ L₂ L₁ L₃).symm ≪≫ₗ
      (LinearEquiv.prodComm ℝ L₂ L₁).prodCongr (LinearEquiv.refl ℝ L₃) ≪≫ₗ
      LinearEquiv.prodAssoc ℝ L₁ L₂ L₃
  have he : (((2 : ℝ) • Q).prod P).Equivalent (σ.inertiaForm L₁ L₂ L₃) := by
    refine ⟨⟨e, fun ⟨y, x, z⟩ ↦ ?_⟩⟩
    have hy : (A y : V) + C y = y := projection_add_projection_eq_self h y
    have h₁' := isIsotropic_iff.mp h₁
    have h₃' := isIsotropic_iff.mp h₃
    have ht : (lerayGraphMap h L₂ y : V) = -(A y : V) := by simp [lerayGraphMap_apply, A]
    -- The shear adds the two projections of the middle vector to the outer vectors.
    change σ.inertiaForm L₁ L₂ L₃ (x + A y, y, z + C y) = ((2 : ℝ) • Q).prod P (y, x, z)
    simp only [inertiaForm_apply, QuadraticMap.prod_apply, smul_apply, smul_eq_mul,
      Q, LinearMap.BilinForm.lerayGraphForm_apply, ht, invOf_eq_inv, P,
      LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply, Submodule.coe_add]
    rw [← hy]
    simp only [map_add, map_neg, LinearMap.add_apply,
      h₁' _ x.property _ (A y).property, h₁' _ (A y).property _ (A y).property,
      h₃' _ (C y).property _ z.property, h₃' _ (C y).property _ (C y).property]
    norm_num
    linarith [σ.neg_eq x (C y), σ.neg_eq (A y) z, σ.neg_eq (A y) (C y)]
  have hp : sigNeg P = sigPos P := by
    refine QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg P
      ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ L₃)) fun x ↦ ?_
    simp [P, LinearMap.compl₁₂_apply]
  rw [inertiaIndex_def, ← he.sigPos_eq, ← he.sigNeg_eq, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod, QuadraticForm.sigPos_smul_of_pos _ (by norm_num),
    QuadraticForm.sigNeg_smul_of_pos _ (by norm_num), hp]
  push_cast
  ring

/-- For complementary outer Lagrangians and an isotropic middle subspace, the inertia index
is the signature of the Leray form on the reduced middle subspace. -/
theorem inertiaIndex_eq_signature_lerayForm (h₁ : σ.orthogonal L₁ = L₁)
    (h₂ : L₂ ≤ σ.orthogonal L₂) (h₃ : σ.orthogonal L₃ = L₃) (h : IsCompl L₁ L₃) :
    σ.inertiaIndex L₁ L₂ L₃ =
      (sigPos (σ.toBilinForm.lerayForm σ.isRefl σ.nondegenerate h₁ h₂ h₃) : ℤ) -
        sigNeg (σ.toBilinForm.lerayForm σ.isRefl σ.nondegenerate h₁ h₂ h₃) := by
  let R := lerayRadical L₁ L₂ L₃
  have hR : R ≤ L₂ := by
    change lerayRadical L₁ L₂ L₃ ≤ L₂
    rw [lerayRadical_def, h.disjoint.symm.eq_bot, sup_bot_eq]
    exact sup_le inf_le_right inf_le_left
  have hle : L₂ ≤ R.orthogonalBilin σ.toBilinForm := h₂.trans (orthogonal_le (ω := σ) hR)
  let N := symplecticNormalSubmodule σ.toBilinForm R L₂
  let f : L₂ →ₗ[ℝ] N :=
    (((R.comap (R.orthogonalBilin σ.toBilinForm).subtype).mkQ).comp
      (Submodule.inclusion hle)).codRestrict N fun y ↦ mk_mem_symplecticNormalSubmodule y.property
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu, hueq⟩ := mem_symplecticNormalSubmodule.mp y.property
    exact ⟨⟨u, hu⟩, Subtype.ext hueq⟩
  let Q := σ.toBilinForm.lerayForm σ.isRefl σ.nondegenerate h₁ h₂ h₃
  have hQ : Q.comp f = σ.toBilinForm.lerayGraphForm h L₂ := by
    ext y
    exact LinearMap.BilinForm.lerayForm_mk_eq_lerayGraphForm h (hle y.property) y.property
  rw [σ.inertiaIndex_eq_signature_lerayGraphForm (isIsotropic_iff_le.mpr h₁.ge)
      (isIsotropic_iff_le.mpr h₃.ge) h, ← hQ,
    QuadraticForm.sigPos_comp_of_surjective Q hf, QuadraticForm.sigNeg_comp_of_surjective Q hf]

end TauCeti.SymplecticForm
