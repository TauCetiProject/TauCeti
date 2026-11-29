/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Symplectic.Liouville.Standard
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Contactization presentation of the standard contact form

Reassociating `(V × V) × ℝ ≃ V × V × ℝ` identifies the standard contact form
`TauCeti.innerProductContactForm V` (`dz - ⟪p, dq⟫`) on `V × V × ℝ` with the contactization of the
canonical Liouville one-form `TauCeti.innerProductLiouvilleForm V` on `V × V`
(`TauCeti.mpullback_prodAssocSymmSelf_symm_innerProductContactForm`).
-/

public section

noncomputable section

open scoped Manifold InnerProductSpace ContDiff

namespace TauCeti

/-- Reassociating `((q, p), t) ↦ (q, p, t)` pulls `innerProductContactForm V` back to the
contactization form `dz - ⟪p, dq⟫` of `innerProductLiouvilleForm V`. -/
@[simp]
theorem mpullback_prodAssocSymmSelf_symm_innerProductContactForm (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    SmoothForm.mpullback (Diffeomorph.prodAssocSymmSelf ℝ V V ℝ ∞).symm
        (Diffeomorph.prodAssocSymmSelf ℝ V V ℝ ∞).symm.contMDiff (innerProductContactForm V) =
      (innerProductLiouvilleForm V).contactization := by
  apply Subtype.ext; funext p; refine ContinuousAlternatingMap.ext_fin_one fun u ↦ ?_
  have hfn : ⇑(Diffeomorph.prodAssocSymmSelf ℝ V V ℝ ∞).symm =
      fun z : (V × V) × ℝ ↦ (z.1.1, (z.1.2, z.2)) :=
    funext (Diffeomorph.prodAssocSymmSelf_symm_apply ℝ V V ℝ ∞)
  have hfst_d : MDifferentiableAt (𝓘(ℝ, V × V).prod 𝓘(ℝ)) 𝓘(ℝ, V × V) Prod.fst p :=
    mdifferentiableAt_fst
  have h1 : MDifferentiableAt (𝓘(ℝ, V × V).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun z : (V × V) × ℝ ↦ z.1.1) p :=
    ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : V × V → V)).contMDiff.mdifferentiable
      (by simp) p.1).comp p hfst_d
  have h2 : MDifferentiableAt (𝓘(ℝ, V × V).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun z : (V × V) × ℝ ↦ z.1.2) p :=
    ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd : V × V → V)).contMDiff.mdifferentiable
      (by simp) p.1).comp p hfst_d
  have h3 : MDifferentiableAt (𝓘(ℝ, V × V).prod 𝓘(ℝ)) 𝓘(ℝ) (fun z : (V × V) × ℝ ↦ z.2) p :=
    mdifferentiableAt_snd
  have hd :
      mvfderiv (𝓘(ℝ, V × V).prod 𝓘(ℝ)) (Diffeomorph.prodAssocSymmSelf ℝ V V ℝ ∞).symm p u =
        (u.1.1, (u.1.2, u.2)) := by
    have hfst : mvfderiv (𝓘(ℝ, V × V).prod 𝓘(ℝ)) (Prod.fst : (V × V) × ℝ → V × V) p u = u.1 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_fst]; rfl
    have hsnd : mvfderiv (𝓘(ℝ, V × V).prod 𝓘(ℝ)) (Prod.snd : (V × V) × ℝ → ℝ) p u = u.2 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd]; rfl
    rw [hfn, h1.mvfderiv_prodMk_apply (h2.prodMk_space h3) u, h2.mvfderiv_prodMk_apply h3 u,
      hfst_d.mvfderiv_fst_apply u, hfst_d.mvfderiv_snd_apply u, hfst, hsnd]
  rw [SmoothForm.mpullback_apply_one, innerProductContactForm_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, hd]
  simp [NormedSpace.fromTangentSpace_apply]

end TauCeti
