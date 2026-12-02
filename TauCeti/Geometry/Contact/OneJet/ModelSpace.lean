/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The one-jet space of an inner product space is the standard contact space

Let `V` be a real inner product space, complete so that the Riesz map
`InnerProductSpace.toDual ℝ V : V ≃ V →L[ℝ] ℝ` is available. Its space of one-jets
`J¹V = T*V × ℝ` carries the contact form `dz - λ`, the contactization of the Liouville form `λ` of
`T*V` (`TauCeti.SmoothForm.contactization`). This file identifies it with the standard contact
space `(V × V × ℝ, dz - ⟪p, dq⟫)` (`TauCeti.innerProductContactForm`).

The diffeomorphism

`J¹V ≃ V × V × ℝ`,  `(p ∈ T*_q V, z) ↦ (q, p♯, z)`

(`TauCeti.CotangentBundle.oneJetModelSpaceDiffeomorph V`) reads a covector `p` at `q` through the
global coordinates `T*V ≃ V × (V →L[ℝ] ℝ)` (`TauCeti.CotangentBundle.modelSpaceDiffeomorph`) and
replaces it by the vector `p♯` with `⟪p♯, u⟫ = p u`. Its differential sends a tangent vector
`((δq, δp), δz)` to `(δq, δp♯, δz)`
(`TauCeti.CotangentBundle.mfderiv_oneJetModelSpaceDiffeomorph_apply`). Since the Liouville form
evaluates `((δq, δp), δz)` at `(p, z)` to `p δq = ⟪p♯, δq⟫`, the diffeomorphism pulls the standard
contact form back to `dz - λ`
(`TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`): it is a
strict contactomorphism. In particular its differential carries the contact structure
`ker (dz - λ)` onto `ker (dz - ⟪p, dq⟫)`, by `TauCeti.SmoothForm.kerDistribution_mpullback`.

For the line `V = ℝ`, where `p♯ = p 1`, reordering the coordinates to `(p 1, q, z)` gives the
diffeomorphism `J¹ℝ ≃ ℝ³` (`TauCeti.CotangentBundle.oneJetLineDiffeomorph`), which pulls the
standard contact form `dz - x dy` of `ℝ³` (`TauCeti.standardContactForm`) back to `dz - λ`
(`TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`). So `J¹ℝ`, with
`dz - p dq`, is `(ℝ³, dz - x dy)` in the coordinates `(x, y, z) = (p, q, z)`.

## Main definitions

* `TauCeti.CotangentBundle.oneJetModelSpaceDiffeomorph V`: the diffeomorphism
  `T*V × ℝ ≃ V × V × ℝ`, `(p, z) ↦ (q, p♯, z)`.
* `TauCeti.CotangentBundle.oneJetLineDiffeomorph`: the diffeomorphism `T*ℝ × ℝ ≃ ℝ³`,
  `(p, z) ↦ (p 1, q, z)`.

## Main results

* `TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`: the
  one-jet space of `V` is strictly contactomorphic to `(V × V × ℝ, dz - ⟪p, dq⟫)`.
* `TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`: the one-jet
  space of the line is strictly contactomorphic to `(ℝ³, dz - x dy)`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Example 2.1.3 and Section 2.8 (the standard contact structure and the space of
  one-jets).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4.
-/

public section

noncomputable section

open Bundle InnerProductSpace
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.CotangentBundle

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The global coordinates `(q, p)` of the covector of a one-jet depend smoothly on the one-jet. -/
private theorem contMDiff_modelSpaceDiffeomorph_fst :
    ContMDiff ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) ∞
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ modelSpaceDiffeomorph V x.1) :=
  (modelSpaceDiffeomorph V).contMDiff.comp contMDiff_fst

variable [CompleteSpace V]

/-- The map `(p, z) ↦ (q, p♯, z)`, written through the global coordinates of `T*V`. -/
private theorem oneJetModelSpaceFun_eq :
    (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2)) =
      fun x ↦ ((modelSpaceDiffeomorph V x.1).1,
        (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2, x.2) := by
  funext x
  simp

/-- **The one-jet space of an inner product space.** The diffeomorphism
`J¹V = T*V × ℝ ≃ V × V × ℝ` sending a one-jet `(p, z)`, with `p` a covector at `q`, to
`(q, p♯, z)`, where `p♯` is the vector with `⟪p♯, u⟫ = p u`. It pulls the standard contact form
`dz - ⟪p, dq⟫` back to the contact form `dz - λ` of the one-jet space
(`TauCeti.CotangentBundle.mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm`). -/
def oneJetModelSpaceDiffeomorph :
    (CotangentBundle 𝓘(ℝ, V) V × ℝ) ≃ₘ⟮(𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ),
      𝓘(ℝ, V × V × ℝ)⟯ (V × V × ℝ) where
  toFun x := (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2)
  invFun y := ((TotalSpace.mk' (V →L[ℝ] ℝ) y.1 (toDual ℝ V y.2.1) : CotangentBundle 𝓘(ℝ, V) V),
    y.2.2)
  left_inv x := Prod.ext (TotalSpace.ext rfl
    (heq_of_eq ((toDual ℝ V).apply_symm_apply (x.1.snd : V →L[ℝ] ℝ)))) rfl
  right_inv y := by simp
  contMDiff_toFun := by
    have h := contMDiff_modelSpaceDiffeomorph_fst V
    -- The three coordinates are the base point, the Riesz vector of the covector, and `z`.
    have h' : ContMDiff ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × V × ℝ) ∞
        fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ ((modelSpaceDiffeomorph V x.1).1,
          (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2, x.2) :=
      (contDiff_fst.contMDiff.comp h).prodMk_space
        ((((toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contMDiff.comp
          h).prodMk_space contMDiff_snd)
    rw [← oneJetModelSpaceFun_eq] at h'
    exact h'
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun y : V × V × ℝ ↦ (y.1, toDual ℝ V y.2.1) :=
      contDiff_fst.prodMk ((toDual ℝ V).toContinuousLinearEquiv.contDiff.comp
        (contDiff_fst.comp contDiff_snd))
    -- The covector is read through the inverse of the global coordinates of `T*V`.
    have h' := ((modelSpaceDiffeomorph V).symm.contMDiff.comp h.contMDiff).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff
    simpa [Function.comp_def] using h'

/-- `oneJetModelSpaceDiffeomorph` sends a one-jet `(p, z)` at `q` to `(q, p♯, z)`. -/
@[simp]
theorem oneJetModelSpaceDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ) :
    oneJetModelSpaceDiffeomorph V x = (x.1.proj, (toDual ℝ V).symm x.1.snd, x.2) :=
  (rfl)

/-- The inverse of `oneJetModelSpaceDiffeomorph` sends `(q, u, z)` to the one-jet `(⟪u, ·⟫, z)`
at `q`. -/
@[simp]
theorem oneJetModelSpaceDiffeomorph_symm_apply (y : V × V × ℝ) :
    (oneJetModelSpaceDiffeomorph V).symm y =
      ((TotalSpace.mk' (V →L[ℝ] ℝ) y.1 (toDual ℝ V y.2.1) : CotangentBundle 𝓘(ℝ, V) V), y.2.2) :=
  (rfl)

omit [CompleteSpace V] in
/-- The derivative of the global coordinates `(q, p)` of the covector of a one-jet is the
covector component `(δq, δp)` of a tangent vector `((δq, δp), δz)`. -/
private theorem mvfderiv_modelSpaceDiffeomorph_fst_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ)
    (v : TangentSpace ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) x) :
    mvfderiv ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ))
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ modelSpaceDiffeomorph V x.1) x v = v.1 := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hcomp := mfderiv_comp_apply (I' := 𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)) x
    ((modelSpaceDiffeomorph V).mdifferentiable (by simp) x.1) mdifferentiableAt_fst v
  rw [Function.comp_def] at hcomp
  rw [hcomp, mfderiv_modelSpaceDiffeomorph, mfderiv_fst]
  -- The identity applied to the first projection of `v`, across the tangent-space synonyms.
  rfl

/-- The differential of `oneJetModelSpaceDiffeomorph` sends a tangent vector `((δq, δp), δz)` to
`(δq, δp♯, δz)`. -/
@[simp]
theorem mfderiv_oneJetModelSpaceDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ, V) V × ℝ)
    (v : TangentSpace ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) x) :
    mfderiv ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V × V × ℝ)
        (oneJetModelSpaceDiffeomorph V) x v = (v.1.1, (toDual ℝ V).symm v.1.2, v.2) := by
  have h := contMDiff_modelSpaceDiffeomorph_fst V
  have hd := h.mdifferentiableAt (x := x) (by simp)
  have hq : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (modelSpaceDiffeomorph V x.1).1) x :=
    (contDiff_fst.contMDiff.comp h).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦
        (toDual ℝ V).symm.toContinuousLinearEquiv (modelSpaceDiffeomorph V x.1).2) x :=
    ((toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      contDiff_snd).contMDiff.comp h |>.mdifferentiableAt (by simp)
  have hz : MDifferentiableAt ((𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ x.2) x :=
    mdifferentiableAt_snd
  -- Differentiate the three components `q`, `p♯` and `z` of the map separately.
  have hfun : ⇑(oneJetModelSpaceDiffeomorph V) = _ := oneJetModelSpaceFun_eq V  -- by definition
  have hpR := (toDual ℝ V).symm.toContinuousLinearEquiv.mvfderiv_comp_apply
    (fun x : CotangentBundle 𝓘(ℝ, V) V × ℝ ↦ (modelSpaceDiffeomorph V x.1).2) x v
  rw [Function.comp_def] at hpR
  rw [← mvfderiv_apply_eq_mfderiv_apply, hfun, hq.mvfderiv_prodMk_apply (hp.prodMk_space hz),
    hp.mvfderiv_prodMk_apply hz, hpR, hd.mvfderiv_fst_apply, hd.mvfderiv_snd_apply,
    mvfderiv_modelSpaceDiffeomorph_fst_apply, mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd]
  -- The last component is the second projection of `v`, across the tangent-space synonyms.
  rfl

omit [CompleteSpace V] in
/-- Over the model space, the differential of the projection `T*V → V` reads off the base
component `δq` of a tangent vector `(δq, δp)`. -/
private theorem mfderiv_proj_modelSpace_apply (z : CotangentBundle 𝓘(ℝ, V) V)
    (w : TangentSpace (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)) z) :
    mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] ℝ)) 𝓘(ℝ, V)
      (π (V →L[ℝ] ℝ) (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)) z w = w.1 := by
  have hπ : π (V →L[ℝ] ℝ) (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) =
      fun z ↦ (modelSpaceDiffeomorph V z).1 := by
    funext z
    simp
  have hd := (modelSpaceDiffeomorph V).mdifferentiable (by simp) z
  -- The projection is the first global coordinate, whose differential is the identity.
  rw [← mvfderiv_apply_eq_mfderiv_apply, hπ, hd.mvfderiv_fst_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_modelSpaceDiffeomorph]
  -- The identity of the tangent space, which is `V × (V →L[ℝ] ℝ)` itself.
  rfl

/-- **The one-jet space of an inner product space is the standard contact space.** The
diffeomorphism `J¹V ≃ V × V × ℝ`, `(p, z) ↦ (q, p♯, z)`, pulls the standard contact form
`dz - ⟪p, dq⟫` back to the contact form `dz - λ` of the one-jet space `J¹V = T*V × ℝ`: it is a
strict contactomorphism. -/
theorem mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm :
    SmoothForm.mpullback (oneJetModelSpaceDiffeomorph V) (oneJetModelSpaceDiffeomorph V).contMDiff
        (innerProductContactForm V) =
      (liouvilleForm 𝓘(ℝ, V) V).contactization := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- Both sides evaluate `((δq, δp), δz)` at `(p, z)` to `δz - p δq`, since `⟪p♯, δq⟫ = p δq`.
  rw [SmoothForm.mpullback_apply_one, innerProductContactForm_apply,
    mfderiv_oneJetModelSpaceDiffeomorph_apply, SmoothForm.contactization_apply, liouvilleForm_apply,
    Matrix.cons_val_zero, mfderiv_proj_modelSpace_apply, oneJetModelSpaceDiffeomorph_apply,
    Manifold.tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The `z`-components agree on the nose; the Riesz identity compares the other terms.
  exact congrArg₂ (· - ·) rfl (toDual_symm_apply (x := v.1.1) (y := (x.1.snd : V →L[ℝ] ℝ)))

/-- The coordinate swap `(a, b, c) ↦ (b, a, c)` of `ℝ³`. -/
private def swapFstSnd : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Riesz vector of a covector `p` of the line is its value `p 1`. -/
private theorem toDual_real_symm_apply (p : ℝ →L[ℝ] ℝ) : (toDual ℝ ℝ).symm p = p 1 := by
  simpa [mul_comm] using toDual_symm_apply (x := (1 : ℝ)) (y := p)

/-- **The one-jet space of the line is `ℝ³`.** The diffeomorphism `J¹ℝ = T*ℝ × ℝ ≃ ℝ × ℝ × ℝ`
sending a one-jet `(p, z)`, with `p` a covector at `q`, to `(p 1, q, z)`. It pulls the standard
contact form `dz - x dy` of `ℝ³` back to the contact form `dz - λ` of the one-jet space
(`TauCeti.CotangentBundle.mpullback_oneJetLineDiffeomorph_standardContactForm`). -/
def oneJetLineDiffeomorph :
    (CotangentBundle 𝓘(ℝ) ℝ × ℝ) ≃ₘ⟮(𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ),
      𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
  (oneJetModelSpaceDiffeomorph ℝ).trans swapFstSnd.toDiffeomorph

/-- `oneJetLineDiffeomorph` sends a one-jet `(p, z)` at `q` to `(p 1, q, z)`. -/
@[simp]
theorem oneJetLineDiffeomorph_apply (x : CotangentBundle 𝓘(ℝ) ℝ × ℝ) :
    oneJetLineDiffeomorph x = (x.1.snd (1 : ℝ), x.1.proj, x.2) := by
  rw [oneJetLineDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    ContinuousLinearEquiv.coe_toDiffeomorph, oneJetModelSpaceDiffeomorph_apply]
  exact congrArg (fun a ↦ (a, x.1.proj, x.2)) (toDual_real_symm_apply x.1.snd)

/-- The inverse of `oneJetLineDiffeomorph` sends `(a, q, z)` to the one-jet `(u ↦ u a, z)` at
`q`. -/
@[simp]
theorem oneJetLineDiffeomorph_symm_apply (y : ℝ × ℝ × ℝ) :
    oneJetLineDiffeomorph.symm y =
      ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) y.2.1 (ContinuousLinearMap.toSpanSingleton ℝ y.1) :
        CotangentBundle 𝓘(ℝ) ℝ), y.2.2) := by
  rw [oneJetLineDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    oneJetModelSpaceDiffeomorph_symm_apply]
  -- The covector `⟪a, ·⟫` of the line is `u ↦ u a`.
  have h : toDual ℝ ℝ y.1 = ContinuousLinearMap.toSpanSingleton ℝ y.1 := by
    ext
    simp
  exact congrArg (fun p : ℝ →L[ℝ] ℝ ↦
    ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) y.2.1 p : CotangentBundle 𝓘(ℝ) ℝ), y.2.2)) h

/-- The swap `(a, b, c) ↦ (b, a, c)` pulls the standard contact form `dz - x dy` back to the
standard contact form `dz - ⟪p, dq⟫` of the line in the coordinates `(q, p, z)`. -/
private theorem mpullback_swapFstSnd_standardContactForm :
    SmoothForm.mpullback swapFstSnd (swapFstSnd.contDiff (n := ∞)).contMDiff standardContactForm =
      innerProductContactForm ℝ := by
  have hswap : (⇑swapFstSnd : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = fun p ↦ (p.2.1, p.1, p.2.2) := rfl
  have hinv : (⇑swapFstSnd : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ∘ swapFstSnd = id := by
    funext p
    exact swapFstSnd.symm_apply_apply p
  -- The swap is an involution, and it pulls `dz - ⟪p, dq⟫` back to `dz - x dy`.
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, ← mpullback_innerProductContactForm_real, ← hswap,
    ← mpullback_comp ((swapFstSnd.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp))
      ((swapFstSnd.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp)), hinv, mpullback_id]

/-- **The one-jet space of the line is the standard contact `ℝ³`.** The diffeomorphism
`J¹ℝ ≃ ℝ³`, `(p, z) ↦ (p 1, q, z)`, pulls the standard contact form `dz - x dy` of `ℝ³` back to
the contact form `dz - λ = dz - p dq` of the one-jet space `J¹ℝ = T*ℝ × ℝ`: it is a strict
contactomorphism. -/
theorem mpullback_oneJetLineDiffeomorph_standardContactForm :
    SmoothForm.mpullback oneJetLineDiffeomorph oneJetLineDiffeomorph.contMDiff
        standardContactForm =
      (liouvilleForm 𝓘(ℝ) ℝ).contactization := by
  rw [← mpullback_oneJetModelSpaceDiffeomorph_innerProductContactForm,
    ← mpullback_swapFstSnd_standardContactForm, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (by rw [oneJetLineDiffeomorph, Diffeomorph.coe_trans,
    ContinuousLinearEquiv.coe_toDiffeomorph]) _

end TauCeti.CotangentBundle
