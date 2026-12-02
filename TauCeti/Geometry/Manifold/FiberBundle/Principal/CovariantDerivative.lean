/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal

/-!
# Covariant derivatives of tensorial forms

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤` and
bracket `β`. The covariant derivatives `d_A ξ = dξ + [A, ξ]` of a `𝔤`-valued function
(`TauCeti.gaugeCovariantDeriv`) and `d_A b = db + [A ∧ b]` of a `𝔤`-valued one-form
(`TauCeti.gaugeCovariantExtDeriv`) are defined on the total space. This file shows that they map
tensorial forms of type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) to tensorial forms, so
that they are the covariant derivatives `Ω⁰(B; ad P) → Ω¹(B; ad P) → Ω²(B; ad P)` of the adjoint
bundle. For the trivial bundle these are the maps `ξ ↦ d_A ξ` and `b ↦ d_A b` whose interplay
with the Atiyah–Bott form gives the moment map equation of the gauge action.

* **Brackets.** The paired wedge `[η ∧ η']` of two tensorial forms by the bracket is tensorial
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`): it is horizontal, and `Ad(g⁻¹)`
  preserves brackets.
* **Infinitesimal equivariance of functions.** A tensorial zero-form, an equivariant map
  `ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, satisfies `dξ(ζ♯) = -[ζ, ξ]`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`): along
  the integral curve `u ↦ x · exp(u ζ)` of `ζ♯` it is `Ad(exp(-u ζ)) ξ(x)`, whose velocity at `0`
  is `[-ζ, ξ(x)]`.
* **The covariant derivative of functions.** Hence `d_A ξ (ζ♯) = -[ζ, ξ] + [A(ζ♯), ξ] = 0`, and
  `d_A ξ` is equivariant because pullbacks and `Ad(g⁻¹)` commute with covariant derivatives
  (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`).
* **The covariant derivative of one-forms.** For a tensorial one-form `b`, `A + b` is a connection
  form and `F_(A + b) = F_A + d_A b + ½ [b ∧ b]` (`TauCeti.gaugeCurvature_add_smul`). The curvatures
  and `[b ∧ b]` are tensorial, so `d_A b` is
  (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`).

## Main definitions

* `TauCeti.PrincipalBundle.adBracket hβ`: the bracket `[η ∧ η']` of tensorial forms.
* `TauCeti.PrincipalBundle.adCovariantDeriv hβ hA`,
  `TauCeti.PrincipalBundle.adCovariantExtDeriv hβ hA`: the covariant derivatives `d_A` on tensorial
  zero- and one-forms.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`: brackets of tensorial forms are
  tensorial.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`:
  `dξ(ζ♯) = -[ζ, ξ]` for a tensorial zero-form `ξ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`,
  `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`: the
  covariant derivatives of tensorial zero- and one-forms are tensorial.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the exterior covariant derivative of tensorial forms).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- `Ad(g)` preserves the bracket of the Lie algebra, read as the bilinear map `β`. -/
private theorem adjointContinuousLinearMap_apply_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (g : G) (a b : EG) :
    Lie.adjointContinuousLinearMap (I := IG) g (β a b) =
      β (Lie.adjointContinuousLinearMap (I := IG) g a)
        (Lie.adjointContinuousLinearMap (I := IG) g b) :=
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  (congrArg _ (hβ a b)).trans ((Lie.adjointContinuousLinearMap_lie (I := IG) g a b).trans
    (hβ _ _).symm)

namespace IsAdTensorialForm

variable {k l : ℕ} {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}
  {η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l}

/-- **Brackets of tensorial forms are tensorial**: the paired wedge `[η ∧ η']` of two tensorial
forms by the bracket of the Lie algebra is tensorial of type `Ad`. -/
theorem wedgeWith (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    IsAdTensorialForm (SmoothForm.wedgeWith β η η') := by
  refine .of_mpullback_op_smul (fun x v i ξ ↦ ?_) fun g ↦ ?_
  · refine hη.wedgeWith_apply_eq_zero_of_mfderiv_proj_eq_zero β hη' _ (j := i) ?_
    rw [update_self]
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  · rw [SmoothForm.mpullback_wedgeWith, hη.mpullback_op_smul, hη'.mpullback_op_smul,
      SmoothForm.mapCoeff_wedgeWith β β _ _ _ (adjointContinuousLinearMap_apply_apply hβ g⁻¹)]

variable [IB.Boundaryless] [IG.Boundaryless]

omit [IB.Boundaryless] in
/-- **Infinitesimal equivariance of a tensorial zero-form.** An equivariant map `ξ : P → 𝔤`,
`ξ(x · g) = Ad(g⁻¹) ξ(x)`, has derivative `dξ(ζ♯) = -[ζ, ξ]` along the fundamental vector field of
`ζ`: along the integral curve `u ↦ x · exp(u ζ)` it is `Ad(exp(-u ζ)) ξ(x)`. -/
theorem mextDeriv_apply_rightFundamentalVectorField
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ)
    (x : ManifoldTotalSpace G P) (ζ : GroupLieAlgebra IG G) :
    mextDeriv ξ.val x ![rightFundamentalVectorField (IB.prod IG) ζ x] = -β ζ (ξ.val x 0) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  rw [← mextDerivₗ_apply (I := IB.prod IG) 0 ξ, mextDerivₗ_zero_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  set f : ManifoldTotalSpace G P → EG := fun y ↦ ξ.val y 0 with hf
  -- The orbit `γ : u ↦ x · exp(u ζ)` is an integral curve of `ζ♯` through `x`.
  set γ : ℝ → ManifoldTotalSpace G P := fun u ↦ op (mulInvariantExp (u • ζ)) • x with hγdef
  have hγ0 : γ 0 = x := by simp [hγdef]
  have hγ : HasMFDerivAt 𝓘(ℝ) (IB.prod IG) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (IB.prod IG) ζ (γ 0))) :=
    isMIntegralCurve_op_mulInvariantExp_smul (IB := IB) ζ x 0
  have hcomp := ((SmoothForm.contMDiff_apply_zero ξ (γ 0)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ
  have h₁ : HasDerivAt (f ∘ γ) (mfderiv (IB.prod IG) 𝓘(ℝ, EG) f (γ 0)
      (rightFundamentalVectorField (IB.prod IG) ζ (γ 0)) : EG) 0 := by
    refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 hcomp).congr_fderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    -- Both sides are `df (1 • ζ♯) = 1 • df ζ♯`, read through the tangent spaces of `ℝ` and `EG`.
    exact (congrArg (mfderiv (IB.prod IG) 𝓘(ℝ, EG) f (γ 0)) (one_smul ℝ _)).trans
      (one_smul ℝ _).symm
  rw [hγ0] at h₁
  -- Along the orbit, `ξ` is `Ad(exp(-u ζ)) ξ(x)`, with velocity `[-ζ, ξ(x)]` at `u = 0`.
  have hfγ : f ∘ γ = fun u ↦
      Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (G := G) (u • -ζ)) (f x) := by
    funext u
    have h := hξ.apply_mfderiv_op_smul (mulInvariantExp (u • ζ)) x 0
    rw [show (fun i : Fin 0 ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦
        op (mulInvariantExp (I := IG) (G := G) (u • ζ)) • y) x ((0 : Fin 0 → _) i)) = 0 from
      Subsingleton.elim _ _] at h
    simp only [comp_apply, hγdef, hf]
    rw [h, smul_neg, mulInvariantExp_neg]
    exact (Lie.tangentAd_apply _ _).symm
  rw [hfγ] at h₁
  exact (h₁.unique (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G)
    (-ζ) (f x))).trans ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
      ((neg_lie _ _).trans (congrArg Neg.neg (hβ _ _).symm)))

end IsAdTensorialForm

namespace IsConnectionForm

variable [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- **The covariant derivative of a tensorial zero-form is tensorial**: for a connection form `A`
and an equivariant map `ξ : P → 𝔤`, the one-form `d_A ξ = dξ + [A, ξ]` vanishes on vertical
vectors, since `dξ(ζ♯) = -[ζ, ξ]` and `A(ζ♯) = ζ`, and it is equivariant. -/
theorem isAdTensorialForm_gaugeCovariantDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ) :
    IsAdTensorialForm (gaugeCovariantDeriv β A ξ) := by
  refine .of_mpullback_op_smul (fun x v i ζ ↦ ?_) fun g ↦ ?_
  · rw [show update v i (rightFundamentalVectorField (IB.prod IG) ζ x) =
        ![rightFundamentalVectorField (IB.prod IG) ζ x] from
      funext fun j ↦ by rw [Subsingleton.elim j i, update_self, Subsingleton.elim i 0]; rfl,
      gaugeCovariantDeriv_val, hξ.mextDeriv_apply_rightFundamentalVectorField hβ,
      hA.apply_rightFundamentalVectorField, neg_add_cancel]
  · have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    rw [mpullback_gaugeCovariantDeriv, hA.mpullback_op_smul, hξ.mpullback_op_smul,
      mapCoeff_gaugeCovariantDeriv β β _ (adjointContinuousLinearMap_apply_apply hβ g⁻¹)]

/-- **The covariant derivative of a tensorial one-form is tensorial**: for a connection form `A`
and a tensorial one-form `b`, `d_A b = F_(A + b) - F_A - ½ [b ∧ b]` is a combination of tensorial
two-forms. -/
theorem isAdTensorialForm_gaugeCovariantExtDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hb : IsAdTensorialForm b) :
    IsAdTensorialForm (gaugeCovariantExtDeriv β A b) := by
  have hskew (a c : GroupLieAlgebra IG G) : β a c = -β c a :=
    (hβ a c).trans ((lie_skew a c).symm.trans (congrArg Neg.neg (hβ c a).symm))
  have h := gaugeCurvature_add_smul β hskew A b 1
  rw [one_smul, one_smul] at h
  have hd : gaugeCovariantExtDeriv β A b = gaugeCurvature β (A + b) - gaugeCurvature β A -
      (1 ^ 2 / 2 : ℝ) • SmoothForm.wedgeWith β b b := by
    rw [h]
    abel
  rw [hd]
  exact ((((hA.add_isAdTensorialForm hb).isAdTensorialForm_gaugeCurvature hβ).sub
    (hA.isAdTensorialForm_gaugeCurvature hβ)).sub ((hb.wedgeWith hβ hb).smul _))

end IsConnectionForm

/-! ### The covariant derivatives and the bracket on tensorial forms -/

section Bundled

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {k l : ℕ}

/-- The **bracket of tensorial forms** `(η, η') ↦ [η ∧ η']`, the paired wedge by the bracket of the
Lie algebra, as a bilinear map of the spaces of tensorial forms. -/
def adBracket :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG l →ₗ[ℝ]
      adTensorialForms G P IB IG (k + l) :=
  LinearMap.mk₂ ℝ (fun η η' ↦ ⟨SmoothForm.wedgeWith β (η : SmoothForm _ _ EG k) η',
      mem_adTensorialForms.2 ((mem_adTensorialForms.1 η.property).wedgeWith hβ
        (mem_adTensorialForms.1 η'.property))⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))

@[simp]
theorem coe_adBracket (η : adTensorialForms G P IB IG k) (η' : adTensorialForms G P IB IG l) :
    (adBracket hβ η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + l)) =
      SmoothForm.wedgeWith β (η : SmoothForm _ _ EG k) η' :=
  (rfl)

variable [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- The **covariant derivative** `ξ ↦ d_A ξ` of a connection form `A` on tensorial zero-forms, the
sections of the adjoint bundle. -/
def adCovariantDeriv (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 0 →ₗ[ℝ] adTensorialForms G P IB IG 1 :=
  (gaugeCovariantDeriv β A).restrict fun _ hξ ↦ mem_adTensorialForms.2
    (hA.isAdTensorialForm_gaugeCovariantDeriv hβ (mem_adTensorialForms.1 hξ))

omit [IB.Boundaryless] in
@[simp]
theorem coe_adCovariantDeriv (hA : IsConnectionForm A) (ξ : adTensorialForms G P IB IG 0) :
    (adCovariantDeriv hβ hA ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
      gaugeCovariantDeriv β A ξ :=
  (rfl)

/-- The **covariant exterior derivative** `b ↦ d_A b` of a connection form `A` on tensorial
one-forms. -/
def adCovariantExtDeriv (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 1 →ₗ[ℝ] adTensorialForms G P IB IG 2 :=
  (gaugeCovariantExtDeriv β A).restrict fun _ hb ↦ mem_adTensorialForms.2
    (hA.isAdTensorialForm_gaugeCovariantExtDeriv hβ (mem_adTensorialForms.1 hb))

@[simp]
theorem coe_adCovariantExtDeriv (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    (adCovariantExtDeriv hβ hA b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      gaugeCovariantExtDeriv β A b :=
  (rfl)

end Bundled

end TauCeti.PrincipalBundle
