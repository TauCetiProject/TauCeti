/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Lie.Exponential.MaurerCartan
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Leibniz
import TauCeti.Geometry.Manifold.FiberBundle.Principal.InfinitesimalEquivariance

/-!
# Covariant derivatives of tensorial forms

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤` and
bracket `β`. The covariant derivatives `d_A ξ = dξ + [A, ξ]` of a `𝔤`-valued function
(`TauCeti.gaugeCovariantDeriv`) and `d_A α = dα + [A ∧ α]` of a `𝔤`-valued `k`-form
(`TauCeti.gaugeCovariantExtDeriv`) are defined on the total space. This file shows that they map
tensorial forms of type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) to tensorial forms, so
that they are the covariant derivatives `Ωᵏ(B; ad P) → Ωᵏ⁺¹(B; ad P)` of the adjoint bundle. For
the trivial bundle and `k = 0, 1` these are the maps `ξ ↦ d_A ξ` and `b ↦ d_A b` whose interplay
with the Atiyah–Bott form gives the moment map equation of the gauge action.

* **Brackets.** The paired wedge `[η ∧ η']` of two tensorial forms by the bracket is tensorial
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`): it is horizontal, and `Ad(g⁻¹)`
  preserves brackets.
* **Infinitesimal equivariance of functions.** A tensorial zero-form, an equivariant map
  `ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, satisfies `dξ(ζ♯) = -[ζ, ξ]`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`): along
  the integral curve `u ↦ x · exp(u ζ)` of `ζ♯` it is `Ad(exp(-u ζ)) ξ(x)`, whose velocity at `0`
  is `[-ζ, ξ(x)]`.
* **Infinitesimal equivariance of forms.** A tensorial `k`-form `η` satisfies
  `dη(ζ♯, v) = -[ζ, η(v)]`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_vecCons_rightFundamentalVectorField`):
  the contraction `ι_{ζ♯} η` vanishes, so by Cartan's formula this is the Lie derivative
  `L_{ζ♯} η = -[ζ, η]`.
* **The covariant derivative of functions.** Hence `d_A ξ (ζ♯) = -[ζ, ξ] + [A(ζ♯), ξ] = 0`, and
  `d_A ξ` is equivariant because pullbacks and `Ad(g⁻¹)` commute with covariant derivatives
  (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`).
* **The covariant derivative of forms.** In the same way
  `d_A η (ζ♯, v) = -[ζ, η(v)] + [A(ζ♯), η(v)] = 0` for a tensorial `k`-form `η`, and `d_A η` is
  equivariant, so it is tensorial
  (`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`).
* **The paired Leibniz rule.** For a bilinear form `κ` on `𝔤` invariant under the adjoint action,
  `d κ(η ∧ η')_B = κ(d_A η ∧ η')_B + (-1)^k κ(η ∧ d_A η')_B` on the base, for a tensorial `k`-form
  `η` and a tensorial `l`-form `η'` (`TauCeti.PrincipalBundle.mextDerivₗ_adPairing`).
* **The infinitesimal gauge action.** For a `𝔤`-valued function `ξ` on the total space, the maps
  `x ↦ exp(t ξ(x))` are gauge functions when `ξ` is tensorial
  (`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`, applied to `t • ξ`). The map
  `Φ_t : x ↦ x · exp(t ξ(x))`, a gauge transformation when `ξ` is tensorial, pulls a connection
  form back to
  `Φ_t^* A = Ad(exp(-t ξ)) A + exp(t ξ)^* θ`, for the left Maurer–Cartan form `θ`. The first term
  has velocity `-[ξ, A] = [A, ξ]` at `t = 0` and the second the differential `dξ`
  (`TauCeti.hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm`), so
  `d/dt|_(t=0) Φ_t^* A = d_A ξ`
  (`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`). For the left
  action `g · A = Φ_(g⁻¹)^* A` the generator of `ξ` is therefore `-d_A ξ`
  (`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`), the
  generator of the curvature moment map in
  `TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle`.

## Main definitions

* `TauCeti.PrincipalBundle.adBracket hβ`: the bracket `[η ∧ η']` of tensorial forms.
* `TauCeti.PrincipalBundle.adCurvature hβ hA`: the curvature `F_A` as a tensorial two-form.
* `TauCeti.PrincipalBundle.adCovariantDeriv hβ hA`,
  `TauCeti.PrincipalBundle.adCovariantExtDeriv hβ hA`: the covariant derivatives `d_A` on tensorial
  zero-forms and on tensorial forms of every degree.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`: brackets of tensorial forms are
  tensorial.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`:
  `dξ(ζ♯) = -[ζ, ξ]` for a tensorial zero-form `ξ`.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_vecCons_rightFundamentalVectorField`:
  `dη(ζ♯, v) = -[ζ, η(v)]` for a tensorial form `η` of any degree.
* `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`,
  `TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`: the
  covariant derivatives of tensorial forms are tensorial.
* `TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv`,
  `TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`: gauge naturality of the covariant
  derivatives, `Φ_u^* (d_A η) = d_(Φ_u^* A) (Φ_u^* η)` in every degree.
* `TauCeti.PrincipalBundle.adBracket_gaugePullback`: `[Φ_u^* η ∧ Φ_u^* η'] = Φ_u^* [η ∧ η']`.
* `TauCeti.PrincipalBundle.adCurvature_mpullback_gaugeMap`: the curvature of `Φ_u^* A` is
  `Φ_u^* F_A`.
* `TauCeti.PrincipalBundle.adCurvature_add_gaugePullback_sub_adCurvature`: the residual curvature
  `F_{A + η} - F_A` is gauge covariant.
* `TauCeti.PrincipalBundle.adCurvature_add_smul`: the curvature along a line of connections,
  `F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`.
* `TauCeti.PrincipalBundle.mextDerivₗ_adPairing`: the paired Leibniz rule
  `d κ(η ∧ η')_B = κ(d_A η ∧ η')_B + (-1)^k κ(η ∧ d_A η')_B` on the base, in all degrees.
* `TauCeti.PrincipalBundle.adPairing_adCovariantExtDeriv`: the covariant Leibniz rule
  `κ(d_A b, ξ)_B = d κ(b, ξ)_B + κ(-d_A ξ ∧ b)_B` for a one-form `b`, a section `ξ` and a
  symmetric `κ`.
* `TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`,
  `TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`: the
  infinitesimal gauge action is `d_A ξ` for the right action and `-d_A ξ` for the left action.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the exterior covariant derivative of tensorial forms).
* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer
  (1993), §§11.5 and 11.13.
* D. S. Freed, *Classical Chern–Simons theory, part 1*, Adv. Math. 113 (1995), §1.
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
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-! ### The bracket of tensorial forms -/

section Bracket

variable [CompleteSpace EG]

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
      SmoothForm.mapCoeff_wedgeWith β β _ _ _
        (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹)]

end IsAdTensorialForm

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

/-- **The bracket under the gauge action**: `[Φ_u^* η ∧ Φ_u^* η'] = Φ_u^* [η ∧ η']`. -/
@[simp]
theorem adBracket_gaugePullback (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG k)
    (η' : adTensorialForms G P IB IG l) :
    adBracket hβ (gaugePullback u η) (gaugePullback u η') = gaugePullback u (adBracket hβ η η') :=
  Subtype.ext <| by simp only [coe_adBracket, coe_gaugePullback, SmoothForm.mpullback_wedgeWith]

end Bracket

variable [FiniteDimensional ℝ EG]

namespace IsAdTensorialForm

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
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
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
    have h := hξ.apply_op_smul_zero (mulInvariantExp (u • ζ)) x
    simp only [comp_apply, hγdef, hf]
    rw [h, smul_neg, mulInvariantExp_neg]
    exact (Lie.tangentAd_apply _ _).symm
  rw [hfγ] at h₁
  exact (h₁.unique (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G)
    (-ζ) (f x))).trans ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
      ((neg_lie _ _).trans (congrArg Neg.neg (hβ _ _).symm)))

/-- **Infinitesimal equivariance of a tensorial form.** The exterior derivative of a tensorial
`k`-form `η` on a fundamental vector field `ζ♯` and tangent vectors `v` is
`dη(ζ♯, v) = -[ζ, η(v)]`. -/
theorem mextDeriv_apply_vecCons_rightFundamentalVectorField
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {k : ℕ}
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    (x : ManifoldTotalSpace G P) (ζ : GroupLieAlgebra IG G)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    mextDeriv η.val x (Matrix.vecCons (rightFundamentalVectorField (IB.prod IG) ζ x) v) =
      -β ζ (η.val x v) := by
  cases k with
  | zero =>
    -- The empty family `v` is `![]` on the left and `0` on the right.
    have h₁ : mextDeriv η.val x (Matrix.vecCons (rightFundamentalVectorField (IB.prod IG) ζ x) v) =
        mextDeriv η.val x ![rightFundamentalVectorField (IB.prod IG) ζ x] := by
      rw [Subsingleton.elim v ![]]
    have h₂ : η.val x v = η.val x 0 := by rw [Subsingleton.elim v 0]
    rw [h₁, h₂]
    exact hη.mextDeriv_apply_rightFundamentalVectorField hβ x ζ
  | succ k =>
    -- The contraction `ι_{ζ♯} η` vanishes, as `η` is horizontal.
    have hι : RoughForm.interior (F := EG) (rightFundamentalVectorField (IB.prod IG) ζ) η.val =
        0 := by
      refine funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
      refine (RoughForm.interior_apply (F := EG) _ η.val y w).trans ?_
      have h := hη.apply_update_rightFundamentalVectorField y
        (Matrix.vecCons (rightFundamentalVectorField (IB.prod IG) ζ y) w) 0 ζ
      exact (congrArg (η.val y) (update_eq_self 0
        (Matrix.vecCons (rightFundamentalVectorField (IB.prod IG) ζ y) w)).symm).trans h
    have hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
        (fun y ↦ (rightFundamentalVectorField (IB.prod IG) ζ y :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x :=
      ((contMDiff_rightFundamentalVectorField (n := ∞) (m := 1) (by simp) ζ) x).mdifferentiableAt
        one_ne_zero
    -- Cartan's formula: `L_{ζ♯} η = ι_{ζ♯} dη`.
    have hcartan := mlieDerivForm_eq_interior_mextDeriv_add_apply (η.mdifferentiableAt x) hV
    rw [hι, mextDeriv_zero, Pi.zero_apply, add_zero] at hcartan
    exact (RoughForm.interior_apply (F := EG) _ (mextDeriv η.val) x v).symm.trans
      ((DFunLike.congr_fun hcartan.symm v).trans
        (mlieDerivForm_rightFundamentalVectorField_apply hβ hη.apply_mfderiv_op_smul x ζ v))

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
      funext fun j ↦ by rw [Subsingleton.elim j i, update_self, Subsingleton.elim i 0,
        Matrix.cons_val_zero],
      gaugeCovariantDeriv_val, hξ.mextDeriv_apply_rightFundamentalVectorField hβ,
      hA.apply_rightFundamentalVectorField, neg_add_cancel]
  · rw [mpullback_gaugeCovariantDeriv, hA.mpullback_op_smul, hξ.mpullback_op_smul,
      mapCoeff_gaugeCovariantDeriv β β _ (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹)]

/-- **The covariant derivative of a tensorial form is tensorial**: for a connection form `A` and a
tensorial `k`-form `η`, the form `d_A η = dη + [A ∧ η]` vanishes on vertical vectors, since
`dη(ζ♯, v) = -[ζ, η(v)]` and `A(ζ♯) = ζ`, and it is equivariant. -/
theorem isAdTensorialForm_gaugeCovariantExtDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) {k : ℕ}
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η) :
    IsAdTensorialForm (gaugeCovariantExtDeriv β A η) := by
  refine .of_mpullback_op_smul (fun x v i ζ ↦ ?_) fun g ↦ ?_
  · -- Up to a sign, the fundamental vector is the first argument.
    have hi := AlternatingMap.map_insertNth
      ((gaugeCovariantExtDeriv β A η).val x).toAlternatingMap i
      (rightFundamentalVectorField (IB.prod IG) ζ x) (Fin.removeNth i v)
    rw [Fin.insertNth_removeNth] at hi
    refine hi.trans (smul_eq_zero_of_right _ ?_)
    refine (gaugeCovariantExtDeriv_val_vecCons β A η
      (fun w j ↦ hη.apply_update_rightFundamentalVectorField x w j ζ) (Fin.removeNth i v)).trans ?_
    rw [hη.mextDeriv_apply_vecCons_rightFundamentalVectorField hβ,
      hA.apply_rightFundamentalVectorField, neg_add_cancel]
  · rw [mpullback_gaugeCovariantExtDeriv, hA.mpullback_op_smul, hη.mpullback_op_smul,
      mapCoeff_gaugeCovariantExtDeriv β β _
        (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹)]

end IsConnectionForm

/-! ### The covariant derivatives on tensorial forms -/

section Bundled

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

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

omit [IB.Boundaryless] in
/-- **The covariant derivative is gauge natural**: `Φ_u^* (d_A ξ) = d_(Φ_u^* A) (Φ_u^* ξ)` for a
section `ξ` of the adjoint bundle. -/
theorem gaugePullback_adCovariantDeriv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (adCovariantDeriv hβ hA ξ) =
      adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantDeriv, coe_adCovariantDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantDeriv β _ _ A ξ

omit [IB.Boundaryless] in
/-- A section of the adjoint bundle lies in `H⁰_A(ad P) = ker (d_A : Ω⁰(B; ad P) → Ω¹(B; ad P))`
exactly when `d_A ξ = 0` as a form on the total space. -/
theorem mem_ker_adCovariantDeriv_iff (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) ↔ gaugeCovariantDeriv β A ξ = 0 := by
  rw [LinearMap.mem_ker, ← coe_adCovariantDeriv hβ hA]
  exact ZeroMemClass.coe_eq_zero.symm

/-- The **curvature** `F_A` of a connection form `A`, as a tensorial two-form
(`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`). -/
def adCurvature (hA : IsConnectionForm A) : adTensorialForms G P IB IG 2 :=
  ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩

@[simp]
theorem coe_adCurvature (hA : IsConnectionForm A) :
    (adCurvature hβ hA : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      gaugeCurvature β A :=
  (rfl)

/-- **The curvature under the gauge action**: the curvature of `Φ_u^* A` is `Φ_u^* F_A`. -/
@[simp]
theorem adCurvature_mpullback_gaugeMap (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    adCurvature hβ (hA.mpullback_gaugeMap u.property) = gaugePullback u (adCurvature hβ hA) :=
  Subtype.ext <| by
    rw [coe_adCurvature, coe_gaugePullback, coe_adCurvature]
    exact (mpullback_gaugeCurvature β _ _ A).symm

/-- **The residual curvature is gauge covariant**: `F_{Φ_u^* A + Φ_u^* η} - F_{Φ_u^* A}` is
`Φ_u^* (F_{A + η} - F_A)` for a tensorial one-form `η`. -/
theorem adCurvature_add_gaugePullback_sub_adCurvature (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG 1) :
    adCurvature hβ ((hA.mpullback_gaugeMap u.property).add_isAdTensorialForm
        (mem_adTensorialForms.1 (gaugePullback u η).property)) -
      adCurvature hβ (hA.mpullback_gaugeMap u.property) =
      gaugePullback u (adCurvature hβ (hA.add_isAdTensorialForm
        (mem_adTensorialForms.1 η.property)) - adCurvature hβ hA) := by
  rw [map_sub, ← adCurvature_mpullback_gaugeMap, ← adCurvature_mpullback_gaugeMap]
  simp only [coe_gaugePullback, map_add]

/-- The **covariant exterior derivative** `η ↦ d_A η` of a connection form `A` on tensorial
`k`-forms, the `k`-forms with values in the adjoint bundle. -/
def adCovariantExtDeriv {k : ℕ} (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG (k + 1) :=
  (gaugeCovariantExtDeriv β A).restrict fun _ hη ↦ mem_adTensorialForms.2
    (hA.isAdTensorialForm_gaugeCovariantExtDeriv hβ (mem_adTensorialForms.1 hη))

@[simp]
theorem coe_adCovariantExtDeriv {k : ℕ} (hA : IsConnectionForm A)
    (η : adTensorialForms G P IB IG k) :
    (adCovariantExtDeriv hβ hA η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + 1)) =
      gaugeCovariantExtDeriv β A η :=
  (rfl)

/-- **The covariant exterior derivative is gauge natural**:
`Φ_u^* (d_A η) = d_(Φ_u^* A) (Φ_u^* η)` for a tensorial form `η` of any degree. -/
theorem gaugePullback_adCovariantExtDeriv {k : ℕ} (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG k) :
    gaugePullback u (adCovariantExtDeriv hβ hA η) =
      adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u η) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantExtDeriv β _ _ A η.val

/-- In degree `0` the covariant exterior derivative on tensorial forms is the covariant derivative
of sections of the adjoint bundle. -/
@[simp]
theorem adCovariantExtDeriv_eq_adCovariantDeriv (hA : IsConnectionForm A) :
    adCovariantExtDeriv (k := 0) hβ hA = adCovariantDeriv hβ hA :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| by
    rw [coe_adCovariantExtDeriv, coe_adCovariantDeriv,
      gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv]

/-- **The curvature along a line of connections**, as tensorial two-forms:
`F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`. -/
theorem adCurvature_add_smul (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1)
    (t : ℝ) :
    adCurvature hβ (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) =
      adCurvature hβ hA + t • adCovariantExtDeriv hβ hA b + (t ^ 2 / 2) • adBracket hβ b b := by
  refine Subtype.ext ?_
  rw [coe_adCurvature, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, coe_adCurvature, coe_adCovariantExtDeriv, coe_adBracket]
  exact gaugeCurvature_add_smul β (Lie.skew_of_eq_lie hβ) A b t

/-- **The paired Leibniz rule on the base.** For a bilinear form `κ` on the Lie algebra invariant
under the adjoint action, a tensorial `k`-form `η` and a tensorial `l`-form `η'`,
`d κ(η ∧ η')_B = κ(d_A η ∧ η')_B + (-1)^k κ(η ∧ d_A η')_B`, the terms on the right transported from
degrees `k + 1 + l` and `k + (l + 1)` to degree `k + l + 1`. It is the descent of the paired Leibniz
rule `TauCeti.mextDerivₗ_wedgeWith_of_invariant` on the total space. -/
theorem mextDerivₗ_adPairing {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hA : IsConnectionForm A) {k l : ℕ} (η : adTensorialForms G P IB IG k)
    (η' : adTensorialForms G P IB IG l) :
    mextDerivₗ IB (k + l) (adPairing κ hκ η η') =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q)
          (show k + 1 + l = k + l + 1 by omega)
          (adPairing κ hκ (adCovariantExtDeriv hβ hA η) η') +
        (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q)
          (show k + (l + 1) = k + l + 1 by omega)
          (adPairing κ hκ η (adCovariantExtDeriv hβ hA η')) := by
  -- The infinitesimal invariance `κ([a, u], w) + κ(u, [a, w]) = 0` of `κ`.
  have hκβ (a u w : EG) : κ (β a u) w + κ u (β a w) = 0 := by
    rw [show β a u = -β u a from Lie.skew_of_eq_lie hβ a u, map_neg, _root_.neg_apply,
      Lie.apply_bracket_apply_of_adjoint_invariant hβ hκ, neg_add_cancel]
  -- Pullback to the total space is injective, and turns the pairings into paired wedges.
  have hinj : Injective (SmoothForm.mpullback (F := ℝ) (k := k + l + 1) (proj G P)
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)) :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).mpullback_injective
      (ManifoldTotalSpace.proj_surjective G P)
  refine hinj ?_
  simp only [map_add, map_smul, SmoothForm.mpullback_cast, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_proj_adPairing, coe_adCovariantExtDeriv]
  exact mextDerivₗ_wedgeWith_of_invariant β κ hκβ A (η : SmoothForm _ _ EG k)
    (η' : SmoothForm _ _ EG l)

/-- **The covariant Leibniz rule on the base**: for a symmetric bilinear form `κ` invariant under
the adjoint action, `κ(d_A b, ξ)_B = d κ(b, ξ)_B + κ(-d_A ξ ∧ b)_B`: the case `k = 1`, `l = 0` of
`TauCeti.PrincipalBundle.mextDerivₗ_adPairing`, with the last pairing swapped by the symmetry of
`κ`. -/
theorem adPairing_adCovariantExtDeriv {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    adPairing κ hκ (adCovariantExtDeriv hβ hA b) ξ =
      mextDerivₗ IB 1 (adPairing κ hκ b ξ) + adPairing κ hκ (-adCovariantDeriv hβ hA ξ) b := by
  -- The paired Leibniz rule for `k = 1` and `l = 0`, where the degree transports are trivial.
  have h := mextDerivₗ_adPairing hβ hκ hA b ξ
  rw [adCovariantExtDeriv_eq_adCovariantDeriv,
    adPairing_swap hκs (adCovariantDeriv hβ hA ξ) b] at h
  simp only [LinearEquiv.cast_apply, cast_eq] at h
  rw [h, map_neg, LinearMap.neg_apply]
  module

end Bundled

/-! ### The infinitesimal gauge action -/

section Infinitesimal

variable [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- **The infinitesimal gauge action is the covariant derivative.** For a connection form `A` and a
smooth `𝔤`-valued function `ξ` on the total space, the maps `Φ_t : x ↦ x · exp(t ξ(x))` move `A`
with velocity `d_A ξ = dξ + [A, ξ]` at `t = 0`: `d/dt|_(t=0) (Φ_t^* A)(v) = (d_A ξ)(v)`. When `ξ`
is tensorial, the `Φ_t` are gauge transformations
(`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`, applied to `t • ξ`). -/
theorem hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A).val
          x ![v])
      ((gaugeCovariantDeriv β A ξ).val x ![v]) 0 := by
  set X : GroupLieAlgebra IG G := ξ.val x 0
  set w : GroupLieAlgebra IG G := A.val x ![v]
  -- `Φ_t^* A = Ad(exp(t ξ)⁻¹) A + exp(t ξ)^* θ`, for the left Maurer–Cartan form `θ`.
  have hsplit (t : ℝ) := hA.mpullback_gaugeMap_apply_sub_mpullback_apply
    ((t • ξ).contMDiff_apply_zero.mulInvariantExp (G := G)) x v
  -- The adjoint term has velocity `ad(-X) w = [w, X]`.
  -- The values are read in the model space `EG` of the Lie algebra, as in `hsplit`.
  have had : HasDerivAt (fun t : ℝ ↦ show EG from Lie.adjointContinuousLinearMap (I := IG)
      (mulInvariantExp (I := IG) (G := G) (t • X))⁻¹ w) (β w X) 0 := by
    have h := Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G) (-X) w
    simp only [smul_neg, mulInvariantExp_neg, Lie.tangentAd_apply] at h
    exact h.congr_deriv ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
      ((neg_lie _ _).trans ((lie_skew _ _).trans (hβ _ _).symm)))
  -- The Maurer–Cartan term has velocity `dξ`.
  have hmc := hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm (I := IG) (G := G)
    ξ.contMDiff_apply_zero x v
  refine ((had.add hmc).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun t ↦ sub_eq_iff_eq_add.1 (hsplit t))
  rw [gaugeCovariantDeriv_val, ← mextDerivₗ_apply (I := IB.prod IG) 0 ξ, mextDerivₗ_zero_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact add_comm _ _

omit [IB.Boundaryless] in
/-- **The infinitesimal generator of the left gauge action** is `ξ_A = -d_A ξ`. With the left
convention `g · A = Φ_(g⁻¹)^* A`, the maps `g_t = exp(t ξ)` move a connection form `A` with
velocity `-d_A ξ` at `t = 0`: `d/dt|_(t=0) (Φ_(g_t⁻¹)^* A)(v) = -(d_A ξ)(v)`. When `ξ` is
tensorial, the `g_t` are gauge functions
(`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`, applied to `t • ξ`). -/
theorem hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ (mulInvariantExp (I := IG) (G := G)
          (t • ξ.val y 0 : GroupLieAlgebra IG G))⁻¹)
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp.inv) A).val
          x ![v])
      (-(gaugeCovariantDeriv β A ξ).val x ![v]) 0 := by
  have h := hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul hβ hA (-ξ) x v
  rw [map_neg] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  refine congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 ↦ φ.val x ![v])
    (SmoothForm.mpullback_congr _ _ (congrArg gaugeMap (funext fun y ↦ ?_)) A)
  -- `exp(t X)⁻¹ = exp(t (-X))`, stated in the Lie algebra rather than in the fibres of the trivial
  -- bundle where the values of `ξ` live.
  have key : ∀ X : GroupLieAlgebra IG G,
      (mulInvariantExp (I := IG) (G := G) (t • X))⁻¹ = mulInvariantExp (t • -X) := fun X ↦ by
    rw [smul_neg, mulInvariantExp_neg]
  exact key _

end Infinitesimal

end TauCeti.PrincipalBundle
