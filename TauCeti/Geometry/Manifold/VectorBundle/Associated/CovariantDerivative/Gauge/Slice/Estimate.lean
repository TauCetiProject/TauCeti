/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Analysis.Normed.Operator.AffineExponential.Estimate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential

/-!
# The gauge transform of a small one-form by a small section

Let `Θ` be a connection form on a principal bundle `P → M` whose structure group has an
`Ad`-invariant inner product on its Lie algebra. For sections `ζ`, `ρ` of `ad(P)` with `ρ` parallel,
and a one-form `η` with values in `ad(P)`, this file compares the one-forms
`exp(ζ) · η = Φ_{exp ζ}^* (Θ + η) - Θ` and `exp(ρ) · η`. In a frame, `exp(ζ) · η` is the time-one
flow of `a ↦ d_Θ ζ + [a, ζ]` at `η`
(`TauCeti.AssociatedBundle.expGaugeTransform_apply`), so at every point

`|exp(ζ) · η - exp(ρ) · η - d_Θ ζ| ≤ C (|ζ - ρ| |η| + |ζ| |d_Θ ζ|)`

for small `ζ` and `ρ`, with a constant which depends only on the structure group
(`TauCeti.AssociatedBundle.exists_forall_norm_expGaugeTransform_sub_sub_le`).

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (slices for the action of the gauge group on connections).
-/

public section

noncomputable section

open Bundle Manifold TauCeti
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {M : Type*} [TopologicalSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB M]
  [IsManifold IB ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

/-- **The transform by `exp ζ` relative to `Θ`, in closed form.** On the total space,
`Φ_{exp ζ}^* (Θ + η) - Θ` is at every vector `v` the image of `η(v)` under the time-one flow of the
affine vector field `a ↦ d_Θ ζ(v) + [a, ζ]`. -/
theorem expGaugeTransform_apply (ζ : adTensorialForms G P IB IG 0)
    (η : adTensorialForms G P IB IG 1) (y : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) y) :
    (expGaugeTransform hΘ ζ η).val.val y ![v] =
      ContinuousLinearMap.affineExp (β.flip (ζ.val.val y 0))
        ((adCovariantDeriv hβ hΘ ζ).val.val y ![v]) (η.val.val y ![v]) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have := FiniteDimensional.completeSpace ℝ EG
  have h := (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 ζ.property) y v
  have h' : (expGaugeTransform hΘ ζ η).val.val y ![v] =
      ContinuousLinearMap.affineExp (β.flip (ζ.val.val y 0)) (mextDeriv ζ.val.val y ![v])
        ((Θ + η.val).val y ![v]) - Θ.val y ![v] := by
    rw [coe_expGaugeTransform, ← h]
    rfl
  rw [h', ContinuousLinearMap.affineExp_eq_add, ContinuousLinearMap.affineExp_eq_add,
    coe_adCovariantDeriv, gaugeCovariantDeriv_val]
  simp only [Submodule.coe_add, Pi.add_apply, add_apply, map_add, ContinuousLinearMap.flip_apply]
  abel

variable [IsIsometricSMul G (AdjointModule IG G)]

omit [IG.Boundaryless] [FiniteDimensional ℝ EG] in
/-- The class `[p, X]` in the adjoint bundle has the norm of the Lie algebra element `X`. -/
private theorem norm_mk_of {x : M} (p : P x) (X : EG) :
    ‖mk G p (AdjointModule.of (I := IG) (G := G) X)‖ = ‖X‖ := by
  have h := AdjointModule.inner_of (I := IG) (G := G) X X
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (norm_mk p _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h)

omit [IG.Boundaryless] in
/-- The norm of a section of the adjoint bundle is that of its equivariant function. -/
theorem norm_adTensorialZeroFormsEquivSection_apply (ζ : adTensorialForms G P IB IG 0) {x : M}
    (p : P x) :
    ‖adTensorialZeroFormsEquivSection ζ x‖ =
      ‖ζ.val.val (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) 0‖ := by
  rw [adTensorialZeroFormsEquivSection_apply_eq_mk ζ p]
  exact norm_mk_of p _

omit [IG.Boundaryless] in
/-- The norm of a one-form with values in the adjoint bundle, at the projection of a tangent vector
of the total space, is that of its equivariant form. -/
theorem norm_adTensorialOneFormsEquivSection_apply_mfderiv (η : adTensorialForms G P IB IG 1)
    {x : M} (p : P x) (v : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) :
    ‖adTensorialOneFormsEquivSection η x (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P)
        (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) v)‖ =
      ‖η.val.val (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) ![v]‖ := by
  rw [adTensorialOneFormsEquivSection_apply_mfderiv η p]
  exact norm_mk_of p _

omit [IG.Boundaryless] in
/-- The norm of a one-form with values in the adjoint bundle, at the projection of a tangent vector
of the total space at `y`, is that of its equivariant form. This is
`TauCeti.AssociatedBundle.norm_adTensorialOneFormsEquivSection_apply_mfderiv` at a point `y` which
is not given as a point of a fibre. -/
theorem norm_adTensorialOneFormsEquivSection_proj_apply_mfderiv (η : adTensorialForms G P IB IG 1)
    (y : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) y) :
    ‖adTensorialOneFormsEquivSection η (ManifoldTotalSpace.proj G P y)
        (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) y v)‖ = ‖η.val.val y ![v]‖ := by
  rw [adTensorialOneFormsEquivSection_proj_apply_mfderiv]
  exact norm_mk_of _ _

/-- **The transforms by a small section and by a small parallel section.** There are constants `C`
and `r > 0` such that for sections `ζ` and `ρ` of the adjoint bundle with norms less than `r` and
with `ρ` parallel, and every one-form `η`,
`|exp(ζ) · η - exp(ρ) · η - d_Θ ζ| ≤ C (|ζ - ρ| |η| + |ζ| |d_Θ ζ|)` at every tangent vector. -/
theorem exists_forall_norm_expGaugeTransform_sub_sub_le :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (ζ ρ : adTensorialForms G P IB IG 0)
      (η : adTensorialForms G P IB IG 1) (x : M) (w : TangentSpace IB x),
      adCovariantDeriv hβ hΘ ρ = 0 →
      ‖adTensorialZeroFormsEquivSection ζ x‖ < r → ‖adTensorialZeroFormsEquivSection ρ x‖ < r →
      ‖adTensorialOneFormsEquivSection (expGaugeTransform hΘ ζ η - expGaugeTransform hΘ ρ η -
          adCovariantDeriv hβ hΘ ζ) x w‖ ≤
        C * (‖adTensorialZeroFormsEquivSection (ζ - ρ) x‖ *
            ‖adTensorialOneFormsEquivSection η x w‖ +
          ‖adTensorialZeroFormsEquivSection ζ x‖ *
            ‖adTensorialOneFormsEquivSection (adCovariantDeriv hβ hΘ ζ) x w‖) := by
  have := FiniteDimensional.completeSpace ℝ EG
  obtain ⟨C, r, hC, hr, h⟩ :=
    ContinuousLinearMap.exists_forall_norm_affineExp_sub_affineExp_sub_le (Y := EG)
  let K := ‖β.flip‖ + 1
  have hK : 0 < K := by positivity
  have hflip (z : EG) : ‖β.flip z‖ ≤ K * ‖z‖ := (β.flip.le_opNorm z).trans (by gcongr; simp [K])
  refine ⟨C * K, r / K, by positivity, by positivity, fun ζ ρ η x w hρ hζx hρx ↦ ?_⟩
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  obtain ⟨v, rfl⟩ := isRegularPoint_iff.1 (ManifoldTotalSpace.isRegularPoint_proj IB IG
    (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) w
  simp only [norm_adTensorialZeroFormsEquivSection_apply _ p,
    norm_adTensorialOneFormsEquivSection_apply_mfderiv, lt_div_iff₀' hK] at hζx hρx ⊢
  generalize ManifoldTotalSpace.homeomorph G P ⟨x, p⟩ = y at v hζx hρx ⊢
  have h₁ := h (β.flip (ζ.val.val y 0)) (β.flip (ρ.val.val y 0))
    ((adCovariantDeriv hβ hΘ ζ).val.val y ![v]) (η.val.val y ![v])
    ((hflip _).trans_lt hζx) ((hflip _).trans_lt hρx)
  have h₂ : (expGaugeTransform hΘ ρ η).val.val y ![v] =
      (β.flip (ρ.val.val y 0)).affineExp 0 (η.val.val y ![v]) := by
    rw [expGaugeTransform_apply hβ, hρ]
    rfl
  rw [← map_sub, ← h₂, ← expGaugeTransform_apply hβ hΘ ζ η y v] at h₁
  refine h₁.trans ?_
  calc C * (‖β.flip (ζ.val.val y 0 - ρ.val.val y 0)‖ * ‖η.val.val y ![v]‖ +
          ‖β.flip (ζ.val.val y 0)‖ * ‖(adCovariantDeriv hβ hΘ ζ).val.val y ![v]‖)
      ≤ C * (K * ‖ζ.val.val y 0 - ρ.val.val y 0‖ * ‖η.val.val y ![v]‖ +
          K * ‖ζ.val.val y 0‖ * ‖(adCovariantDeriv hβ hΘ ζ).val.val y ![v]‖) := by
        gcongr <;> exact hflip _
    _ = C * K * (‖ζ.val.val y 0 - ρ.val.val y 0‖ * ‖η.val.val y ![v]‖ +
          ‖ζ.val.val y 0‖ * ‖(adCovariantDeriv hβ hΘ ζ).val.val y ![v]‖) := by ring

end TauCeti.AssociatedBundle
