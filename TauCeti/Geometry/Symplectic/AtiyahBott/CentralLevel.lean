/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Duality
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
public import TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate

/-!
# The central level of the Atiyah–Bott momentum map

Let `P → Σ` be a smooth principal `K`-bundle over a closed oriented surface whose structure group
`K` is a compact Lie group, possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`. The
Atiyah–Bott momentum map sends a connection form `A` to its curvature `F_A`, paired with the
sections `ξ` of the adjoint bundle as `⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)`
(`TauCeti.PrincipalBundle.atiyahBottMoment`). This file describes it on the parallel sections
`ξ ∈ H⁰(Σ; 𝔷_P)` of the flat bundle `𝔷_P = P ×_Ad 𝔷`, the locally constant sections of the
adjoint bundle, whose one-parameter groups lie in the ineffective kernel of the gauge action.

Against such a `ξ` only the central part of a two-form counts
(`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`), and the exact central two-forms pair
to zero with it
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`). Hence
every form `η` of the central-curvature level (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`)
pairs with `ξ` as the curvature does, `∫_Σ κ(η, ξ) = ⟨μ(A), ξ⟩`
(`integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel` in
`TauCeti.PrincipalBundle`). So `⟨μ(A), ξ⟩` does not depend on the connection
(`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`), and it vanishes
when the central curvature class does
(`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero`), in
particular when `P` carries a flat connection
(`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`). Conversely,
for a symmetric nondegenerate `κ`, the vanishing of `⟨μ(A), ·⟩` on `H⁰(Σ; 𝔷_P)` forces the central
curvature class to vanish, by the top-degree duality of `𝔷_P`
(`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero`):
`[F^𝔷_A] = 0` exactly when `⟨μ(A), ξ⟩ = 0` for every `ξ ∈ H⁰(Σ; 𝔷_P)`
(`adCenterCurvatureClass_eq_zero_iff_forall_atiyahBottMoment_apply_eq_zero` in
`TauCeti.PrincipalBundle`).

For a volume form `vol` on `Σ`, the harmonic representative of the central curvature is a form
`vol ξ = (π^* vol) ξ` in the central-curvature level, for a parallel section `ξ` of `𝔷_P`; there is
exactly one, and it is gauge invariant
(`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Harmonic`). Its section
represents the momentum map on `H⁰(Σ; 𝔷_P)` for the `L²` pairing of sections:
`⟨μ(A), ξ'⟩ = ∫_Σ κ(ξ, ξ') vol`
(`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_baseFormSMul_mem_adCenterCurvatureLevel`).

For the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` itself, the central one-forms are orthogonal to
the one-forms with values in `[𝔨, 𝔨]`
(`TauCeti.PrincipalBundle.atiyahBottForm_adCenterProjection_left_eq_zero`).

## Main results

* `TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_baseFormSMul_mem_adCenterCurvatureLevel`:
  the harmonic representative of the central curvature represents the momentum map on
  `H⁰(Σ; 𝔷_P)`.
* `TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`: on
  `H⁰(Σ; 𝔷_P)` the Atiyah–Bott momentum map does not depend on the connection.
* `TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`: if `P`
  carries a flat connection, the Atiyah–Bott momentum map vanishes on `H⁰(Σ; 𝔷_P)`.
* `adCenterCurvatureClass_eq_zero_iff_forall_atiyahBottMoment_apply_eq_zero` (in the namespace
  `TauCeti.PrincipalBundle`): the central curvature class vanishes exactly when the Atiyah–Bott
  momentum map vanishes on `H⁰(Σ; 𝔷_P)`.
* `TauCeti.PrincipalBundle.atiyahBottForm_adCenterProjection_left_eq_zero`: the central one-forms
  are orthogonal to the `[𝔨, 𝔨]`-valued ones for the Atiyah–Bott form.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central part of the curvature fixed
  by the topology of the bundle).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the central
  curvature `X_P ⊗ vol_Σ` fixed by the topology of the bundle, and the pairing of `H²` with `H⁰`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Against `H⁰(Σ; 𝔷_P)`, the central-curvature level pairs as the curvature**: for `η` in the
level through `A` and `ξ ∈ H⁰(Σ; 𝔷_P)`, `∫_Σ κ(η, ξ) = ⟨μ(A), ξ⟩`. -/
theorem integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel
    (hA : IsConnectionForm A) {η : adTensorialForms G P IB IG 2}
    (hη : η ∈ adCenterCurvatureLevel hβ hA) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = atiyahBottMoment hκ o hβ hA ξ := by
  have hp := (mem_adCenterClosedForms.1 hξ).1
  have h := integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o
    ((mem_adCenterCurvatureLevel_iff hβ hA).1 hη) hξ
  rw [map_sub, LinearMap.sub_apply, map_sub, adPairing_adCenterProjection_left _ hp,
    adPairing_adCenterProjection_left _ hp, sub_eq_zero] at h
  rw [h, atiyahBottMoment_apply, SmoothForm.integralTopFormₗ_apply]

/-- **The harmonic representative of the central curvature represents the momentum map on
`H⁰(Σ; 𝔷_P)`**: if `vol ξ = (π^* vol) ξ` lies in the central-curvature level, for a top form `vol`
on `Σ` and a section `ξ` of `ad P`, then `⟨μ(A), ξ'⟩ = ∫_Σ κ(ξ, ξ') vol` for every parallel
section `ξ'` of `𝔷_P`. For a volume form `vol` and a parallel section `ξ` of `𝔷_P`, such a `ξ` is
unique (`TauCeti.PrincipalBundle.eq_of_baseFormSMul_mem_adCenterCurvatureLevel`). -/
theorem atiyahBottMoment_apply_eq_of_baseFormSMul_mem_adCenterCurvatureLevel
    (hA : IsConnectionForm A) {vol : SmoothForm IB B ℝ 2} {ξ : adTensorialForms G P IB IG 0}
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA) {ξ' : adTensorialForms G P IB IG 0}
    (hξ' : ξ' ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ' =
      integralTopForm o (fun b ↦ (adPairing κ hκ ξ ξ').val b 0 • vol.val b) := by
  rw [← integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel hκ o hβ hA
    hξA hξ', SmoothForm.integralTopFormₗ_apply]
  congr 1
  funext b
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  rw [adPairing_baseFormSMul_left_apply, _root_.smul_apply, smul_eq_mul, adPairing_apply_zero_zero,
    mul_comm]

/-- **On `H⁰(Σ; 𝔷_P)` the Atiyah–Bott momentum map does not depend on the connection**:
`⟨μ(A'), ξ⟩ = ⟨μ(A), ξ⟩` for any two connection forms and every parallel section `ξ` of `𝔷_P`. -/
theorem atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA' ξ = atiyahBottMoment hκ o hβ hA ξ := by
  rw [atiyahBottMoment_apply, ← SmoothForm.integralTopFormₗ_apply]
  exact integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel hκ o hβ hA
    (adCurvature_mem_adCenterCurvatureLevel hβ hA hA') hξ

/-- **The Atiyah–Bott momentum map vanishes on `H⁰(Σ; 𝔷_P)` when the central curvature class
does**: if `[F^𝔷_A] = 0` in `H²(Σ; 𝔷_P)`, then `⟨μ(A), ξ⟩ = 0` for every parallel section `ξ` of
`𝔷_P`. -/
theorem atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero
    (hA : IsConnectionForm A) (hc : adCenterCurvatureClass hβ hA = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ = 0 := by
  rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff] at hc
  rw [atiyahBottMoment_apply, ← SmoothForm.integralTopFormₗ_apply,
    ← adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hξ).1]
  exact integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o hc hξ

/-- **If `P` carries a flat connection, the Atiyah–Bott momentum map vanishes on
`H⁰(Σ; 𝔷_P)`**: if some connection form `A'` is flat, then `⟨μ(A), ξ⟩ = 0` for every connection
form `A` and every parallel section `ξ` of `𝔷_P`. -/
theorem atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    atiyahBottMoment hκ o hβ hA ξ = 0 :=
  atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero hκ o hβ hA
    (adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero hβ hA hA' hflat) hξ

/-- **The central curvature class is detected by the Atiyah–Bott momentum map on `H⁰(Σ; 𝔷_P)`**:
over a closed oriented surface, for a symmetric nondegenerate invariant `κ`, the class `[F^𝔷_A]`
vanishes in `H²(Σ; 𝔷_P)` exactly when `⟨μ(A), ξ⟩ = 0` for every parallel section `ξ` of `𝔷_P`. By
`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`, this is also exactly when `P`
carries a connection whose curvature has zero central part. -/
theorem adCenterCurvatureClass_eq_zero_iff_forall_atiyahBottMoment_apply_eq_zero
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA = 0 ↔
      ∀ ξ ∈ adCenterClosedForms G P IB IG 0, atiyahBottMoment hκ o hβ hA ξ = 0 := by
  refine ⟨fun hc ξ hξ ↦
    atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero hκ o hβ hA hc hξ,
    fun h ↦ ?_⟩
  rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff]
  refine (mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero hκ (n := 1) o hκs
    hκ' (adCenterProjection_adCenterProjection _)).2 fun ξ hξ ↦ ?_
  rw [adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hξ).1,
    SmoothForm.integralTopFormₗ_apply, ← atiyahBottMoment_apply]
  exact h ξ hξ

omit [T2Space B] in
/-- **The central one-forms are orthogonal to the `[𝔨, 𝔨]`-valued ones** for the Atiyah–Bott form of
any invariant form `κ` on the Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]` of a compact group. -/
theorem atiyahBottForm_adCenterProjection_left_eq_zero (η : adTensorialForms G P IB IG 1)
    {ξ : adTensorialForms G P IB IG 1} (hξ : adCenterProjection G P IB IG 1 ξ = 0) :
    atiyahBottForm hκ o (adCenterProjection G P IB IG 1 η) ξ = 0 := by
  rw [atiyahBottForm_apply, adPairing_adCenterProjection_left_eq_zero η hξ]
  exact (SmoothForm.integralTopFormₗ_apply o 0).symm.trans (map_zero _)

end TauCeti.PrincipalBundle
