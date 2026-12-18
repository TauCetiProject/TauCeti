/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
public import TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The central level of the Atiyah–Bott momentum map

Let `P → Σ` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto
the centre `𝔷` along the derived algebra. The Atiyah–Bott momentum map sends a connection form `A`
to its curvature `F_A`, paired with the sections `ξ` of the adjoint bundle as
`⟨μ(A), ξ⟩ = ∫_Σ κ(F_A, ξ)` (`TauCeti.PrincipalBundle.atiyahBottMoment`). Its central part
`F^𝔷_A = p_𝔷 ∘ F_A` is a closed two-form with values in the flat bundle `𝔷_P = P ×_Ad 𝔷`, whose
class in `H²(Σ; 𝔷_P)` does not depend on `A` (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`).
This file fixes the corresponding level of the curvature.

* **The central-curvature level.** The tensorial two-forms `η` whose central part differs from
  `F^𝔷_A` by an exact central two-form, with arbitrary semisimple part, form an affine space
  (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`), whose direction consists of the two-forms
  with exact central part (`TauCeti.PrincipalBundle.mem_adCenterCurvatureLevel_iff_sub_mem`). It
  contains the curvature of every connection form
  (`TauCeti.PrincipalBundle.adCurvature_mem_adCenterCurvatureLevel`), so it does not depend on `A`
  (`TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`), and gauge transformations preserve it
  (`TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`), connected or not. The
  central parts of the curvatures fill out its central part: they are exactly the forms
  `F^𝔷_A + η` with `η` an exact central two-form
  (`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`).
* **The annihilator of `H⁰(Σ; 𝔷_P)`.** Over a closed oriented surface, the exact central two-forms
  pair to zero with the parallel sections `ξ ∈ H⁰(Σ; 𝔷_P)` of `𝔷_P`, the closed central zero-forms
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`): if
  `η = d^𝔷 a`, then `κ(η, ξ) = d κ(a, ξ)` since `dξ = 0`, and Stokes' theorem applies. Under the
  invariant form `κ` the centre is orthogonal to `[𝔨, 𝔨]`, so against `ξ` only the central part of a
  two-form counts (`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`). Hence every form
  `η` of the central-curvature level pairs with `ξ` as the curvature does,
  `∫_Σ κ(η, ξ) = ⟨μ(A), ξ⟩`
  (`integralTopFormₗ_adPairing_eq_atiyahBottMoment_of_mem_adCenterCurvatureLevel` in
  `TauCeti.PrincipalBundle`). That the exact central two-forms are the whole annihilator is twisted
  Poincaré duality for `𝔷_P`, which is not proved here.
* **The momentum map on `H⁰(Σ; 𝔷_P)`.** So `⟨μ(A), ξ⟩` does not depend on the connection for
  `ξ ∈ H⁰(Σ; 𝔷_P)` (`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`).
  These are the locally constant sections of the adjoint bundle, whose one-parameter groups lie in
  the ineffective kernel of the gauge action. The pairing vanishes on them when the central
  curvature class does
  (`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_adCenterCurvatureClass_eq_zero`), in
  particular when `P` carries a flat connection
  (`TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`).

The choice of the harmonic representative of the central class, which needs a metric on `Σ`, is
not made here.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterCurvatureLevel`: the affine space of tensorial two-forms whose
  central part lies in `F^𝔷_A + d^𝔷 Ω¹(Σ; 𝔷_P)`.

## Main results

* `TauCeti.PrincipalBundle.adCurvature_mem_adCenterCurvatureLevel`,
  `TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`: the level contains every curvature and does
  not depend on the connection.
* `TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`: gauge transformations
  preserve the level.
* `TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`: exact
  central two-forms annihilate `H⁰(Σ; 𝔷_P)`.
* `TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_of_mem_adCenterClosedForms`: on
  `H⁰(Σ; 𝔷_P)` the Atiyah–Bott momentum map does not depend on the connection.
* `TauCeti.PrincipalBundle.atiyahBottMoment_apply_eq_zero_of_gaugeCurvature_eq_zero`: if `P`
  carries a flat connection, the Atiyah–Bott momentum map vanishes on `H⁰(Σ; 𝔷_P)`.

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
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The central-curvature level -/

section Level

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- The **central-curvature level** through a connection form `A`: the tensorial two-forms `η`
whose central part `p_𝔷 η` differs from the central curvature `F^𝔷_A` by an exact central two-form,
with arbitrary part in the derived algebra. It is the affine space through `F_A` whose direction
consists of the tensorial two-forms with exact central part
(`TauCeti.PrincipalBundle.mem_adCenterCurvatureLevel_iff_sub_mem`). It contains the curvature of
every connection form (`TauCeti.PrincipalBundle.adCurvature_mem_adCenterCurvatureLevel`), so it does
not depend on `A` (`TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`). -/
def adCenterCurvatureLevel (hA : IsConnectionForm A) : Set (adTensorialForms G P IB IG 2) :=
  {η | adCenterProjection G P IB IG 2 η - adCenterProjection G P IB IG 2 (adCurvature hβ hA) ∈
    adCenterExactForms G P IB IG 2}

/-- Membership in the central-curvature level: `p_𝔷 η - F^𝔷_A` is an exact central two-form. -/
theorem mem_adCenterCurvatureLevel_iff (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterCurvatureLevel hβ hA ↔
      adCenterProjection G P IB IG 2 η - adCenterProjection G P IB IG 2 (adCurvature hβ hA) ∈
        adCenterExactForms G P IB IG 2 :=
  Iff.rfl

/-- **The central-curvature level is an affine space** through `F_A`: `η` lies in it exactly when
`η - F_A` has exact central part. On forms with central values this direction is the space of exact
central two-forms. -/
theorem mem_adCenterCurvatureLevel_iff_sub_mem (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterCurvatureLevel hβ hA ↔
      η - adCurvature hβ hA ∈
        (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2) := by
  rw [mem_adCenterCurvatureLevel_iff, Submodule.mem_comap, map_sub]

/-- **The curvature of every connection lies in the central-curvature level**: `F_A'` lies in the
level through `A` for any two connection forms `A` and `A'`. -/
theorem adCurvature_mem_adCenterCurvatureLevel (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') : adCurvature hβ hA' ∈ adCenterCurvatureLevel hβ hA := by
  rw [mem_adCenterCurvatureLevel_iff, adCenterProjection_adCurvature_eq_add hβ hA' hA,
    add_sub_cancel_left, mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA]
  exact ⟨_, rfl⟩

/-- **The central-curvature level does not depend on the connection**: the levels through any two
connection forms agree. -/
theorem adCenterCurvatureLevel_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    adCenterCurvatureLevel hβ hA' = adCenterCurvatureLevel hβ hA :=
  Set.ext fun η ↦ by
    rw [mem_adCenterCurvatureLevel_iff, mem_adCenterCurvatureLevel_iff,
      adCenterProjection_adCurvature_eq_add hβ hA' hA, sub_add_eq_sub_sub,
      Submodule.sub_mem_iff_left _
        ((mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA).2 ⟨_, rfl⟩)]

/-- **Gauge transformations preserve the central-curvature level**: `Φ_u^* η` lies in the level
exactly when `η` does, for every gauge transformation `u`. -/
theorem gaugePullback_mem_adCenterCurvatureLevel_iff (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {η : adTensorialForms G P IB IG 2} :
    gaugePullback u η ∈ adCenterCurvatureLevel hβ hA ↔ η ∈ adCenterCurvatureLevel hβ hA := by
  have h := adCenterCurvatureLevel_eq hβ hA (hA.mpullback_gaugeMap u.property)
  rw [← h, mem_adCenterCurvatureLevel_iff,
    adCenterProjection_adCurvature_mpullback_gaugeMap hβ hA u, adCenterProjection_gaugePullback,
    ← map_sub, gaugePullback_mem_adCenterExactForms_iff, ← mem_adCenterCurvatureLevel_iff hβ hA, h]

end Level

/-! ### The pairing with the parallel sections of `𝔷_P` over a surface -/

section Surface

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The exact central two-forms annihilate the parallel sections of `𝔷_P`**: on a closed
oriented surface, `∫_Σ κ(η, ξ) = 0` for an exact central two-form `η` and a section
`ξ ∈ H⁰(Σ; 𝔷_P)`. -/
theorem integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms
    {η : adTensorialForms G P IB IG 2} (hη : η ∈ adCenterExactForms G P IB IG 2)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = 0 := by
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  -- On the total space, `κ(d a ∧ ξ) = d κ(a ∧ ξ)` for `a = p_𝔷 b`, as `dξ = 0`.
  have h : adPairing κ hκ η ξ =
      mextDerivₗ IB (1 + 0) (adPairing κ hκ (adCenterProjection G P IB IG 1 b) ξ) := by
    refine (eq_adPairing_iff.2 ?_).symm
    rw [← SmoothForm.mextDerivₗ_mpullback _ _ (1 + 0), mpullback_proj_adPairing,
      SmoothForm.mextDerivₗ_wedgeWith, (mem_adCenterClosedForms.1 hξ).2, hb]
    simp only [Nat.add_zero, Nat.reduceAdd, LinearEquiv.cast_refl, LinearEquiv.refl_apply,
      map_zero, smul_zero, add_zero]
  rw [h]
  exact SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o _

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

end Surface

end TauCeti.PrincipalBundle
