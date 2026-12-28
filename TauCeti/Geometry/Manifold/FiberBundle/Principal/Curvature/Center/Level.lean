/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology

/-!
# The central-curvature level of a principal bundle

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto
the centre `𝔷` along the derived algebra. The central part `F^𝔷_A = p_𝔷 ∘ F_A` of the curvature of
a connection form `A` changes by the exact central two-form `d^𝔷 (A' - A)_𝔷` when `A` changes to
`A'` (`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_eq_add`). This file fixes the
corresponding level of the curvature.

The **central-curvature level** through `A` (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`)
consists of the tensorial two-forms `η` whose central part differs from `F^𝔷_A` by an exact central
two-form, with arbitrary part in the derived algebra. It is the coset of `F_A` modulo the two-forms
with exact central part (`TauCeti.PrincipalBundle.mem_adCenterCurvatureLevel_iff_sub_mem`). It
contains the curvature of every connection form
(`TauCeti.PrincipalBundle.adCurvature_mem_adCenterCurvatureLevel`), so it does not depend on `A`
(`TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`), and gauge transformations preserve it
(`TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`), connected or not. The
central parts of the curvatures fill out its central part: they are exactly the forms `F^𝔷_A + η`
with `η` an exact central two-form
(`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`).

The level is a set rather than an `AffineSubspace`: instance search for the torsor structure on a
submodule of tensorial forms does not terminate in reasonable time.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterCurvatureLevel`: the tensorial two-forms whose central part lies
  in `F^𝔷_A + d^𝔷 Ω¹(B; 𝔷_P)`.

## Main results

* `TauCeti.PrincipalBundle.adCurvature_mem_adCenterCurvatureLevel`,
  `TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`: the level contains every curvature and does
  not depend on the connection.
* `TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`: gauge transformations
  preserve the level.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central part of the curvature fixed
  by the topology of the bundle).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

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
  [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The **central-curvature level** through a connection form `A`: the tensorial two-forms `η`
whose central part `p_𝔷 η` differs from the central curvature `F^𝔷_A` by an exact central two-form,
with arbitrary part in the derived algebra. It is the coset of `F_A` modulo the tensorial two-forms
with exact central part (`TauCeti.PrincipalBundle.mem_adCenterCurvatureLevel_iff_sub_mem`), and it
does not depend on `A` (`TauCeti.PrincipalBundle.adCenterCurvatureLevel_eq`). -/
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

/-- **The central-curvature level is a coset of `F_A`**: `η` lies in it exactly when `η - F_A` has
exact central part. On forms with central values this direction is the space of exact central
two-forms. -/
theorem mem_adCenterCurvatureLevel_iff_sub_mem (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterCurvatureLevel hβ hA ↔
      η - adCurvature hβ hA ∈
        (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2) := by
  rw [mem_adCenterCurvatureLevel_iff, Submodule.mem_comap, map_sub]

/-- **The curvature of every connection lies in the central-curvature level**: `F_A'` lies in the
level through `A` for any two connection forms `A` and `A'`. -/
@[simp]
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
@[simp]
theorem gaugePullback_mem_adCenterCurvatureLevel_iff (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {η : adTensorialForms G P IB IG 2} :
    gaugePullback u η ∈ adCenterCurvatureLevel hβ hA ↔ η ∈ adCenterCurvatureLevel hβ hA := by
  have h := adCenterCurvatureLevel_eq hβ hA (hA.mpullback_gaugeMap u.property)
  rw [← h, mem_adCenterCurvatureLevel_iff,
    adCenterProjection_adCurvature_mpullback_gaugeMap hβ hA u, adCenterProjection_gaugePullback,
    ← map_sub, gaugePullback_mem_adCenterExactForms_iff, ← mem_adCenterCurvatureLevel_iff hβ hA, h]

end TauCeti.PrincipalBundle
