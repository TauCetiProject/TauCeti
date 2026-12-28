/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.RegularSemisimple
import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Duality

/-!
# Regularity of the curvature map at a connection with central curvature

Let `P → Σ` be a smooth principal `K`-bundle over a closed oriented surface whose structure group
`K` is a compact Lie group, possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`,
`𝔨_ss = [𝔨, 𝔨]`. The derivative of the curvature `A ↦ F_A` at a connection form `A` is the covariant
derivative `d_A : Ω¹(Σ; ad P) → Ω²(Σ; ad P)`. It is never onto when `H⁰(Σ; 𝔷_P) ≠ 0`, since the
topology of `P` constrains the central part of the curvature: every curvature lies in the
central-curvature level (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`), an affine space whose
direction is the space

`T = {η ∈ Ω²(Σ; ad P) | p_𝔷 η is an exact central form}`.

So `im d_A ⊆ T`
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_le_comap_adCenterExactForms`), and `A` is a
regular point of the curvature map with values in this level when `im d_A = T`. This file
determines when that holds at a connection whose curvature takes central values, such as a flat
connection or one whose curvature is the harmonic form `(π^* vol) ξ` for a parallel section `ξ` of
`𝔷_P` (`TauCeti.PrincipalBundle.apply_gaugeCurvature_eq_zero_of_adCurvature_eq_baseFormSMul`).

* **The image of `d_A`.** For a symmetric nondegenerate invariant form `κ` on `𝔨`, a two-form `η`
  lies in `im d_A` exactly when it lies in `T` and `∫_Σ κ(η, ξ) = 0` for every parallel section `ξ`
  with values in `𝔨_ss`, `ξ ∈ H⁰_A(𝔨_ss, P)`
  (`TauCeti.PrincipalBundle.mem_range_adCovariantExtDeriv_iff`). By the duality
  `H²_A ≃ (H⁰_A)*` for a central curvature
  (`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_injective`), `η` lies in `im d_A` when
  it pairs to zero with `H⁰_A = H⁰(Σ; 𝔷_P) ⊕ H⁰_A(𝔨_ss, P)`, and the forms of `T` pair to zero with
  the first summand.
* **Regularity.** So `im d_A = T` exactly when `H⁰_A(𝔨_ss, P) = 0`
  (`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff`). If
  `ξ ∈ H⁰_A(𝔨_ss, P)` is not zero, some two-form `c` has `∫_Σ κ(c, ξ) ≠ 0`, and `c - p_𝔷 c` is
  a form of `T` with the same pairing, as `𝔷` and `𝔨_ss` are orthogonal. This argument shows that
  `im d_A = T` implies `H⁰_A(𝔨_ss, P) = 0` at every connection form `A`, with no hypothesis on its
  curvature (`adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq`, in the namespace
  `TauCeti.PrincipalBundle`).
* **Stabilizers.** Over a connected surface, `A` is regular exactly when the residual stabilizer
  `Stab(A) / I_P` is finite, for the ineffective kernel `I_P` of the gauge action
  (`range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff_finiteIndex`, in the namespace
  `TauCeti.PrincipalBundle`). This is the gauge-theoretic form of the principle that a momentum map
  is a submersion exactly where the action is locally free.

That `im d_A = T` implies `H⁰_A(𝔨_ss, P) = 0`, and so a finite residual stabilizer, is proved for
every connection form. The converse, and the sufficiency of the conditions describing `im d_A`, are
proved for a curvature with central values. This hypothesis comes from the method of proof: the
duality is proved through local parallel frames of `ad P`, which need the connection that `A`
induces on `ad P` to be flat. For an arbitrary connection these implications follow from the
elliptic theory of the operator `d_A d_A^*`, which is not used here.

## Main results

All in the namespace `TauCeti.PrincipalBundle`. For every connection form `A`:

* `adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq`: if `A` is a regular point of the
  curvature map into the central-curvature level, then `H⁰_A(𝔨_ss, P) = 0`.
* `finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_of_range_adCovariantExtDeriv_eq`:
  if `A` is a regular point and the surface is connected, then the residual stabilizer of `A` is
  finite.

For a connection form `A` with central curvature:

* `mem_range_adCovariantExtDeriv_iff`: the image of `d_A` in `Ω²(Σ; ad P)`.
* `range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff`: `A` is a regular point of the
  curvature map into the central-curvature level exactly when `H⁰_A(𝔨_ss, P) = 0`.
* `range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff_finiteIndex`: equivalently, when the
  residual stabilizer is finite.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 and Theorem 2.33,
  p. 13 (the cohomology `H⁰_A`, `H²_A` of a central Yang–Mills connection, and the regular part of
  the moduli space).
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
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  (o : Manifold.Orientation IB B (Fin 2))

include o in
/-- **The image of `d_A` at a connection with central curvature.** Let `A` be a connection form over
a closed oriented surface whose curvature takes central values, and `κ` a symmetric nondegenerate
invariant form. Then `η = d_A b` for some `b` exactly when the central part of `η` is an exact
central form and `∫_Σ κ(η, ξ) = 0` for every parallel section `ξ` with values in the derived
algebra. Both conditions are necessary at every connection form, by
`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_le_comap_adCenterExactForms` and
`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`. -/
theorem mem_range_adCovariantExtDeriv_iff {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) ↔
      adCenterProjection G P IB IG 2 η ∈ adCenterExactForms G P IB IG 2 ∧
        ∀ ξ ∈ adDerivedCohomologyZero hβ hA,
          SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = 0 := by
  refine ⟨fun h ↦ ⟨range_adCovariantExtDeriv_le_comap_adCenterExactForms hβ hA h, fun ξ hξ ↦ ?_⟩,
    fun ⟨hc, hd⟩ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := h
    exact integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA
      (adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA hξ) b
  -- By duality it suffices that `η` pairs to zero with `H⁰_A = H⁰(Σ; 𝔷_P) ⊕ H⁰_A(𝔨_ss, P)`.
  refine LinearMap.mem_range.2 ((adCohomologyTwo.mk_eq_zero_iff hβ hA _).1 ?_)
  refine adCohomologyTwo.poincarePairing_injective hκ o hβ hκs hκ' hA hF
    (LinearMap.ext fun ξ ↦ ?_)
  rw [adCohomologyTwo.poincarePairing_mk_apply, map_zero, LinearMap.zero_apply,
    ← SmoothForm.integralTopFormₗ_apply]
  obtain ⟨ζ, hζ, ξ', hξ', h⟩ := Submodule.mem_sup.1
    ((adCenterClosedForms_zero_sup_adDerivedCohomologyZero hβ hA).ge ξ.property)
  rw [← h, map_add, map_add, hd ξ' hξ', add_zero,
    ← adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hζ).1]
  exact integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o hc hζ

include o in
/-- **At a regular point there are no parallel sections with values in the derived algebra.** Let
`A` be any connection form over a closed oriented surface. If the derivative `d_A` of the curvature
map at `A` is onto the direction of the central-curvature level, the space of the two-forms with
exact central part, then `H⁰_A(𝔨_ss, P) = 0`. -/
theorem adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq (hA : IsConnectionForm A)
    (h : LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) =
      (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2)) :
    adDerivedCohomologyZero hβ hA = ⊥ := by
  -- The Lie algebra of the compact group `K` carries an `Ad`-invariant inner product.
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_
  have hker := adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA hξ
  -- A section `ξ ∈ H⁰_A(𝔨_ss, P)` pairs to zero with every two-form `c`, so it vanishes.
  refine congrArg Subtype.val (adCohomologyTwo.poincarePairing_separatingRight hκ o hβ hκs hκ' hA
    ⟨ξ, hker⟩ fun x ↦ ?_)
  obtain ⟨c, rfl⟩ := adCohomologyTwo.mk_surjective hβ hA x
  rw [adCohomologyTwo.poincarePairing_mk_apply, ← SmoothForm.integralTopFormₗ_apply]
  -- Indeed `c - p_𝔷 c` lies in the image of `d_A`, and `p_𝔷 c` is orthogonal to `ξ`.
  have hm : c - adCenterProjection G P IB IG 2 c ∈
      LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) := by
    rw [h, Submodule.mem_comap, map_sub, adCenterProjection_adCenterProjection, sub_self]
    exact zero_mem _
  obtain ⟨b, hb⟩ := hm
  have h1 := integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA hker b
  rwa [hb, map_sub, LinearMap.sub_apply, adPairing_adCenterProjection_left_eq_zero c
    ((mem_adDerivedCohomologyZero hβ hA).1 hξ).2, sub_zero] at h1

include o in
/-- **Regular points of the curvature map into the central-curvature level.** Let `A` be a
connection form over a closed oriented surface whose curvature takes central values. The derivative
`d_A` of the curvature map at `A` is onto the direction of the central-curvature level, the space of
the two-forms with exact central part, if and only if `H⁰_A(𝔨_ss, P) = 0`. The forward direction
holds for every connection form
(`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq`). -/
theorem range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) =
        (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2) ↔
      adDerivedCohomologyZero hβ hA = ⊥ := by
  refine ⟨adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq hβ o hA, fun h ↦ ?_⟩
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  refine le_antisymm (range_adCovariantExtDeriv_le_comap_adCenterExactForms hβ hA) fun η hη ↦
    (mem_range_adCovariantExtDeriv_iff hβ o hκ hκs hκ' hA hF).2 ⟨hη, fun ξ hξ ↦ ?_⟩
  rw [h, Submodule.mem_bot] at hξ
  rw [hξ, map_zero, map_zero]

include o in
/-- **The residual stabilizer at a regular point is finite.** Let `A` be any connection form over a
closed connected oriented surface. If `A` is a regular point of the curvature map into the
central-curvature level, then the ineffective kernel `I_P` of the gauge action has finite index in
the stabilizer `Stab(A)`. -/
theorem
    finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_of_range_adCovariantExtDeriv_eq
    [ConnectedSpace B] (hA : IsConnectionForm A)
    (h : LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) =
      (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2)) :
    ((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).FiniteIndex :=
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : Nontrivial EB := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [← o.card_eq]; simp)
  (finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_iff hβ hA).2
    (adDerivedCohomologyZero_eq_bot_of_range_adCovariantExtDeriv_eq hβ o hA h)

include o in
/-- **Regularity and finite residual stabilizers.** Over a closed connected oriented surface, a
connection form `A` whose curvature takes central values is a regular point of the curvature map
into the central-curvature level if and only if the ineffective kernel `I_P` of the gauge action has
finite index in the stabilizer `Stab(A)`. The forward direction holds for every connection form
(`finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_of_range_adCovariantExtDeriv_eq`, in
the namespace `TauCeti.PrincipalBundle`). -/
theorem range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff_finiteIndex
    [ConnectedSpace B] (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) =
        (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2) ↔
      ((gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer A)).FiniteIndex :=
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : Nontrivial EB := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [← o.card_eq]; simp)
  (range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hA hF).trans
    (finiteIndex_gaugeIneffectiveKernel_subgroupOf_gaugeStabilizer_iff hβ hA).symm

end TauCeti.PrincipalBundle
