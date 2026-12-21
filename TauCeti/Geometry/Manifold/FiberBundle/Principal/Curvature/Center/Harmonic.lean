/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Harmonic representatives of central top-degree classes

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a closed oriented manifold `B` of dimension `n + 1`. Fix a volume form
`vol` on `B`, positive on every positively oriented basis, such as the Riemannian volume form of a
metric.
On a closed oriented Riemannian manifold the harmonic top forms are the multiples of the volume
form by locally constant functions. With coefficients in the flat bundle `𝔷_P = P ×_Ad 𝔷`, the
harmonic top forms are accordingly the products `vol ξ = (π^* vol) ξ`
(`TauCeti.PrincipalBundle.baseFormSMul`) of `vol` with the parallel sections
`ξ ∈ H⁰(B; 𝔷_P)`, the closed central zero-forms. This file proves that such a form represents a
class of `H^(n+1)(B; 𝔷_P)` in at most one way, and applies this to the central curvature class of
a bundle over a surface.

* **Uniqueness.** If `vol ξ` is an exact central form, then `ξ = 0`
  (`TauCeti.PrincipalBundle.eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms`).
  Exact central top forms pair to zero with the parallel sections
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`), while
  for an `Ad`-invariant inner product `κ` on the Lie algebra `𝔨`, which exists as `K` is compact,
  `∫_B κ(vol ξ, ξ) = ∫_B κ(ξ, ξ) vol` is positive unless `ξ = 0`, since `κ(ξ, ξ) ≥ 0` with equality
  only where `ξ` vanishes.

* **The harmonic representative of the central curvature.** Over a surface, call `ζ = vol ξ`, for
  a parallel section `ξ` of `𝔷_P`, a *harmonic representative* of the central curvature when it
  lies in the central-curvature level (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`), that is,
  when its class is `[F^𝔷_A]`. By uniqueness there is at most one
  (`TauCeti.PrincipalBundle.eq_of_baseFormSMul_mem_adCenterCurvatureLevel`), and it is `0` when
  `[F^𝔷_A] = 0`, for instance when `P` carries a flat connection
  (`eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero`, in
  the namespace `TauCeti.PrincipalBundle`).
  Since the level is preserved by the gauge group
  (`TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`), and gauge
  transformations commute with products by forms on the base
  (`TauCeti.PrincipalBundle.gaugePullback_baseFormSMul`), every gauge transformation fixes the
  section `ξ` of a harmonic representative
  (`TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`),
  although the gauge group can act nontrivially on `H⁰(B; 𝔷_P)` when `K` is disconnected.

For a connected `K` the harmonic representative of a central Yang–Mills connection is its constant
central curvature `X_P ⊗ vol_Σ` (Atiyah–Bott, Huebschmann). Its existence for every bundle needs
twisted Poincaré duality in top degree for `𝔷_P`, that a central top form pairing to zero with
every parallel section is exact, which this file does not prove.

## Main results

* `TauCeti.PrincipalBundle.gaugePullback_baseFormSMul`: `Φ_u^* ((π^* c) ξ) = (π^* c) Φ_u^* ξ`.
* `TauCeti.PrincipalBundle.eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms`:
  a parallel central section `ξ` with `vol ξ` exact vanishes.
* `TauCeti.PrincipalBundle.eq_of_baseFormSMul_mem_adCenterCurvatureLevel`: uniqueness of the
  harmonic representative of the central curvature.
* `TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`:
  its gauge invariance.
* `eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`: it vanishes when the central curvature class does.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central part of the curvature fixed
  by the topology of the bundle).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the constant
  central curvature `X_P ⊗ vol_Σ`).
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
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]

/-! ### Gauge transformations and products by forms on the base -/

omit [IB.Boundaryless] [IG.Boundaryless] in
/-- **Gauge transformations commute with products by forms on the base**:
`Φ_u^* ((π^* c) ξ) = (π^* c) Φ_u^* ξ`, since `π ∘ Φ_u = π`. -/
theorem gaugePullback_baseFormSMul (u : gaugeGroup G P IB IG) {l : ℕ} (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (baseFormSMul c ξ) = baseFormSMul c (gaugePullback u ξ) := by
  refine Subtype.ext ?_
  rw [coe_gaugePullback, coe_baseFormSMul, coe_baseFormSMul, coe_gaugePullback]
  -- The degree `l + 0` of the paired wedge is the degree `l` of the forms.
  refine (SmoothForm.mpullback_wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
    (gaugeMap (u : ManifoldTotalSpace G P → G))
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
    (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).trans ?_
  rw [SmoothForm.mpullback_mpullback]
  congr 2
  exact SmoothForm.mpullback_congr (I := IB.prod IG) (I' := IB) _ _
    (funext (proj_gaugeMap (u : ManifoldTotalSpace G P → G))) c

/-! ### Uniqueness of harmonic representatives -/

section Uniqueness

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG]
  [CompactSpace G]

/-- **A harmonic top form with values in `𝔷_P` is exact only if it vanishes.** Let `B` be a closed
manifold of dimension `n + 1` with an orientation `o` and a volume form `vol`, positive on the
positively oriented bases. If `ξ ∈ H⁰(B; 𝔷_P)` is a parallel section of the central local system
and the central part of `vol ξ = (π^* vol) ξ` is an exact central form, then `ξ = 0`. -/
theorem eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms {n : ℕ}
    (hB : Module.finrank ℝ EB = n + 1) (o : Manifold.Orientation IB B (Fin (n + 1)))
    {vol : SmoothForm IB B ℝ (n + 1)}
    (hvol : ∀ b (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB b)),
      c.orientation = o.orientationAt b → 0 < vol.val b c)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (h : adCenterProjection G P IB IG (n + 1) (baseFormSMul vol ξ) ∈
      adCenterExactForms G P IB IG (n + 1)) :
    ξ = 0 := by
  by_contra hne
  -- The Lie algebra of the compact group `K` carries an `Ad`-invariant inner product.
  obtain ⟨κ, -, hκpos, hκ⟩ :
      ∃ κ : EG →L[ℝ] EG →L[ℝ] ℝ, (∀ a c, κ a c = κ c a) ∧ (∀ a, a ≠ 0 → 0 < κ a a) ∧
        ∀ (g : G) (a c : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g a)
          (Lie.adjointContinuousLinearMap (I := IG) g c) = κ a c :=
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IG) (G := G)
  -- The section takes a nonzero value `ξ(x₀)` at some point `x₀` of the total space.
  obtain ⟨x₀, hx₀⟩ :
      ∃ x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 ≠ 0 := by
    by_contra! h0
    exact hne (adTensorialForms_ext fun x v ↦ by rw [Subsingleton.elim v 0, h0]; rfl)
  have hκnn (z : EG) : 0 ≤ κ z z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (hκpos z hz).le
  -- The exact form `p_𝔷 (vol ξ)` pairs to zero with `ξ`, and so does `vol ξ`.
  have hint := integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o h hξ
  rw [adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hξ).1,
    SmoothForm.integralTopFormₗ_apply] at hint
  -- But `κ(vol ξ ∧ ξ)_B = κ(ξ, ξ) vol` is a nonnegative top form, positive over `x₀`.
  refine (integralTopForm_pos o ((adPairing κ hκ (baseFormSMul vol ξ) ξ).isSmoothForm.of_le
    (by simp)) (isClosed_tsupport _).isCompact (fun b c hc ↦ ?_) ?_).ne' hint
  · obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    rw [adPairing_baseFormSMul_apply]
    exact mul_nonneg (hvol _ c hc).le (hκnn _)
  · let c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB (proj G P x₀)) :=
      Module.Basis.adjustToOrientation (R := ℝ) (M := EB) (Module.finBasisOfFinrankEq ℝ EB hB)
        (o.orientationAt (proj G P x₀))
    have hc : c.orientation = o.orientationAt (proj G P x₀) :=
      Module.Basis.orientation_adjustToOrientation (R := ℝ) (M := EB) _ _
    refine ⟨proj G P x₀, c, hc, ?_⟩
    rw [adPairing_baseFormSMul_apply]
    exact mul_pos (hvol _ c hc) (hκpos _ hx₀)

end Uniqueness

/-! ### The harmonic representative of the central curvature over a surface -/

section Surface

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG]
  [CompactSpace G]
  (hB : Module.finrank ℝ EB = 2) (o : Manifold.Orientation IB B (Fin 2))
  {vol : SmoothForm IB B ℝ 2}
  (hvol : ∀ b (c : Module.Basis (Fin 2) ℝ (TangentSpace IB b)),
    c.orientation = o.orientationAt b → 0 < vol.val b c)
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

include hB o hvol in
/-- **The harmonic representative of the central curvature is unique.** Over a closed oriented
surface with a volume form `vol`, positive on the positively oriented bases, if `vol ξ` and `vol ξ'`
both lie in the central-curvature level, for parallel sections `ξ`, `ξ'` of `𝔷_P`, then
`ξ = ξ'`. -/
theorem eq_of_baseFormSMul_mem_adCenterCurvatureLevel (hA : IsConnectionForm A)
    {ξ ξ' : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξ' : ξ' ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA)
    (hξ'A : baseFormSMul vol ξ' ∈ adCenterCurvatureLevel hβ hA) :
    ξ = ξ' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms hB o hvol
    (sub_mem hξ hξ') ?_
  -- `p_𝔷 (vol (ξ - ξ'))` is the difference of `p_𝔷 (vol ξ) - F^𝔷_A` and `p_𝔷 (vol ξ') - F^𝔷_A`.
  have h := sub_mem ((mem_adCenterCurvatureLevel_iff hβ hA).1 hξA)
    ((mem_adCenterCurvatureLevel_iff hβ hA).1 hξ'A)
  rwa [sub_sub_sub_cancel_right, ← map_sub, ← baseFormSMulₗ_apply, ← baseFormSMulₗ_apply,
    ← map_sub, baseFormSMulₗ_apply] at h

include hB o hvol in
/-- **The harmonic representative of the central curvature is gauge invariant.** If `vol ξ` lies in
the central-curvature level, for a parallel section `ξ` of `𝔷_P`, then every gauge
transformation fixes `ξ`: `Φ_u^* ξ = ξ`. -/
theorem gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel
    (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA) (u : gaugeGroup G P IB IG) :
    gaugePullback u ξ = ξ :=
  eq_of_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA
    (gaugePullback_mem_adCenterClosedForms u hξ) hξ
    (by rwa [← gaugePullback_baseFormSMul, gaugePullback_mem_adCenterCurvatureLevel_iff]) hξA

include hB o hvol in
/-- **The harmonic representative of a vanishing central curvature class is zero.** If
`[F^𝔷_A] = 0`, as when the bundle carries a flat connection
(`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`), and `vol ξ`
lies in the central-curvature level, for a parallel section `ξ` of `𝔷_P`, then `ξ = 0`. -/
theorem eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero
    (hA : IsConnectionForm A) (h0 : adCenterCurvatureClass hβ hA = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA) :
    ξ = 0 := by
  refine eq_of_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA hξ
    (zero_mem _) hξA ?_
  -- The zero form lies in the level, since `F^𝔷_A` is exact.
  rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff] at h0
  rw [mem_adCenterCurvatureLevel_iff, ← baseFormSMulₗ_apply, map_zero, map_zero, zero_sub]
  exact neg_mem h0

end Surface

end TauCeti.PrincipalBundle
