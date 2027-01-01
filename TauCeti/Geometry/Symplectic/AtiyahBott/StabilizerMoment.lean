/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Lie.Algebra
import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Duality

/-!
# The moment map of the stabilizer of a connection

Let `P → Σ` be a principal `G`-bundle over a closed oriented surface, `κ` a symmetric `Ad`-invariant
bilinear form on the Lie algebra `𝔤`, and `Θ` a connection form on `P`. The stabilizer of `Θ` in the
gauge group acts on the connections `Θ + η`, hence linearly on the tensorial one-forms `η`, and
preserves the Atiyah–Bott form `Ω`. Its Lie algebra is the space `H⁰_Θ = ker d_Θ` of parallel
sections of `ad P`. This file studies the map

`m : Ω¹(Σ; ad P) → (H⁰_Θ)*`,  `⟨m(η), ξ⟩ = ∫_Σ κ(F_{Θ + η} - F_Θ, ξ)`,

the image of the class of the residual curvature `F_{Θ + η} - F_Θ` in `H²_Θ` under the duality
pairing `H²_Θ → (H⁰_Θ)*`. It is the restriction to `H⁰_Θ` of the curvature moment map at `Θ + η`,
shifted by its value at `Θ`, and it is the quadratic map `⟨m(η), ξ⟩ = ½ ∫_Σ κ([η ∧ η], ξ)`, since
`d_Θ η` pairs to zero with the parallel sections. It is an equivariant moment map for the action of
the stabilizer. If the curvature of `Θ` is central and `κ` is nondegenerate, then `m(η) = 0` exactly
when the residual curvature is exact, `F_{Θ + η} - F_Θ = d_Θ b` for some `b`.

## Main definitions

* `TauCeti.PrincipalBundle.stabilizerMoment`: the map `m`.

## Main results

* `TauCeti.PrincipalBundle.stabilizerMoment_apply_eq_sub`: `m` is the shifted curvature moment map.
* `TauCeti.PrincipalBundle.stabilizerMoment_apply_eq_adBracket`:
  `⟨m(η), ξ⟩ = ½ ∫_Σ κ([η ∧ η], ξ)`.
* `TauCeti.PrincipalBundle.stabilizerMoment_gaugePullback`,
  `TauCeti.PrincipalBundle.stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer`: covariance under
  gauge transformations, and equivariance under the stabilizer.
* `TauCeti.PrincipalBundle.stabilizerMoment_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer`: the
  stabilizer preserves the zero level.
* `TauCeti.PrincipalBundle.hasDerivAt_stabilizerMoment_add_smul`: the moment map equation.
* `TauCeti.PrincipalBundle.stabilizerMoment_eq_zero_iff`: the zero level.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

section Surface

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

/-! ### The moment map -/

/-- The **moment map of the stabilizer** of a connection form `Θ` over a closed oriented surface, on
the tensorial one-forms `η`: the functional `ξ ↦ ∫_Σ κ(F_{Θ + η} - F_Θ, ξ)` on the space
`H⁰_Θ = ker d_Θ` of parallel sections of `ad P`, the Lie algebra of the stabilizer. It is the image
of the class of the residual curvature `F_{Θ + η} - F_Θ` under the duality pairing
`H²_Θ → (H⁰_Θ)*`. -/
def stabilizerMoment (η : adTensorialForms G P IB IG 1) :
    Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hΘ)) :=
  adCohomologyTwo.poincarePairing hκ o hβ hκs hΘ (adCohomologyTwo.mk hβ hΘ
    (adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
      adCurvature hβ hΘ))

theorem stabilizerMoment_def (η : adTensorialForms G P IB IG 1) :
    stabilizerMoment hβ hΘ hκ o hκs η =
      adCohomologyTwo.poincarePairing hκ o hβ hκs hΘ (adCohomologyTwo.mk hβ hΘ
        (adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
          adCurvature hβ hΘ)) :=
  (rfl)

/-- **The moment map of the stabilizer is the shifted curvature moment map**:
`⟨m(η), ξ⟩ = ⟨μ(Θ + η), ξ⟩ - ⟨μ(Θ), ξ⟩` for a parallel section `ξ`. -/
theorem stabilizerMoment_apply_eq_sub (η : adTensorialForms G P IB IG 1)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs η ξ =
      atiyahBottMoment hκ o hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ -
        atiyahBottMoment hκ o hβ hΘ ξ := by
  rw [stabilizerMoment_def, adCohomologyTwo.poincarePairing_mk_apply,
    ← SmoothForm.integralTopFormₗ_apply, map_sub, LinearMap.sub_apply, map_sub,
    SmoothForm.integralTopFormₗ_apply, SmoothForm.integralTopFormₗ_apply, atiyahBottMoment_apply,
    atiyahBottMoment_apply]

/-- **The moment map of the stabilizer is quadratic**: `⟨m(η), ξ⟩ = ½ ∫_Σ κ([η ∧ η], ξ)` for a
parallel section `ξ`. -/
theorem stabilizerMoment_apply_eq_adBracket (η : adTensorialForms G P IB IG 1)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs η ξ =
      2⁻¹ * integralTopForm o
        (adPairing κ hκ (adBracket hβ η η) (ξ : adTensorialForms G P IB IG 0)).val := by
  have h := atiyahBottMoment_add_smul hκ o hβ hκs hΘ η 1 ξ
  simp only [one_smul, LinearMap.mem_ker.1 ξ.property, neg_zero, map_zero, LinearMap.zero_apply,
    mul_zero, add_zero, one_pow, one_div, SmoothForm.integralTopFormₗ_apply] at h
  rw [stabilizerMoment_apply_eq_sub, h, add_sub_cancel_left]

/-- The moment map of the stabilizer is homogeneous of degree two. -/
@[simp]
theorem stabilizerMoment_smul (t : ℝ) (η : adTensorialForms G P IB IG 1) :
    stabilizerMoment hβ hΘ hκ o hκs (t • η) = t ^ 2 • stabilizerMoment hβ hΘ hκ o hκs η := by
  ext ξ
  simp only [stabilizerMoment_apply_eq_adBracket, ← SmoothForm.integralTopFormₗ_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem stabilizerMoment_zero : stabilizerMoment hβ hΘ hκ o hκs 0 = 0 := by
  simpa using stabilizerMoment_smul hβ hΘ hκ o hκs 0 0

/-- **Gauge covariance.** For a gauge transformation `u`, the moment map of the stabilizer of
`Φ_u^* Θ` satisfies `⟨m(Φ_u^* η), Φ_u^* ξ⟩ = ⟨m(η), ξ⟩`, with `m(η)` that of the stabilizer of
`Θ`. -/
@[simp]
theorem stabilizerMoment_gaugePullback (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    stabilizerMoment hβ (hΘ.mpullback_gaugeMap u.property) hκ o hκs (gaugePullback u η)
        ⟨gaugePullback u (ξ : adTensorialForms G P IB IG 0),
          gaugePullback_mem_ker_adCovariantDeriv hβ hΘ u ξ.property⟩ =
      stabilizerMoment hβ hΘ hκ o hκs η ξ := by
  rw [stabilizerMoment_apply_eq_adBracket, stabilizerMoment_apply_eq_adBracket,
    adBracket_gaugePullback, adPairing_gaugePullback]

/-- **Equivariance.** For a gauge transformation `u` in the stabilizer of `Θ`,
`⟨m(Φ_u^* η), Φ_u^* ξ⟩ = ⟨m(η), ξ⟩`. -/
theorem stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs (gaugePullback u η)
        ⟨gaugePullback u (ξ : adTensorialForms G P IB IG 0),
          gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer hβ hΘ hu ξ.property⟩ =
      stabilizerMoment hβ hΘ hκ o hκs η ξ := by
  -- Replace the connection form `Φ_u^* Θ` of the general statement by the equal form `Θ`.
  have key : ∀ (Θ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
      (_ : SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) Θ = Θ')
      (hΘ' : IsConnectionForm Θ')
      (hξ : gaugePullback u (ξ : adTensorialForms G P IB IG 0) ∈
        LinearMap.ker (adCovariantDeriv hβ hΘ')),
      stabilizerMoment hβ hΘ' hκ o hκs (gaugePullback u η) ⟨_, hξ⟩ =
        stabilizerMoment hβ hΘ hκ o hκs η ξ := by
    rintro _ rfl _ _
    exact stabilizerMoment_gaugePullback hβ hΘ hκ o hκs u η ξ
  exact key Θ (mem_gaugeStabilizer_iff.1 hu) hΘ _

/-- **Equivariance**, with the gauge transformation moved to the parallel section: for `u` in the
stabilizer of `Θ`, `⟨m(Φ_u^* η), ξ⟩ = ⟨m(η), Φ_{u⁻¹}^* ξ⟩`. -/
theorem stabilizerMoment_gaugePullback_apply_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    stabilizerMoment hβ hΘ hκ o hκs (gaugePullback u η) ξ =
      stabilizerMoment hβ hΘ hκ o hκs η
        ⟨gaugePullback u⁻¹ (ξ : adTensorialForms G P IB IG 0),
          gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer hβ hΘ (inv_mem hu)
            ξ.property⟩ := by
  have hξ : gaugePullback u (gaugePullback u⁻¹ (ξ : adTensorialForms G P IB IG 0)) = ξ := by
    rw [← LinearMap.comp_apply, ← gaugePullback_mul, inv_mul_cancel, gaugePullback_one,
      LinearMap.id_apply]
  exact (congrArg _ (Subtype.ext hξ.symm)).trans
    (stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer hβ hΘ hκ o hκs hu η _)

/-- The stabilizer of `Θ` preserves the zero level of its moment map. -/
theorem stabilizerMoment_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1) :
    stabilizerMoment hβ hΘ hκ o hκs (gaugePullback u η) = 0 ↔
      stabilizerMoment hβ hΘ hκ o hκs η = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun ξ ↦ ?_, fun h ↦ LinearMap.ext fun ξ ↦ ?_⟩
  · rw [← stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer hβ hΘ hκ o hκs hu, h,
      LinearMap.zero_apply, LinearMap.zero_apply]
  · rw [stabilizerMoment_gaugePullback_apply_of_mem_gaugeStabilizer hβ hΘ hκ o hκs hu, h,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-! ### The moment map equation -/

/-- **The moment map equation** `ι_(ξ_η) Ω = d⟨m, ξ⟩`, in directional form: at a tensorial one-form
`η` and in the direction `b`, the derivative of `⟨m, ξ⟩` is `Ω(ξ_η, b)`, where `ξ_η = -d_{Θ + η} ξ`
is the infinitesimal action of the parallel section `ξ` at `η`
(`hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul_of_mem_ker_adCovariantDeriv`, in the
namespace `TauCeti.PrincipalBundle`). -/
theorem hasDerivAt_stabilizerMoment_add_smul (η b : adTensorialForms G P IB IG 1)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    HasDerivAt (fun t : ℝ ↦ stabilizerMoment hβ hΘ hκ o hκs (η + t • b) ξ)
      (atiyahBottForm hκ o (-adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ) b) 0 := by
  have h := (hasDerivAt_atiyahBottMoment_add_smul hκ o hβ hκs
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) b ξ).sub_const
      (atiyahBottMoment hκ o hβ hΘ ξ)
  convert h using 2
  rw [stabilizerMoment_apply_eq_sub]
  simp only [Submodule.coe_add, Submodule.coe_smul, add_assoc]

/-! ### The zero level -/

/-- **The zero level of the moment map of the stabilizer.** Suppose that the curvature of `Θ` is
central, for instance that `Θ` is flat, and that `κ` is nondegenerate. Then `m(η) = 0` if and only
if the residual curvature `F_{Θ + η} - F_Θ` is `d_Θ b` for some tensorial one-form `b`. -/
theorem stabilizerMoment_eq_zero_iff (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) (η : adTensorialForms G P IB IG 1) :
    stabilizerMoment hβ hΘ hκ o hκs η = 0 ↔ ∃ b, adCovariantExtDeriv hβ hΘ b =
      adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
        adCurvature hβ hΘ := by
  rw [stabilizerMoment_def, map_eq_zero_iff _
    (adCohomologyTwo.poincarePairing_injective hκ o hβ hκs hκ' hΘ hF),
    adCohomologyTwo.mk_eq_zero_iff]

end Surface

end TauCeti.PrincipalBundle
