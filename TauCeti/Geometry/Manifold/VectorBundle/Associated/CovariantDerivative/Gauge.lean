/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

/-!
# Gauge covariance of the induced covariant derivative

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, let `G` act smoothly and
linearly on a finite-dimensional real normed space `F`, and let `∇^A` be the covariant derivative
induced by `A` on `V = P ×_G F` (`TauCeti.AssociatedBundle.covariantDerivative`). A gauge
transformation `u` acts on sections of `V` by `ρ(u) [p, v] = [p, u(p) v]`
(`TauCeti.AssociatedBundle.gaugeAction`) and on connection forms by the inverse pullback
`u · A = (Φ_{u⁻¹})^* A`, where `Φ_u (p) = p · u(p)`; for a matrix group this is
`Ad(u) A - (du) u⁻¹`. The two actions are compatible:

`∇^{u · A} (ρ(u) σ) = ρ(u) (∇^A σ)`

at every point where `σ` is differentiable
(`TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction`).

The proof needs no computation in the Lie algebra. The automorphism `Φ_u` of `P` is equivariant
along the identity of `G`, `ρ(u)` is the identification `[p, v] ↦ [Φ_u p, v]` it induces, and
`Φ_u^* (u · A) = A`. So the result is the case of the naturality of induced covariant derivatives
along morphisms of principal bundles where the structure-group homomorphism `G →* G` is the
identity (`MonoidHom.id G`) and the bundle map is `Φ_u`
(`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`).

For a commutative structure group, such as the circle group of a Hermitian line bundle, the
transformed connection is `u · A = A + (u⁻¹)^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_of_isMulCommutative` applied to
`u⁻¹`), which is `A - u⁻¹ du` in matrix notation.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction`:
  `∇^{u · A} (ρ(u) σ) = ρ(u) (∇^A σ)`.
* `TauCeti.AssociatedBundle.hom_gaugeAction_inv_eq_zero`: `ρ(u)⁻¹` is parallel, as a homomorphism
  from `V` with `∇^A` to `V` with the connection induced by `Φ_u^* A`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 and §11.8 (the gauge group, and connections induced on associated bundles).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite TauCeti.ManifoldTotalSpace TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]

/-- **Gauge covariance of the induced covariant derivative.** Let `A` be a connection form, `u` a
gauge transformation and `σ` a section of `P ×_G F` differentiable at `x`. The covariant derivative
induced by the transformed connection `u · A = (Φ_{u⁻¹})^* A` of the transformed section
`y ↦ ρ(u) (σ y)` is the transform of the covariant derivative of `σ`:

`∇^{u · A}_v (ρ(u) σ) = ρ(u) (∇^A_v σ)`. -/
theorem covariantDerivative_mpullback_gaugeMap_inv_gaugeAction [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) A)
        (fun y ↦ gaugeAction ℝ F y u (σ y)) x v =
      gaugeAction ℝ F x u (covariantDerivative A σ x v) := by
  -- This is naturality along `Φ_u`, an equivariant map along the identity of `G`.
  set φ : ∀ b, P b → P b := fun b ↦ (gaugeEquiv u).toEquiv b
  have hφu : fiberwiseMap (F := G) (F' := G) φ = gaugeMap (u : ManifoldTotalSpace G P → G) :=
    fiberwiseMap_gaugeEquiv_toEquiv u
  have hφs : ContMDiff (IB.prod IG) (IB.prod IG) ∞ (fiberwiseMap (F := G) (F' := G) φ) :=
    hφu ▸ contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)
  -- `Φ_u^* (Φ_{u⁻¹})^* A = A`.
  have hAA' : SmoothForm.mpullback _ hφs (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) A) =
      SmoothForm.mapCoeff (F := EG) (G := EG) ((MonoidHom.id G).groupLieAlgebraMap IG IG) A := by
    -- `dρ = id`, read as a map `EG →L[ℝ] EG` of coefficients.
    rw [show ((MonoidHom.id G).groupLieAlgebraMap IG IG : EG →L[ℝ] EG) =
        ContinuousLinearMap.id ℝ EG from MonoidHom.groupLieAlgebraMap_id,
      SmoothForm.mapCoeff_id, LinearMap.id_apply, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ contMDiff_id ?_, SmoothForm.mpullback_id, LinearMap.id_apply]
    funext z
    rw [hφu, Function.comp_apply, ← coe_gaugeDiffeomorph, ← coe_gaugeDiffeomorph,
      ← gaugeDiffeomorph_symm, Diffeomorph.symm_apply_apply, id]
  have h := covariantDerivative_equivOfEquivariant (MonoidHom.id G) mdifferentiableAt_id φ
    (fun b p g ↦ (gaugeEquiv u).map_smul b p g) hφs (fun _ _ ↦ rfl)
    (hA.mpullback_gaugeMap u⁻¹.property) hAA' hσ v
  simpa only [gaugeAction_apply, PrincipalBundle.Equiv.coe_associatedContinuousLinearEquiv] using h

/-- **The gauge action is parallel.** The bundle automorphism `ρ(u)⁻¹` of an associated bundle is
parallel, for the connection induced by `A` on its source and that induced by `Φ_u^* A` on its
target. -/
theorem hom_gaugeAction_inv_eq_zero {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] [FiniteDimensional ℝ EB]
    [T2Space B] [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) (x : B) :
    (covariantDerivative (F := F) A).hom (covariantDerivative (F := F)
        (SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A))
      (fun y ↦ (gaugeAction ℝ F y u⁻¹ : AssociatedBundle G P F y →L[ℝ] AssociatedBundle G P F y))
      x = 0 := by
  have : ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB := .of_le (n := ∞) (by simp)
  obtain ⟨u, rfl⟩ := inv_surjective u
  simp only [inv_inv]
  ext v w
  rw [CovariantDerivative.hom_apply_eq_extend _ _
    ((contMDiff_gaugeAction u).mdifferentiableAt (by norm_num))]
  simpa [sub_eq_zero] using covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA u
    (FiberBundle.mdifferentiableAt_extend IB F w) v

end TauCeti.AssociatedBundle
