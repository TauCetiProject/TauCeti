/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.BilinMap
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Induced connections are metric for invariant fibre metrics

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act smoothly
and linearly on a finite-dimensional real normed space `F`. Then `A` induces the covariant
derivative `∇ = TauCeti.AssociatedBundle.covariantDerivative A` on the associated bundle
`V = P ×_G F`. A continuous bilinear map `β` on `F` invariant under `G` induces a fibre map `β_x`
on `V` (`TauCeti.AssociatedBundle.bilinMap`), and this file proves the Leibniz rule

`d(β(σ, τ)) v = β(∇_v σ, τ) + β(σ, ∇_v τ)`

for sections `σ`, `τ` differentiable at the base point
(`TauCeti.AssociatedBundle.mvfderiv_bilinMap_eq`). For an isometric action of `G` on a
finite-dimensional real or complex inner product space `F`, the inner product, viewed as a real
bilinear map, is such a map, so `∇` is compatible with the invariant fibre metric of
`TauCeti.AssociatedBundle`:

`d⟪σ, τ⟫ v = ⟪∇_v σ, τ⟫ + ⟪σ, ∇_v τ⟫`

with the real or Hermitian inner product (`TauCeti.AssociatedBundle.mvfderiv_inner_eq`). For a real
inner product space `F` this is Mathlib's `CovariantDerivative.IsMetricCompatible`
(`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`).

The proof reads both sections in the preferred section `s₀` of `P` at the base point, as
`σ = [s₀, u]` and `τ = [s₀, w]` (`TauCeti.AssociatedBundle.mk_symm_one_trivializationAt_snd`).
Since `β` is invariant, `β(σ, τ) = β(u, w)` near the base point, and the local expression
`∇[s₀, u] = [s₀, du + (s₀^* A)_F u]`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) reduces the claim to the
product rule for `β(u, w)` together with the skewness `β(ξ_F u, w) = -β(u, ξ_F w)` of the
infinitesimal action of the Lie algebra (`ContinuousLinearMap.apply_fundamentalLinearMap_left`).

## Main results

* `TauCeti.AssociatedBundle.mvfderiv_bilinMap_eq`: the induced covariant derivative satisfies the
  Leibniz rule for every invariant continuous bilinear map.
* `TauCeti.AssociatedBundle.inner_eq_bilinMap`: the invariant fibre metric is the fibre map
  induced by the inner product of `F`.
* `TauCeti.AssociatedBundle.mvfderiv_inner_eq`: the induced covariant derivative is compatible
  with the real or Hermitian invariant fibre metric.
* `TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`: for a real invariant fibre
  metric, the induced covariant derivative is metric compatible.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.10 (induced covariant derivatives).
-/

public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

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

section BilinMap

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Induced connections preserve invariant pairings.** For a connection form `A` and a continuous
bilinear map `β` on `F` invariant under `G`, the covariant derivative induced by `A` on `P ×_G F`
satisfies the Leibniz rule for the induced fibre map `β_x`
(`TauCeti.AssociatedBundle.bilinMap`): for sections `σ` and `τ` differentiable at `x`,

`d(β(σ, τ)) v = β(∇_v σ, τ) + β(σ, ∇_v τ)`. -/
theorem mvfderiv_bilinMap_eq {β : F →L[ℝ] F →L[ℝ] W}
    (hβ : ∀ (g : G) (u w : F), β (g • u) (g • w) = β u w)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {σ τ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (τ y)) x)
    (v : TangentSpace IB x) :
    mvfderiv IB (fun y ↦ bilinMap G P β y (σ y) (τ y)) x v =
      bilinMap G P β x (covariantDerivative A σ x v) (τ x) +
        bilinMap G P β x (σ x) (covariantDerivative A τ x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have hnhds :=
    (trivializationAt G P x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P x)
  have hs :=
    PrincipalBundle.mdifferentiableAt_preferredSection (IB := IB) (IG := IG) (G := G) (P := P) x
  rw [PrincipalBundle.preferredSection_def] at hs
  -- The preferred section `s₀` of `P` at `x`, and the coordinates `u`, `w` of `σ`, `τ` in the
  -- preferred chart of the associated bundle at `x`.
  set s₀ : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set e := trivializationAt F (AssociatedBundle G P F) x
  set u : B → F := fun y ↦ (e ⟨y, σ y⟩).2
  set w : B → F := fun y ↦ (e ⟨y, τ y⟩).2
  have hu : MDifferentiableAt IB 𝓘(ℝ, F) u x := (mdifferentiableAt_section _ σ).mp hσ
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) w x := (mdifferentiableAt_section _ τ).mp hτ
  have hσu : ∀ᶠ y in 𝓝 x, σ y = mk G (s₀ y) (u y) := by
    filter_upwards [hnhds] with y hy using (mk_symm_one_trivializationAt_snd hy (σ y)).symm
  have hτw : ∀ᶠ y in 𝓝 x, τ y = mk G (s₀ y) (w y) := by
    filter_upwards [hnhds] with y hy using (mk_symm_one_trivializationAt_snd hy (τ y)).symm
  -- Near `x`, the pairing of the sections is that of their coordinates.
  have hpair : (fun y ↦ bilinMap G P β y (σ y) (τ y)) =ᶠ[𝓝 x] fun y ↦ (β ∘ u) y (w y) := by
    filter_upwards [hnhds] with y hy using (bilinMap_trivializationAt hβ hy (σ y) (τ y)).symm
  rw [hpair.mvfderiv_eq, mvfderiv_clm_apply (β.mdifferentiableAt.comp x hu) hw,
    β.mvfderiv_comp_apply hu, Function.comp_apply,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hu hσu,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hw hτw, hσu.self_of_nhds,
    hτw.self_of_nhds, bilinMap_mk hβ, bilinMap_mk hβ, map_add, map_add, add_apply]
  -- The Lie algebra acts by skew maps for `β`, so the two zeroth-order terms cancel.
  set a : GroupLieAlgebra IG G := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s₀ y⟩) A.val x ![v]
  rw [β.apply_fundamentalLinearMap_left hβ a (u x) (w x)]
  abel

end BilinMap

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F] [IsIsometricSMul G F]

/-- **The invariant fibre metric is an induced fibre map.** For an isometric linear action of `G`
on the real or complex inner product space `F`, the fibre inner product of `P ×_G F` is the fibre
map (`TauCeti.AssociatedBundle.bilinMap`) induced by the inner product of `F`, viewed as a
continuous `ℝ`-bilinear map. -/
theorem inner_eq_bilinMap {b : B} (v w : AssociatedBundle G P F b) :
    ⟪v, w⟫_𝕜 =
      bilinMap G P (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := F)).toContinuousLinearMap b v w := by
  obtain ⟨p, v, rfl⟩ := exists_mk v
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (F := F) p).2 w
  rw [inner_mk, bilinMap_mk isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul,
    IsBoundedBilinearMap.toContinuousLinearMap_apply]

variable [FiniteDimensional ℝ F] [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **Induced connections are metric.** For a connection form `A` and an isometric linear action
of `G` on the real or complex inner product space `F`, the covariant derivative induced by `A` on
`P ×_G F` is compatible with the invariant fibre metric: for sections `σ` and `τ` differentiable
at `x`,

`d⟪σ, τ⟫ v = ⟪∇_v σ, τ⟫ + ⟪σ, ∇_v τ⟫`. -/
theorem mvfderiv_inner_eq {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {σ τ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (τ y)) x)
    (v : TangentSpace IB x) :
    mvfderiv IB (fun y ↦ ⟪σ y, τ y⟫_𝕜) x v =
      ⟪covariantDerivative A σ x v, τ x⟫_𝕜 + ⟪σ x, covariantDerivative A τ x v⟫_𝕜 := by
  simp only [inner_eq_bilinMap]
  exact mvfderiv_bilinMap_eq isBoundedBilinearMap_inner_toContinuousLinearMap_smul_smul hA hσ hτ v

end RCLike

section Real

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [IsIsometricSMul G F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  [ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB]

/-- **Induced connections are metric compatible.** For a connection form `A` and an isometric
linear action of `G` on the real inner product space `F`, the covariant derivative induced by `A`
on `P ×_G F` is compatible with the invariant fibre metric. The smooth vector bundle structure is
supplied by `TauCeti.AssociatedBundle.contMDiffVectorBundle`. -/
theorem isMetricCompatible_covariantDerivative
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) :
    (covariantDerivative (F := F) A).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  exact fun _ hσ hτ ↦ mvfderiv_inner_eq hA hσ hτ _

end Real

end TauCeti.AssociatedBundle
