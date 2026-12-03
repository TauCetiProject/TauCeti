/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge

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

The proof needs no computation in the Lie algebra. Near `x` write `σ = [s, w]` along a local
section `s` of `P`. Then `ρ(u) σ = [Φ_u ∘ s, w]`, and the local potential of `u · A` along
`Φ_u ∘ s` is the pullback of `A` along `Φ_{u⁻¹} ∘ Φ_u ∘ s = s`. The local expression
`∇^A [s, w] = [s, dw + (s^* A)_F w]` of the induced connection
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`), applied along `s` and
along `Φ_u ∘ s`, gives the same coefficient `dw + (s^* A)_F w` in the frames `s` and `Φ_u ∘ s`; and
`ρ(u)` carries the class in the first frame to the class in the second.

For a commutative structure group, such as the circle group of a Hermitian line bundle, the
transformed connection is `u · A = A + (u⁻¹)^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_of_isMulCommutative` applied to
`u⁻¹`), which is `A - u⁻¹ du` in matrix notation.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction`:
  `∇^{u · A} (ρ(u) σ) = ρ(u) (∇^A σ)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 and §11.8 (the gauge group, and connections induced on associated bundles).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite TauCeti.PrincipalBundle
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
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **Gauge covariance of the induced covariant derivative.** Let `A` be a connection form, `u` a
gauge transformation and `σ` a section of `P ×_G F` differentiable at `x`. The covariant derivative
induced by the transformed connection `u · A = (Φ_{u⁻¹})^* A` of the transformed section
`y ↦ ρ(u) (σ y)` is the transform of the covariant derivative of `σ`:

`∇^{u · A}_v (ρ(u) σ) = ρ(u) (∇^A_v σ)`. -/
theorem covariantDerivative_mpullback_gaugeMap_inv_gaugeAction
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) A)
        (fun y ↦ gaugeAction ℝ F y u (σ y)) x v =
      gaugeAction ℝ F x u (covariantDerivative A σ x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  -- Near `x`, `σ = [s, w]` with `s` the preferred section of `P` at `x`.
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set w : B → F := fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2
  have hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x := by
    rw [← preferredSection_def]
    exact mdifferentiableAt_preferredSection x
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) w x := (mdifferentiableAt_section_iff IB σ).1 hσ
  have hσs : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (w y) := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P x)] with y hy
    exact (mk_symm_one_trivializationAt_snd hy (σ y)).symm
  -- The gauge transform of `σ` is `[s', w]` for the local section `s' = Φ_u ∘ s` of `P`.
  set s' : ∀ y, P y := fun y ↦ (gaugeEquiv u).toEquiv y (s y)
  have hs's : (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s' y⟩) =
      gaugeMap u ∘ fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩ :=
    funext fun y ↦ homeomorph_gaugeEquiv_toEquiv u y (s y)
  have hs' : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s' y⟩) x := by
    rw [hs's]
    exact ((contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) _).mdifferentiableAt
      (by simp) |>.comp x hs
  have huσ : ∀ᶠ y in 𝓝 x, gaugeAction ℝ F y u (σ y) = mk G (s' y) (w y) := by
    filter_upwards [hσs] with y hy
    rw [hy, gaugeAction_apply, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk]
  -- The local potential of `(Φ_{u⁻¹})^* A` along `s'` is that of `A` along `Φ_{u⁻¹} ∘ s' = s`.
  have hpot : mpullback (F := EG) IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s' y⟩)
        (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) A).val x =
      mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x := by
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at hs'
      (((contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) _).mdifferentiableAt
        (by simp)), hs's, ← Function.comp_assoc]
    congr 1
    funext y
    rw [Function.comp_apply, Function.comp_apply, ← coe_gaugeDiffeomorph, ← coe_gaugeDiffeomorph,
      ← gaugeDiffeomorph_symm, Diffeomorph.symm_apply_apply]
  -- Both sides are the class of the same coefficient, in the frame `s'`.
  rw [covariantDerivative_apply_of_eventuallyEq_mk (hA.mpullback_gaugeMap u⁻¹.property) hs' hw huσ,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hw hσs, hpot, gaugeAction_apply,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk]

end TauCeti.AssociatedBundle
