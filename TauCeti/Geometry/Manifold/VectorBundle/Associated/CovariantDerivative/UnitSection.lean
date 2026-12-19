/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Unit sections of complex associated bundles

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act
isometrically on a finite-dimensional complex inner product space `F`, so that the induced covariant
derivative `∇ = TauCeti.AssociatedBundle.covariantDerivative A` on `V = P ×_G F` is compatible with
the Hermitian fibre metric (`TauCeti.AssociatedBundle.mvfderiv_inner_eq`). Give the fibres the real
inner product `Re ⟪·, ·⟫`, and let `J` be the multiplication by `i`.

For a section `u` of unit length near `x`, the real part `Re ⟪u, ∇_v u⟫` vanishes because `∇` is
metric (`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`), and the imaginary part
is the phase form `θ(v) = ⟪i u, ∇_v u⟫` of `u` (`CovariantDerivative.phaseForm_apply_eq_im_inner`).
Hence `⟪∇_v u, u⟫ = 0` at `x` as soon as the phase form of `u` vanishes there
(`TauCeti.AssociatedBundle.inner_covariantDerivative_apply_self_eq_zero`): `∇_v u` is then
Hermitian orthogonal to `u`, as for the connection adapted to `u`
(`CovariantDerivative.unitSectionConnection`).

The real inner product of `F` is a separate instance with the same norm, so it is the real part of
the Hermitian inner product (`TauCeti.inner_real_eq_re_inner`); for a particular model it is
`InnerProductSpace.complexToReal`, made a local instance on the model.

## Main results

* `TauCeti.AssociatedBundle.inner_covariantDerivative_apply_self_eq_zero`: a unit section with
  vanishing phase form has `⟪∇u, u⟫ = 0`.
-/

public section

open Bundle Manifold Filter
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
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F] [IsIsometricSMul G F]
  [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **A unit section with vanishing phase form has covariant derivative orthogonal to `ℂ u`.** For
a connection form `A` and a section `u` of unit length near `x`, differentiable at `x`, whose phase
form for the induced connection vanishes at `x`, `⟪∇_v u, u⟫ = 0` there: the real part vanishes
because `‖u‖` is constant near `x` and `∇` is metric, and the imaginary part is the phase form. -/
theorem inner_covariantDerivative_apply_self_eq_zero
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A)
    {J : Π x, AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x}
    (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) {u : Π x, AssociatedBundle G P F x} {x : B}
    (hu : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (u y)) x)
    (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (hθ : (covariantDerivative A).phaseForm J u x = 0)
    (v : TangentSpace IB x) :
    ⟪covariantDerivative A u x v, u x⟫_ℂ = 0 := by
  have : ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB :=
    contMDiffVectorBundle (𝕜 := ℝ) IG
  -- The real part `⟪∇_v u, u⟫_ℝ` vanishes since the induced connection is metric.
  have hre :=
    (isMetricCompatible_covariantDerivative hA).inner_apply_self_eq_zero_of_eventually_norm_eq_one
      hu hu₁ v
  rw [inner_real_eq_re_inner ℂ] at hre
  have him := (covariantDerivative A).phaseForm_apply_eq_im_inner J u hJ x v
  rw [hθ, zero_apply, ← inner_conj_symm, Complex.conj_im] at him
  exact Complex.ext hre (neg_eq_zero.mp him.symm)

end TauCeti.AssociatedBundle
