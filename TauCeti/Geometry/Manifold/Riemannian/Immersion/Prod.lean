/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod

/-!
# Slices of a Riemannian product

Give `M × N` the product of the Riemannian metrics of `M` and `N`. For `q ∈ N` the slice
`ι_q : M → M × N`, `x ↦ (x, q)`, has differential `v ↦ (v, 0)`, so it is an isometric immersion.
It is totally geodesic: for a vector field `Y` on `M`, the field `dι_q(Y)` along `ι_q` is the
restriction of the product field `(Y, 0)`, whose covariant derivative in the direction `(v, 0)`
is `(∇_v Y, 0) = dι_q(∇_v Y)`, a tangent vector of the slice. In particular every slice is
minimal.

## Main results

* `TauCeti.Manifold.immersionSecondFundamentalFormAt_prodMk_const`: the form vanishes.
* `TauCeti.Manifold.isMinimalImmersion_prodMk_const`: a slice is a minimal immersion.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 2 and 8.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The differential of the slice `x ↦ (x, q)` is `v ↦ (v, 0)`. -/
theorem mfderiv_prodMk_const_apply (q : N) (x : M) (v : TangentSpace I x) :
    mfderiv I (I.prod J) (fun x : M ↦ (x, q)) x v =
      (tangentSpaceProdEquiv (I := I) (J := J) (x, q)).symm (v, 0) := by
  rw [mfderiv_prod_left, tangentSpaceProdEquiv_symm_apply]
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The second fundamental form of a slice of a Riemannian product vanishes. -/
theorem immersionSecondFundamentalFormAt_prodMk_const (q : N) (x : M) :
    immersionSecondFundamentalFormAt (I := I) (leviCivitaConnection (I.prod J) (M × N))
      (fun x : M ↦ (x, q)) x = 0 := by
  ext v w
  have hι : ContMDiffAt I (I.prod J) 2 (fun x : M ↦ (x, q)) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  let Y : Π y : M, TangentSpace I y := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E w
  have h0 : MDiffAt (T% (0 : Π y : N, TangentSpace J y)) q := mdifferentiableAt_zeroSection ..
  have hfield : (fun y ↦ mfderiv I (I.prod J) (fun x : M ↦ (x, q)) y (Y y)) =
      fun y ↦ prodVectorField Y (0 : Π y : N, TangentSpace J y) (y, q) := by
    funext y
    rw [mfderiv_prodMk_const_apply]
    apply (tangentSpaceProdEquiv (I := I) (J := J) (y, q)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]
    rfl
  have hcov : leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y 0) (x, q)
      (mfderiv I (I.prod J) (fun x : M ↦ (x, q)) x v) =
      mfderiv I (I.prod J) (fun x : M ↦ (x, q)) x (leviCivitaConnection I M Y x v) := by
    apply (tangentSpaceProdEquiv (I := I) (J := J) (x, q)).injective
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY h0,
      mfderiv_prodMk_const_apply, mfderiv_prodMk_const_apply]
    simp [CovariantDerivative.zero]
  let X : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E v
  have hxv : X x = v := extend_apply_self E v
  have hxw : Y x = w := extend_apply_self E w
  rw [← hxv, ← hxw, immersionSecondFundamentalFormAt_apply hι hX hY,
    immersionSecondFundamentalForm_def, hfield, alongMap_pullback _ _
      (hι.mdifferentiableAt two_ne_zero) (mdifferentiableAt_prodVectorField hY h0),
    ContinuousLinearMap.comp_apply, hxv]
  change (orthogonalNormalSpace I (I.prod J) (fun x : M ↦ (x, q)) x).starProjection
    (leviCivitaConnection (I.prod J) (M × N) (prodVectorField Y 0) (x, q)
      (mfderiv I (I.prod J) (fun x : M ↦ (x, q)) x v)) = 0
  rw [hcov, starProjection_orthogonalNormalSpace_mfderiv]

/-- A slice of a Riemannian product is a minimal immersion. -/
theorem isMinimalImmersion_prodMk_const (q : N) :
    IsMinimalImmersion I (leviCivitaConnection (I.prod J) (M × N))
      (fun x : M ↦ (x, q)) := by
  refine isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (isLeviCivitaConnection_leviCivitaConnection (I.prod J))
    (contMDiff_id.prodMk contMDiff_const) (fun x v w ↦ ?_)
    (immersionSecondFundamentalFormAt_prodMk_const q)
  rw [mfderiv_prodMk_const_apply, mfderiv_prodMk_const_apply, inner_tangentSpace_prod]
  simp

end TauCeti.Manifold
