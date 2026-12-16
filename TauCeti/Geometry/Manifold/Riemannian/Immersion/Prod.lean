/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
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

Adapted from Giada Franz's formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/tree/06591152bd92304f5abc49c038bd1eeee1b46e0a).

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

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The second fundamental form of a slice of a Riemannian product vanishes. -/
@[simp]
theorem immersionSecondFundamentalFormAt_prodMk_const (q : N) (x : M) :
    immersionSecondFundamentalFormAt (I := I) (leviCivitaConnection (I.prod J) (M × N))
      (fun x : M ↦ (x, q)) x = 0 := by
  ext v w
  have hι : ContMDiffAt I (I.prod J) 2 (fun x : M ↦ (x, q)) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  let X : Π y : M, TangentSpace I y := extend E v
  let Y : Π y : M, TangentSpace I y := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E w
  have hxv : X x = v := extend_apply_self E v
  have hxw : Y x = w := extend_apply_self E w
  rw [← hxv, ← hxw, immersionSecondFundamentalFormAt_apply hι hX hY,
    immersionSecondFundamentalForm_def, alongMap_leviCivitaConnection_prodMk_const q hY,
    starProjection_orthogonalNormalSpace_mfderiv]
  simp only [zero_apply]

/-- A slice of a Riemannian product is a minimal immersion. -/
theorem isMinimalImmersion_prodMk_const (q : N) :
    IsMinimalImmersion I (leviCivitaConnection (I.prod J) (M × N))
      (fun x : M ↦ (x, q)) := by
  refine isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (isLeviCivitaConnection_leviCivitaConnection (I.prod J))
    (contMDiff_id.prodMk contMDiff_const) (fun x v w ↦ ?_)
    (immersionSecondFundamentalFormAt_prodMk_const q)
  rw [mfderiv_prod_left]
  -- `exact` identifies `inl v` with `(v, 0)`. `rw` cannot use `inl_apply`: the vectors have type
  -- `TangentSpace (I.prod J) (x, q)`, a product only after unfolding `TangentSpace`.
  exact inner_tangentSpace_prod_mk_zero (x, q) v w

end TauCeti.Manifold
