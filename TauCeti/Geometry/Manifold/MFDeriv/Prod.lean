/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Derivatives of maps that factor through a projection

A map `g ∘ Prod.fst` on a product `M × N` depends on the first factor only, and its derivative at
`p` is the derivative of `g` at `p.1` applied to the first component of a tangent vector; similarly
for `g ∘ Prod.snd`. No differentiability hypothesis is needed: when `g` is not differentiable at
`p.1`, neither is `g ∘ Prod.fst` at `p`, since `g` is recovered from it by composing with
`x ↦ (x, p.2)`, so both derivatives vanish.

These are the chain-rule identities used to differentiate functions of one factor along vector
fields on a product manifold.

## Main results

* `TauCeti.mfderiv_comp_fst` and `TauCeti.mfderiv_comp_snd`: the derivative of a map that factors
  through a projection.
* `TauCeti.mfderiv_fst_apply` and `TauCeti.mfderiv_snd_apply`: the derivatives of the projections
  take the corresponding component of a tangent vector.
* `TauCeti.mvfderiv_comp_fst_apply` and `TauCeti.mvfderiv_comp_snd_apply`: the same for
  vector-valued functions, applied to a tangent vector.
* `TauCeti.mvfderiv_apply_eq_of_eventually_forall_eq`: the same for a function that agrees with a
  function of the first factor only for second coordinates near a point.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_apply`: the derivative of a separated sum
  `f ∘ Prod.fst + g ∘ Prod.snd` sends `(u, w)` to `df(u) + dg(w)`.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_eq_zero_iff` and
  `TauCeti.mfderiv_comp_fst_add_comp_snd_eq_zero_iff`: the differential of a separated sum vanishes
  at `p` exactly when the differentials of `f` at `p.1` and of `g` at `p.2` both vanish. For
  real-valued `f` and `g`: the critical points of the separated sum are the pairs of critical
  points.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd` and
  `TauCeti.mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd`: the same, read in the
  product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`) for the model
  `𝓘(𝕜, E × E')`.
* `ContinuousLinearMap.mvfderiv_comp_fst_apply` and `ContinuousLinearMap.mvfderiv_comp_snd_apply`:
  the derivative of a continuous linear map applied to a vector-valued function of one factor.
* `TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply`: the product rule for a function of the first
  factor times a function of the second factor.
* `TauCeti.mvfderiv_comp_fst_apply_eq_smul_deriv` and
  `TauCeti.mvfderiv_comp_snd_apply_eq_smul_deriv`: for a scalar first, respectively second, factor,
  the derivative of a function of that factor in terms of the one-variable derivative `deriv`.
* `TauCeti.mvfderiv_const_mul_fst_apply`: the derivative of `(t, x) ↦ c * t`.
* `TauCeti.mvfderiv_comp_prodMap_apply`: the derivative composed with `id × A` is the derivative
  on the pair `(v.1, A v.2)`.
* `TauCeti.mvfderiv_curry_left`, `TauCeti.mvfderiv_curry_right`: the derivative of a slice with
  fixed second, respectively first, coordinate.
* `TauCeti.mvfderiv_diag_eq_add`: the derivative of `x ↦ S(x, x)` is the sum of the two
  partial derivatives of `S` on the diagonal.
* `TauCeti.mvfderiv_comp_prodMk_apply`: the chain rule for `y ↦ S(f y, g y)`, as the sum of the
  partial derivatives of `S` applied to the derivatives of `f` and `g`.
* `TauCeti.mfderiv_inr_eq_zero_of_forall_apply_eq`: a map constant on a slice `{p} × N` has
  differential vanishing on the vectors tangent to that slice.
* `HasDerivAt.mvfderiv_comp_fst_apply`: the derivative of a function of the scalar coordinate of
  `𝕜 × N`.
* `TauCeti.mfderiv_fst_mfderiv_prodMkLeft`, `TauCeti.mfderiv_snd_mfderiv_prodMkLeft`,
  `TauCeti.mfderiv_fst_mfderiv_prodMkRight` and `TauCeti.mfderiv_snd_mfderiv_prodMkRight`: the
  derivatives of the projections on the vectors tangent to the slices `M × {y}` and `{x} × N`.
* `TauCeti.mfderiv_prodMap_comp_prodMkLeft` and `TauCeti.mfderiv_prodMap_comp_prodMkRight`:
  composing the differential of `Prod.map f g` with a slice inclusion commutes with the
  differential on the varied factor.
* `TauCeti.mfderiv_prodMap_apply_fst`: the differential of `Prod.map f g` acts on the first
  component of a tangent vector by the differential of `f`.
* `TauCeti.mfderiv_extChartAt_prod_apply`: the derivative of a product chart acts on each
  component through the derivative of the chart of that factor.
* `TauCeti.mfderivWithin_extChartAt_symm_prod_apply`: the derivative of the inverse of a product
  chart acts on each component through the derivative of the inverse chart of that factor;
  `TauCeti.mfderiv_extChartAt_symm_prod_apply` is the same for `mfderiv` without boundary.
* `TauCeti.mfderiv_extChartAt_symm_prod_modelSpace_apply`: when the second factor is a model
  space, the derivative of the inverse product chart is the identity on that factor.
* `TauCeti.mdifferentiableOn_modelSpace_prod_iff_differentiableOn`: on a product with a model
  space, differentiability on a product set inside a chart source is equivalent to Fréchet
  differentiability of the chart expression.
* `MDifferentiableAt.hasLeftInverse_mfderiv_fst_prod_iff`: the differential of a
  parameter-preserving map splits exactly when the differential of its slice splits.
* `MDifferentiableAt.injective_mfderiv_fst_prod_iff`: the differential of a
  parameter-preserving map is injective exactly when the differential of its slice is.
* `TauCeti.mfderiv_prod_left_apply`: the derivative of the slice inclusion `z ↦ (z, y)` sends `v` to
  `(v, 0)`.
* `TauCeti.mfderiv_prod_right_apply`: the derivative of the slice inclusion `z ↦ (x, z)` sends `v`
  to `(0, v)`.
* `TauCeti.mfderiv_swap`: the derivative of the exchange of factors exchanges the components.
* `MDifferentiableAt.mfderiv_prodMk_apply`: the derivative of a pair of maps `x ↦ (f x, g x)`
  sends `v` to `(df v, dg v)`.
* `TauCeti.hasMFDerivAt_diag` and `TauCeti.mfderiv_diag_apply`: the derivative of the diagonal
  map `x ↦ (x, x)` sends `v` to `(v, v)`.
* `MDifferentiableAt.curry_left` and `MDifferentiableAt.curry_right`: a curried function
  differentiable jointly is differentiable in each variable separately.
* `MDifferentiableAt.mfderiv_uncurry_apply_zero_mk`: the differential of an uncurried family on
  a vertical vector `(0, v)` is the differential of the member of the family on `v`.
* `MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq`: the differential of a map restricting
  to `g` on a slice `M × {y}` is the differential of `g` on horizontal vectors `(u, 0)`.
* `MDifferentiableAt.mfderiv_apply_inr_eq_of_eventuallyEq`: the differential of a map restricting
  to `g` on a slice `{x} × M'` is the differential of `g` on vertical vectors `(0, u)`;
  `MDifferentiableAt.mfderiv_apply_zero_mk_of_forall_eq` is the case of a family starting at the
  identity.
* `MDifferentiableAt.mfderiv_eq_zero_of_eventuallyEq_const`: a map which is constant along both
  slices through a point has vanishing differential there, and
  `MDifferentiableAt.mfderiv_comp_diag_eq_zero_of_eventuallyEq_const`: so does its restriction to
  the diagonal.
* `MDifferentiableAt.mfderiv_uncurry_apply_mfderiv_uncurry_apply`: the differential of a family
  inverse at each parameter to another undoes the differential of that family, keeping the
  parameter direction.
* `MDifferentiableAt.mfderiv_snd_sub_fst_eq_mfderiv_of_mem_graph`: a curve on the graphs of a
  family of maps through the identity has velocity whose components differ by the infinitesimal
  motion of the family.

* `MDifferentiableAt.mfderiv_fst_apply` and `MDifferentiableAt.mfderiv_snd_apply`: the
  differential of a coordinate of a map into a product.
* `MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct`: the derivative of a
  fibre-product condition `(f y).2 = (g y).1`.
* `MDifferentiableAt.snd_mfderiv_apply_of_forall_snd_eq`: the differential of a map of products
  preserving the second coordinate preserves the second component of tangent vectors.
* `MDifferentiableAt.mfderiv_prodMk_fst_snd_comp_apply`: the differential of
  `y ↦ ((φ (a y)).1, (ψ (b y)).2)`.
* `MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct_comp`: the derivative of a
  fibre-product condition `(φ (a y)).2 = (ψ (b y)).1` along maps `a` and `b`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of `g ∘ Prod.fst` at `p` is the derivative of `g` at `p.1` applied to the first
component. No differentiability is needed: both sides vanish when `g` is not differentiable. -/
theorem mfderiv_comp_fst (g : M → M'') (p : M × N) :
    mfderiv (I.prod J) I'' (g ∘ Prod.fst) p =
      (mfderiv I I'' g p.1).comp (ContinuousLinearMap.fst 𝕜 (TangentSpace I p.1)
        (TangentSpace J p.2)) := by
  by_cases hg : MDifferentiableAt I I'' g p.1
  · rw [mfderiv_comp p hg mdifferentiableAt_fst, mfderiv_fst]
    -- The sides differ only in the tangent-space index `(g ∘ Prod.fst) p`, which is `g p.1`.
    rfl
  · have hι : MDifferentiableAt I (I.prod J) (fun x : M ↦ (x, p.2)) p.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcomp : ¬MDifferentiableAt (I.prod J) I'' (g ∘ Prod.fst) p := fun h ↦
      hg (h.comp_of_eq _ hι (Prod.mk.eta (p := p)))
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hcomp,
      ContinuousLinearMap.zero_comp]
    -- Both zeros live in the same space of linear maps, up to the index of the target tangent
    -- space.
    rfl

/-- The derivative of `g ∘ Prod.snd` at `p` is the derivative of `g` at `p.2` applied to the second
component. No differentiability is needed: both sides vanish when `g` is not differentiable. -/
theorem mfderiv_comp_snd (g : N → M'') (p : M × N) :
    mfderiv (I.prod J) I'' (g ∘ Prod.snd) p =
      (mfderiv J I'' g p.2).comp (ContinuousLinearMap.snd 𝕜 (TangentSpace I p.1)
        (TangentSpace J p.2)) := by
  by_cases hg : MDifferentiableAt J I'' g p.2
  · rw [mfderiv_comp p hg mdifferentiableAt_snd, mfderiv_snd]
    -- The sides differ only in the tangent-space index `(g ∘ Prod.snd) p`, which is `g p.2`.
    rfl
  · have hι : MDifferentiableAt J (I.prod J) (fun y : N ↦ (p.1, y)) p.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hcomp : ¬MDifferentiableAt (I.prod J) I'' (g ∘ Prod.snd) p := fun h ↦
      hg (h.comp_of_eq _ hι (Prod.mk.eta (p := p)))
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hcomp,
      ContinuousLinearMap.zero_comp]
    -- Both zeros live in the same space of linear maps, up to the index of the target tangent
    -- space.
    rfl

/-- The derivative of the first projection sends a tangent vector on a product to its first
component. -/
theorem mfderiv_fst_apply (p : M × N) (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) I Prod.fst p v = v.1 := by
  rw [mfderiv_fst]
  -- `ContinuousLinearMap.fst` is the first projection by definition. Its domain, the product of
  -- the coordinate tangent spaces, is the tangent space of the product only by definition, so
  -- `ContinuousLinearMap.coe_fst'` cannot be rewritten here.
  rfl

/-- The derivative of the second projection sends a tangent vector on a product to its second
component. -/
theorem mfderiv_snd_apply (p : M × N) (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) J Prod.snd p v = v.2 := by
  rw [mfderiv_snd]
  -- `ContinuousLinearMap.snd` is the second projection by definition. Its domain, the product of
  -- the coordinate tangent spaces, is the tangent space of the product only by definition, so
  -- `ContinuousLinearMap.coe_snd'` cannot be rewritten here.
  rfl

/-- The derivative of the slice inclusion `z ↦ (x, z)` sends a tangent vector `v` to `(0, v)`. -/
theorem mfderiv_prod_right_apply (x : M) (y : N) (v : TangentSpace J y) :
    mfderiv J (I.prod J) (fun z : N ↦ (x, z)) y v = ((0 : TangentSpace I x), v) := by
  rw [mfderiv_prod_right]
  -- As in `TauCeti.mfderiv_fst_apply`, the tangent space of the product is the product of the
  -- tangent spaces by definition.
  exact ContinuousLinearMap.inr_apply v

/-- The derivative of the slice inclusion `z ↦ (z, y)` into a product sends a tangent vector `v` to
`(v, 0)`. -/
theorem mfderiv_prod_left_apply (x : M) (y : N) (v : TangentSpace I x) :
    mfderiv I (I.prod J) (fun z : M ↦ (z, y)) x v = (v, (0 : TangentSpace J y)) := by
  rw [mfderiv_prod_left]
  -- As in `TauCeti.mfderiv_fst_apply`, the tangent space of the product is the product of the
  -- tangent spaces by definition.
  exact ContinuousLinearMap.inl_apply v

/-- The first projection is left inverse to the horizontal slice inclusion `x' ↦ (x', y)`, so its
derivative undoes that of the inclusion. -/
theorem mfderiv_fst_mfderiv_prodMkLeft (x : M) (y : N) (v : TangentSpace I x) :
    mfderiv (I.prod J) I Prod.fst (x, y)
      (mfderiv I (I.prod J) (fun x' : M ↦ (x', y)) x v) = v := by
  rw [mfderiv_fst, mfderiv_prod_left]
  -- The projection of `inl v` is `v` by definition, as in `TauCeti.mfderiv_fst_apply`.
  rfl

/-- The second projection is constant on the horizontal slice `M × {y}`, so its derivative vanishes
on the vectors tangent to that slice. -/
theorem mfderiv_snd_mfderiv_prodMkLeft (x : M) (y : N) (v : TangentSpace I x) :
    mfderiv (I.prod J) J Prod.snd (x, y)
      (mfderiv I (I.prod J) (fun x' : M ↦ (x', y)) x v) = 0 := by
  rw [mfderiv_snd, mfderiv_prod_left]
  -- The projection of `inl v` is `0` by definition, as in `TauCeti.mfderiv_snd_apply`.
  rfl

/-- The first projection is constant on the vertical slice `{x} × N`, so its derivative vanishes on
the vectors tangent to that slice. -/
theorem mfderiv_fst_mfderiv_prodMkRight (x : M) (y : N) (v : TangentSpace J y) :
    mfderiv (I.prod J) I Prod.fst (x, y)
      (mfderiv J (I.prod J) (fun y' : N ↦ (x, y')) y v) = 0 := by
  rw [mfderiv_fst, mfderiv_prod_right]
  -- The projection of `inr v` is `0` by definition, as in `TauCeti.mfderiv_fst_apply`.
  rfl

/-- The second projection is left inverse to the vertical slice inclusion `y' ↦ (x, y')`, so its
derivative undoes that of the inclusion. -/
theorem mfderiv_snd_mfderiv_prodMkRight (x : M) (y : N) (v : TangentSpace J y) :
    mfderiv (I.prod J) J Prod.snd (x, y)
      (mfderiv J (I.prod J) (fun y' : N ↦ (x, y')) y v) = v := by
  rw [mfderiv_snd, mfderiv_prod_right]
  -- The projection of `inr v` is `v` by definition, as in `TauCeti.mfderiv_snd_apply`.
  rfl

/-- The derivative of the exchange of factors `Prod.swap : M × N → N × M` exchanges the two
components of a tangent vector. -/
theorem mfderiv_swap (p : M × N) :
    mfderiv (I.prod J) (J.prod I) Prod.swap p =
      (ContinuousLinearMap.snd 𝕜 (TangentSpace I p.1) (TangentSpace J p.2)).prod
        (ContinuousLinearMap.fst 𝕜 (TangentSpace I p.1) (TangentSpace J p.2)) := by
  -- `mfderiv_prodMk` applies to a pair of maps, so unfold `Prod.swap` to its pair expression.
  rw [show (Prod.swap : M × N → N × M) = fun q ↦ (q.2, q.1) from rfl,
    mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
  -- The sides differ only in the target tangent-space index, `(p.2, p.1)` or `Prod.swap p`.
  rfl

/-- The diagonal map `x ↦ (x, x)` has as derivative the pair of the identity tangent maps. No
smoothness of `M` is needed. -/
theorem hasMFDerivAt_diag (x : M) :
    HasMFDerivAt I (I.prod I) (fun x : M ↦ (x, x)) x
      ((ContinuousLinearMap.id 𝕜 (TangentSpace I x)).prod
        (ContinuousLinearMap.id 𝕜 (TangentSpace I x))) :=
  (hasMFDerivAt_id x).prodMk (hasMFDerivAt_id x)

/-- The derivative of a pair of maps `x ↦ (f x, g x)` into a product manifold acts componentwise:
it sends a tangent vector `v` to `(df v, dg v)`. -/
theorem _root_.MDifferentiableAt.mfderiv_prodMk_apply {f : M → N} {g : M → M''} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt I I'' g x) (v : TangentSpace I x) :
    mfderiv I (J.prod I'') (fun x ↦ (f x, g x)) x v =
      (mfderiv I J f x v, mfderiv I I'' g x v) := by
  rw [mfderiv_prodMk hf hg]
  -- As in `TauCeti.mfderiv_fst_apply`, the tangent space of the product is the product of the
  -- tangent spaces by definition, so the pair is a tangent vector at `(f x, g x)`.
  exact ContinuousLinearMap.prod_apply _ _ v

/-- The derivative of the diagonal map `x ↦ (x, x)` sends a tangent vector `v` to `(v, v)`. -/
theorem mfderiv_diag_apply (x : M) (v : TangentSpace I x) :
    mfderiv I (I.prod I) (fun x : M ↦ (x, x)) x v = (v, v) := by
  have h := (mdifferentiableAt_id (I := I) (x := x)).mfderiv_prodMk_apply mdifferentiableAt_id v
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at h
  exact h

/-- The derivative of a vector-valued function of the first factor, read on a product. -/
theorem mvfderiv_comp_fst_apply (g : M → F) (p : M × N) (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (g ∘ Prod.fst) p v = mvfderiv I g p.1 v.1 := by
  rw [mvfderiv, mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_comp_fst]
  -- The identifications `NormedSpace.fromTangentSpace` at `(g ∘ Prod.fst) p` and at `g p.1` agree,
  -- as these points are equal by definition.
  rfl

open Topology in
/-- **The derivative of a function of the first factor near a slice.** If, for second coordinates
near `p.2`, a function `G` on a product agrees with `g` of the first coordinate, then its derivative
at `p` is the derivative of `g` at `p.1` applied to the first component. -/
theorem mvfderiv_apply_eq_of_eventually_forall_eq {G : M × N → F} {g : M → F} {p : M × N}
    (hG : ∀ᶠ y in 𝓝 p.2, ∀ x, G (x, y) = g x) (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) G p v = mvfderiv I g p.1 v.1 := by
  have hev : G =ᶠ[𝓝 p] g ∘ Prod.fst :=
    ((continuous_snd.tendsto p).eventually hG).mono fun z hz ↦ hz z.1
  rw [hev.mvfderiv_eq, mvfderiv_comp_fst_apply]

/-- The derivative of a vector-valued function of the second factor, read on a product. -/
theorem mvfderiv_comp_snd_apply (g : N → F) (p : M × N) (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (g ∘ Prod.snd) p v = mvfderiv J g p.2 v.2 := by
  rw [mvfderiv, mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_comp_snd]
  -- The identifications `NormedSpace.fromTangentSpace` at `(g ∘ Prod.snd) p` and at `g p.2` agree,
  -- as these points are equal by definition.
  rfl

/-- **The derivative of a separated sum.** When `f` is differentiable at `p.1` and `g` at `p.2`,
the derivative of `f ∘ Prod.fst + g ∘ Prod.snd` sends a tangent vector `v` at `p` to
`df(v.1) + dg(v.2)`. -/
theorem mvfderiv_comp_fst_add_comp_snd_apply {f : M → F} {g : N → F} {p : M × N}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f p.1) (hg : MDifferentiableAt J 𝓘(𝕜, F) g p.2)
    (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) p v =
      mvfderiv I f p.1 v.1 + mvfderiv J g p.2 v.2 := by
  rw [mvfderiv_add (hf.comp p mdifferentiableAt_fst) (hg.comp p mdifferentiableAt_snd), add_apply,
    mvfderiv_comp_fst_apply, mvfderiv_comp_snd_apply]

/-- **The differential of a separated sum vanishes exactly where both differentials vanish.** When
`f` is differentiable at `p.1` and `g` at `p.2`, the differential of `f ∘ Prod.fst + g ∘ Prod.snd`
vanishes at `p` exactly when the differentials of `f` at `p.1` and of `g` at `p.2` both vanish. -/
@[simp]
theorem mvfderiv_comp_fst_add_comp_snd_eq_zero_iff {f : M → F} {g : N → F} {p : M × N}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f p.1) (hg : MDifferentiableAt J 𝓘(𝕜, F) g p.2) :
    mvfderiv (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 ↔
      mvfderiv I f p.1 = 0 ∧ mvfderiv J g p.2 = 0 := by
  refine ⟨fun h0 ↦ ⟨ContinuousLinearMap.ext fun u ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  -- Below, the zero maps are applied to vectors read in the model spaces `E × E'`, `E` and `E'`,
  -- the tangent spaces at `p`, `p.1` and `p.2` by definition, where `zero_apply` does not match
  -- syntactically; such applications are `0` by definition.
  · calc mvfderiv I f p.1 u = mvfderiv I f p.1 u + mvfderiv J g p.2 0 := by
          rw [map_zero, add_zero]
      _ = mvfderiv (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) p (u, 0) :=
        (mvfderiv_comp_fst_add_comp_snd_apply hf hg (u, 0)).symm
      _ = 0 := by rw [h0]; rfl
  · calc mvfderiv J g p.2 w = mvfderiv I f p.1 0 + mvfderiv J g p.2 w := by
          rw [map_zero, zero_add]
      _ = mvfderiv (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) p (0, w) :=
        (mvfderiv_comp_fst_add_comp_snd_apply hf hg (0, w)).symm
      _ = 0 := by rw [h0]; rfl
  · rw [mvfderiv_comp_fst_add_comp_snd_apply hf hg, h₁, h₂]
    exact add_zero (0 : F)

/-- **The differential of a separated sum vanishes exactly where both differentials vanish**, for
`mfderiv`. When `f` is differentiable at `p.1` and `g` at `p.2`, the differential of
`f ∘ Prod.fst + g ∘ Prod.snd` vanishes at `p` exactly when the differentials of `f` at `p.1` and of
`g` at `p.2` both vanish. -/
@[simp]
theorem mfderiv_comp_fst_add_comp_snd_eq_zero_iff {f : M → F} {g : N → F} {p : M × N}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f p.1) (hg : MDifferentiableAt J 𝓘(𝕜, F) g p.2) :
    mfderiv (I.prod J) 𝓘(𝕜, F) (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 ↔
      mfderiv I 𝓘(𝕜, F) f p.1 = 0 ∧ mfderiv J 𝓘(𝕜, F) g p.2 = 0 := by
  rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff hf hg

/-- The derivative of a continuous linear map applied to a vector-valued function of the first
factor, read on a product: the derivative of `y ↦ L (g y.1)` is `L` applied to the derivative of
`g` on the first component. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_fst_apply {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] (L : F →L[𝕜] F') {g : M → F} {p : M × N}
    (hg : MDifferentiableAt I 𝓘(𝕜, F) g p.1) (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (fun y ↦ L (g y.1)) p v = L (mvfderiv I g p.1 v.1) := by
  -- The map is `(L ∘ g) ∘ Prod.fst` by definition.
  exact (TauCeti.mvfderiv_comp_fst_apply (L ∘ g) p v).trans (L.mvfderiv_comp_apply hg _)

/-- The derivative of a continuous linear map applied to a vector-valued function of the second
factor, read on a product: the derivative of `y ↦ L (g y.2)` is `L` applied to the derivative of
`g` on the second component. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_snd_apply {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] (L : F →L[𝕜] F') {g : N → F} {p : M × N}
    (hg : MDifferentiableAt J 𝓘(𝕜, F) g p.2) (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (fun y ↦ L (g y.2)) p v = L (mvfderiv J g p.2 v.2) := by
  -- The map is `(L ∘ g) ∘ Prod.snd` by definition.
  exact (TauCeti.mvfderiv_comp_snd_apply (L ∘ g) p v).trans (L.mvfderiv_comp_apply hg _)

/-- **Product rule on a product.** The derivative of `(x, y) ↦ g x * h y` sends a tangent vector
`(u, w)` at `p` to `dg(u) * h p.2 + g p.1 * dh(w)`. -/
theorem mvfderiv_comp_fst_mul_comp_snd_apply {g : M → 𝕜} {h : N → 𝕜} {p : M × N}
    (hg : MDifferentiableAt I 𝓘(𝕜) g p.1) (hh : MDifferentiableAt J 𝓘(𝕜) h p.2)
    (v : TangentSpace (I.prod J) p) :
    mvfderiv (I.prod J) (fun q : M × N ↦ g q.1 * h q.2) p v =
      mvfderiv I g p.1 v.1 * h p.2 + g p.1 * mvfderiv J h p.2 v.2 := by
  have hv := congrArg (fun φ ↦ φ v)
    (mvfderiv_mul (hg.comp p mdifferentiableAt_fst) (hh.comp p mdifferentiableAt_snd))
  simp only [add_apply, smul_apply, smul_eq_mul,
    mvfderiv_comp_fst_apply, mvfderiv_comp_snd_apply, Function.comp_apply] at hv
  -- The product `(g ∘ Prod.fst) * (h ∘ Prod.snd)` is the function `(x, y) ↦ g x * h y`.
  exact hv.trans (by ring)

/-- The derivative of a vector-valued function of a scalar first factor, read on a product: the
scalar component `v.1` of a tangent vector is sent to `v.1 • g'(p.1)`. -/
theorem mvfderiv_comp_fst_apply_eq_smul_deriv (g : 𝕜 → F) (p : 𝕜 × M)
    (v : TangentSpace (𝓘(𝕜).prod I) p) :
    mvfderiv (𝓘(𝕜).prod I) (g ∘ Prod.fst) p v = v.1 • deriv g p.1 := by
  rw [mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `𝕜`.
  exact fderiv_eq_smul_deriv (f := g) (x := p.1) (v.1 : 𝕜)

/-- The derivative of a vector-valued function of a scalar second factor, read on a product: the
scalar component `v.2` of a tangent vector is sent to `v.2 • g'(p.2)`. -/
theorem mvfderiv_comp_snd_apply_eq_smul_deriv (g : 𝕜 → F) (p : M × 𝕜)
    (v : TangentSpace (I.prod 𝓘(𝕜)) p) :
    mvfderiv (I.prod 𝓘(𝕜)) (g ∘ Prod.snd) p v = v.2 • deriv g p.2 := by
  rw [mvfderiv_comp_snd_apply, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `𝕜`.
  exact fderiv_eq_smul_deriv (f := g) (x := p.2) (v.2 : 𝕜)

/-- The derivative of `(t, x) ↦ c * t` on `𝕜 × M` sends a tangent vector `u` to `c * u.1`. -/
theorem mvfderiv_const_mul_fst_apply (c : 𝕜) (p : 𝕜 × M) (u : TangentSpace (𝓘(𝕜).prod I) p) :
    mvfderiv (𝓘(𝕜).prod I) (fun y : 𝕜 × M ↦ c * y.1) p u = c * u.1 := by
  have h := mvfderiv_comp_fst_apply_eq_smul_deriv (I := I) (fun t : 𝕜 ↦ c * t) p u
  rw [((hasDerivAt_id' p.1).const_mul c).deriv, mul_one, smul_eq_mul] at h
  -- `(fun t ↦ c * t) ∘ Prod.fst` is `fun y ↦ c * y.1` by definition.
  exact h.trans (mul_comm _ _)

/-- The derivative of a function on `𝕜 × M`, composed with `id × A` for a linear map `A` into the
tangent space of `M`, is its derivative on the pair `(v.1, A v.2)`. -/
theorem mvfderiv_comp_prodMap_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (G : 𝕜 × M → F) (p : 𝕜 × M) (A : V →L[𝕜] TangentSpace I p.2) (v : 𝕜 × V) :
    (mvfderiv (𝓘(𝕜).prod I) G p).comp ((ContinuousLinearMap.id 𝕜 𝕜).prodMap A) v =
      mvfderiv (𝓘(𝕜).prod I) G p ((v.1, (A v.2 : E)) : 𝕜 × E) :=
  -- The tangent space of `𝕜 × M` at `p` is `𝕜 × TangentSpace I p.2` by definition, and there
  -- `(id × A) v` is `(v.1, A v.2)` by definition of `comp` and `prodMap`; `comp_apply` and
  -- `prodMap_apply` do not rewrite across this identification.
  rfl

/-- The derivative of a slice with fixed second coordinate is the product derivative composed
with the inclusion of the first tangent factor. -/
theorem mvfderiv_curry_left {f : M × N → F} (p : M) (x : N)
    (hf : MDifferentiableAt (I.prod J) 𝓘(𝕜, F) f (p, x)) :
    mvfderiv I (fun y ↦ f (y, x)) p =
      (mvfderiv (I.prod J) f (p, x)).comp
        (ContinuousLinearMap.inl 𝕜 (TangentSpace I p) (TangentSpace J x)) := by
  have hd := mvfderiv_comp_of_eq hf
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (rfl : (p, x) = (p, x))
  -- Remove the identity in the fixed-parameter inclusion `y ↦ (id y, x)`.
  dsimp only [id_eq] at hd
  rw [mfderiv_prod_left] at hd
  -- The product tangent synonym and the product of tangent synonyms have the same vectors;
  -- their `inl` maps agree pointwise.
  exact hd.trans (by ext v; rfl)

/-- The derivative of a slice with fixed first coordinate is the product derivative composed
with the inclusion of the second tangent factor. -/
theorem mvfderiv_curry_right {f : M × N → F} (p : M) (x : N)
    (hf : MDifferentiableAt (I.prod J) 𝓘(𝕜, F) f (p, x)) :
    mvfderiv J (Function.curry f p) x =
      (mvfderiv (I.prod J) f (p, x)).comp
        (ContinuousLinearMap.inr 𝕜 (TangentSpace I p) (TangentSpace J x)) := by
  have hd := mvfderiv_comp_of_eq hf
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (rfl : (p, x) = (p, x))
  -- Remove the identity in the fixed-parameter inclusion `y ↦ (p, id y)`.
  dsimp only [id_eq] at hd
  rw [mfderiv_prod_right] at hd
  -- The product tangent synonym and the product of tangent synonyms have the same vectors;
  -- their `inr` maps agree pointwise. Composing with `y ↦ (p, y)` is currying at `p`.
  exact hd.trans (by ext v; rfl)

/-- A map on a product that is constant on the slice `{p} × N` through `(p, x)` has differential
at `(p, x)` vanishing on the vectors `(0, v)` tangent to that slice. No differentiability is
needed: the differential is zero where the map is not differentiable. -/
theorem mfderiv_inr_eq_zero_of_forall_apply_eq {f : M × N → M''} {p : M} {x : N}
    (hc : ∀ y, f (p, y) = f (p, x)) (v : TangentSpace J x) :
    mfderiv (I.prod J) I'' f (p, x) ((0 : TangentSpace I p), v) = 0 := by
  by_cases hf : MDifferentiableAt (I.prod J) I'' f (p, x)
  · have hd := mfderiv_comp_of_eq hf
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (rfl : (p, x) = (p, x))
    dsimp only [id_eq] at hd
    -- The composite with the slice inclusion `y ↦ (p, y)` is constant.
    rw [show (f ∘ fun y : N ↦ (p, y)) = fun _ ↦ f (p, x) from funext hc, mfderiv_const,
      mfderiv_prod_right] at hd
    exact (DFunLike.congr_fun hd v).symm
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    -- The zero map evaluates to zero; the product tangent space is the product of the factors.
    rfl

/-- **The differential on the diagonal.** If `S` is differentiable at `(q, q)`, the differential
of `ψ(x) = S(x, x)` at `q` is the sum `d₁S(q, q) + d₂S(q, q)` of the partial differentials. -/
theorem mvfderiv_diag_eq_add {S : M × M → F} {q : M}
    (hS : MDifferentiableAt (I.prod I) 𝓘(𝕜, F) S (q, q)) :
    mvfderiv I (fun x ↦ S (x, x)) q =
      mvfderiv I (fun x ↦ S (x, q)) q + mvfderiv I (fun x ↦ S (q, x)) q := by
  have hdiag : MDifferentiableAt I (I.prod I) (fun x : M ↦ (x, x)) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_id
  refine ContinuousLinearMap.ext fun v : E ↦ ?_
  -- `ψ` is `S` composed with the diagonal, whose differential is `v ↦ (v, v)`.
  refine (mvfderiv_comp_apply (g := S) (f := fun x : M ↦ (x, x)) q hS hdiag v).trans ?_
  have hd : mfderiv I (I.prod I) (fun x : M ↦ (x, x)) q =
      (mfderiv I I (@id M) q).prod (mfderiv I I (@id M) q) :=
    mfderiv_prodMk (f := id) (g := id) mdifferentiableAt_id mdifferentiableAt_id
  rw [hd, mfderiv_id]
  -- `(id.prod id) v` is `(v, v)` in the product tangent space.
  exact (hS.mvfderiv_prod_eq_add_apply (v, v)).trans (add_apply _ _ v).symm

/-- **The chain rule through a pair of maps.** If `S` is differentiable at `(f x, g x)` and `f`,
`g` are differentiable at `x`, the differential of `y ↦ S(f y, g y)` at `x` sends `v` to
`d₁S(df v) + d₂S(dg v)`, the sum of the partial differentials of `S` applied to the differentials
of `f` and `g`. -/
theorem mvfderiv_comp_prodMk_apply {f : M'' → M} {g : M'' → N} {S : M × N → F} {x : M''}
    (hS : MDifferentiableAt (I.prod J) 𝓘(𝕜, F) S (f x, g x))
    (hf : MDifferentiableAt I'' I f x) (hg : MDifferentiableAt I'' J g x)
    (v : TangentSpace I'' x) :
    mvfderiv I'' (fun y ↦ S (f y, g y)) x v =
      mvfderiv I (fun y ↦ S (y, g x)) (f x) (mfderiv I'' I f x v) +
        mvfderiv J (fun y ↦ S (f x, y)) (g x) (mfderiv I'' J g x v) := by
  refine (mvfderiv_comp_apply (g := S) (f := fun y ↦ (f y, g y)) x hS (hf.prodMk hg) v).trans ?_
  rw [mfderiv_prodMk hf hg]
  -- `((df).prod (dg)) v` is the pair `(df v, dg v)` in the product tangent space.
  exact hS.mvfderiv_prod_eq_add_apply _

/-- The derivative of a function of the scalar coordinate of `𝕜 × N`, with derivative `g'` at
`p.1`, sends a tangent vector `(s, v)` at `p` to `s • g'`. -/
theorem _root_.HasDerivAt.mvfderiv_comp_fst_apply {g : 𝕜 → F} {g' : F} {p : 𝕜 × N}
    (hg : HasDerivAt g g' p.1) (v : TangentSpace (𝓘(𝕜).prod J) p) :
    mvfderiv (𝓘(𝕜).prod J) (g ∘ Prod.fst) p v =
      NormedSpace.fromTangentSpace (𝕜 := 𝕜) p.1 v.1 • g' := by
  rw [TauCeti.mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  -- `ContinuousLinearMap.toSpanSingleton 𝕜 g'` sends `s` to `s • g'`, read through
  -- `NormedSpace.fromTangentSpace`.
  rfl

section ProdMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J'' : ModelWithCorners 𝕜 F' G'}
  {N'' : Type*} [TopologicalSpace N''] [ChartedSpace G' N'']

/-- Composing the differential of `Prod.map f g` at `(x, y)` with the differential of the
horizontal slice inclusion `x' ↦ (x', y)` equals the differential of `x' ↦ (x', g y)` composed with
`df_x`. Differentiability is needed only for `g` at `y`: when `f` is not differentiable at `x`,
neither is `Prod.map f g` at `(x, y)`, so both sides vanish. -/
theorem mfderiv_prodMap_comp_prodMkLeft {f : M → M''} {g : N → N''} {x : M} {y : N}
    (hg : MDifferentiableAt J J'' g y) :
    (mfderiv (I.prod J) (I''.prod J'') (Prod.map f g) (x, y)).comp
        (mfderiv I (I.prod J) (fun x' : M ↦ (x', y)) x) =
      (mfderiv I'' (I''.prod J'') (fun x' : M'' ↦ (x', g y)) (f x)).comp
        (mfderiv I I'' f x) := by
  have hι : MDifferentiableAt I (I.prod J) (fun x' : M ↦ (x', y)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  by_cases hf : MDifferentiableAt I I'' f x
  · have hdiff : MDifferentiableAt (I.prod J) (I''.prod J'') (Prod.map f g) (x, y) :=
      (hf.comp (x, y) mdifferentiableAt_fst).prodMk (hg.comp (x, y) mdifferentiableAt_snd)
    exact (mfderiv_comp x hdiff hι).symm.trans
      (mfderiv_comp x (mdifferentiableAt_id.prodMk mdifferentiableAt_const) hf)
  · have hdiff : ¬MDifferentiableAt (I.prod J) (I''.prod J'') (Prod.map f g) (x, y) := fun h ↦
      hf (h.comp x hι).fst
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hdiff,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- Composing the differential of `Prod.map f g` at `(x, y)` with the differential of the
vertical slice inclusion `y' ↦ (x, y')` equals the differential of `y' ↦ (f x, y')` composed with
`dg_y`. Differentiability is needed only for `f` at `x`: when `g` is not differentiable at `y`,
neither is `Prod.map f g` at `(x, y)`, so both sides vanish. -/
theorem mfderiv_prodMap_comp_prodMkRight {f : M → M''} {g : N → N''} {x : M} {y : N}
    (hf : MDifferentiableAt I I'' f x) :
    (mfderiv (I.prod J) (I''.prod J'') (Prod.map f g) (x, y)).comp
        (mfderiv J (I.prod J) (fun y' : N ↦ (x, y')) y) =
      (mfderiv J'' (I''.prod J'') (fun y' : N'' ↦ (f x, y')) (g y)).comp
        (mfderiv J J'' g y) := by
  have hι : MDifferentiableAt J (I.prod J) (fun y' : N ↦ (x, y')) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  by_cases hg : MDifferentiableAt J J'' g y
  · have hdiff : MDifferentiableAt (I.prod J) (I''.prod J'') (Prod.map f g) (x, y) :=
      (hf.comp (x, y) mdifferentiableAt_fst).prodMk (hg.comp (x, y) mdifferentiableAt_snd)
    exact (mfderiv_comp y hdiff hι).symm.trans
      (mfderiv_comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id) hg)
  · have hdiff : ¬MDifferentiableAt (I.prod J) (I''.prod J'') (Prod.map f g) (x, y) := fun h ↦
      hg (h.comp y hι).snd
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hdiff,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- The differential of `Prod.map f g` acts on the first component of a tangent vector by the
differential of `f`. Differentiability is needed only for `g`: when `f` is not differentiable at
`p.1`, neither is `Prod.map f g` at `p`, so both sides vanish. -/
theorem mfderiv_prodMap_apply_fst {f : M → M''} {g : N → N''} {p : M × N}
    (hg : MDifferentiableAt J J'' g p.2) (v : TangentSpace (I.prod J) p) :
    (mfderiv (I.prod J) (I''.prod J'') (Prod.map f g) p v).1 = mfderiv I I'' f p.1 v.1 := by
  by_cases hf : MDifferentiableAt I I'' f p.1
  · rw [mfderiv_prodMap hf hg]
    -- `ContinuousLinearMap.prodMap` acts componentwise by definition. Its domain, the product of
    -- the coordinate tangent spaces, is the tangent space of the product only by definition, so
    -- `ContinuousLinearMap.coe_prodMap'` cannot be rewritten here.
    rfl
  · have hfg : ¬MDifferentiableAt (I.prod J) (I''.prod J'') (Prod.map f g) p := fun h ↦
      hf (h.fst.comp_of_eq p.1 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        (Prod.mk.eta (p := p)))
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hfg]
    -- Both sides are zero, in tangent spaces that are products of model spaces by definition.
    rfl

end ProdMap

section ExtChartAt

open Set

/-- **The derivative of the inverse of a product chart.** On the target of the preferred chart of
`M × N` at `p`, the derivative of its inverse sends `(v, w)` to the pair of the derivatives of the
inverse charts of `M` at `p.1` and of `N` at `p.2`, applied to `v` and to `w`. -/
theorem mfderivWithin_extChartAt_symm_prod_apply [IsManifold I 1 M] [IsManifold J 1 N]
    {p : M × N} {z : E × E'} (hz : z ∈ (extChartAt (I.prod J) p).target) (v : E × E') :
    mfderivWithin 𝓘(𝕜, E × E') (I.prod J) (extChartAt (I.prod J) p).symm (range (I.prod J)) z v =
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I p.1).symm (range I) z.1 v.1,
        mfderivWithin 𝓘(𝕜, E') J (extChartAt J p.2).symm (range J) z.2 v.2) := by
  have hz' : z.1 ∈ (extChartAt I p.1).target ∧ z.2 ∈ (extChartAt J p.2).target := by
    rwa [extChartAt_prod_target, mem_prod] at hz
  have hsymm : (extChartAt (I.prod J) p).symm =
      Prod.map (extChartAt I p.1).symm (extChartAt J p.2).symm :=
    funext (extChartAt_prod_symm_apply p)
  rw [hsymm, ModelWithCorners.range_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    mfderivWithin_prodMap (mdifferentiableWithinAt_extChartAt_symm hz'.1)
      (mdifferentiableWithinAt_extChartAt_symm hz'.2)
      (I.uniqueDiffOn _ (extChartAt_target_subset_range _ hz'.1)).uniqueMDiffWithinAt
      (J.uniqueDiffOn _ (extChartAt_target_subset_range _ hz'.2)).uniqueMDiffWithinAt]
  -- `ContinuousLinearMap.prodMap` acts componentwise by definition; rewriting with
  -- `ContinuousLinearMap.coe_prodMap'` fails, because the product of the model tangent spaces is
  -- the tangent space of the product only up to definitional unfolding.
  rfl

/-- **The derivative of a product chart.** On the source of the preferred chart of `M × N` at `p`,
its derivative sends a tangent vector `v` at `q` to the pair of the derivatives of the charts of
`M` at `p.1` and of `N` at `p.2`, applied to the components of `v`. -/
theorem mfderiv_extChartAt_prod_apply [IsManifold I 1 M] [IsManifold J 1 N] {p q : M × N}
    (hq : q ∈ (extChartAt (I.prod J) p).source) (v : TangentSpace (I.prod J) q) :
    mfderiv (I.prod J) 𝓘(𝕜, E × E') (extChartAt (I.prod J) p) q v =
      (mfderiv I 𝓘(𝕜, E) (extChartAt I p.1) q.1 v.1,
        mfderiv J 𝓘(𝕜, E') (extChartAt J p.2) q.2 v.2) := by
  have hq' : q.1 ∈ (extChartAt I p.1).source ∧ q.2 ∈ (extChartAt J p.2).source := by
    rwa [extChartAt_prod, PartialEquiv.prod_source, mem_prod] at hq
  have hfun : (extChartAt (I.prod J) p : M × N → E × E') =
      Prod.map (extChartAt I p.1) (extChartAt J p.2) := by
    rw [extChartAt_prod, PartialEquiv.prod_coe, Prod.map_def]
  rw [hfun, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    mfderiv_prodMap (mdifferentiableAt_extChartAt (by simpa using hq'.1))
      (mdifferentiableAt_extChartAt (by simpa using hq'.2))]
  -- `ContinuousLinearMap.prodMap` acts componentwise by definition, as in
  -- `TauCeti.mfderivWithin_extChartAt_symm_prod_apply`.
  rfl

/-- **The derivative of the inverse of a product chart, without boundary.** On the target of the
preferred chart of `M × N` at `p`, the derivative of its inverse sends `(v, w)` to the pair of the
derivatives of the inverse charts of `M` at `p.1` and of `N` at `p.2`, applied to `v` and to `w`. -/
theorem mfderiv_extChartAt_symm_prod_apply [IsManifold I 1 M] [IsManifold J 1 N] [I.Boundaryless]
    [J.Boundaryless] {p : M × N} {z : E × E'} (hz : z ∈ (extChartAt (I.prod J) p).target)
    (v : E × E') :
    mfderiv 𝓘(𝕜, E × E') (I.prod J) (extChartAt (I.prod J) p).symm z v =
      (mfderiv 𝓘(𝕜, E) I (extChartAt I p.1).symm z.1 v.1,
        mfderiv 𝓘(𝕜, E') J (extChartAt J p.2).symm z.2 v.2) := by
  rw [← mfderivWithin_univ, ← (I.prod J).range_eq_univ,
    mfderivWithin_extChartAt_symm_prod_apply hz, I.range_eq_univ, J.range_eq_univ,
    mfderivWithin_univ, mfderivWithin_univ]

/-- **The derivative of the inverse of a product chart with a model-space factor.** On the
target of the preferred chart of `M × E'` at `(x, w)`, the derivative of its inverse is that of the
inverse chart of `M` at `x` on the first component and the identity on the second. -/
theorem mfderiv_extChartAt_symm_prod_modelSpace_apply [IsManifold I 1 M] [I.Boundaryless]
    (x : M) (w : E') {z : E × E'} (hz : z.1 ∈ (extChartAt I x).target) (v : E × E') :
    mfderiv 𝓘(𝕜, E × E') (I.prod 𝓘(𝕜, E')) (extChartAt (I.prod 𝓘(𝕜, E')) (x, w)).symm z v =
      (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm z.1 v.1, v.2) := by
  have hz' : z ∈ (extChartAt (I.prod 𝓘(𝕜, E')) (x, w)).target := by
    rw [extChartAt_prod_modelSpace_target]
    exact ⟨hz, mem_univ _⟩
  rw [mfderiv_extChartAt_symm_prod_apply hz', extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id]
  -- The second factor is the identity of `TangentSpace 𝓘(𝕜, E') z.2`, which is `E'` only up to
  -- unfolding, so `ContinuousLinearMap.id_apply` does not match syntactically; it holds by `rfl`.
  rfl

/-- **Differentiability on a product with a model-space factor, read in a chart.** A map
`f : E × N → F` from the product of a normed space `E` and a `C¹` manifold `N` into a normed space
`F` is differentiable on `u ×ˢ v`, for `v` inside the source of the preferred extended chart at
`y`, if and only if its expression `(x, w) ↦ f (x, (extChartAt J y).symm w)` is Fréchet
differentiable on `u ×ˢ (extChartAt J y '' v)`. -/
theorem mdifferentiableOn_modelSpace_prod_iff_differentiableOn [IsManifold J 1 N]
    {y : N} {u : Set E} {v : Set N} (hv : v ⊆ (extChartAt J y).source) {f : E × N → F} :
    MDifferentiableOn (𝓘(𝕜, E).prod J) 𝓘(𝕜, F) f (u ×ˢ v) ↔
      DifferentiableOn 𝕜 (fun p : E × E' ↦ f (p.1, (extChartAt J y).symm p.2))
        (u ×ˢ (extChartAt J y '' v)) := by
  have hsub : u ×ˢ v ⊆ (extChartAt (𝓘(𝕜, E).prod J) ((0 : E), y)).source := fun _ hp ↦ by
    simpa only [extChartAt_prod, PartialEquiv.prod_source, extChartAt_model_space_eq_id,
      PartialEquiv.refl_source, mem_prod, mem_univ, true_and] using hv hp.2
  have himg : extChartAt (𝓘(𝕜, E).prod J) ((0 : E), y) '' (u ×ˢ v) =
      u ×ˢ (extChartAt J y '' v) := by
    rw [extChartAt_prod_image_prod, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Set.image_id]
  rw [mdifferentiableOn_iff_of_subset_source' (y := (0 : F)) hsub
    (fun _ _ ↦ by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ]),
    himg]
  simp only [Function.comp_def, extChartAt_prod_symm_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

end ExtChartAt

end TauCeti

section ParameterPreserving

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' G : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {J : ModelWithCorners 𝕜 F G}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace G N]
  {f : M × M' → N} {p : M × M'}

/-- For a differentiable map on a product of manifolds with corners, the differential of the
parameter-preserving map is injective if and only if the differential of its slice is injective.
No finite-dimensionality assumption is needed. -/
theorem MDifferentiableAt.injective_mfderiv_fst_prod_iff
    (hf : MDifferentiableAt (I.prod I') J f p) :
    Function.Injective (mfderiv (I.prod I') (I.prod J) (fun q ↦ (q.1, f q)) p) ↔
      Function.Injective (mfderiv I' J (fun x ↦ f (p.1, x)) p.2) := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    have hfv : mfderiv (I.prod I') J f p (0, v) = 0 := by
      have hfirst : mfderiv I J (fun x ↦ f (x, p.2)) p.1 (0 : TangentSpace I p.1) = 0 :=
        map_zero _
      -- The product tangent space and its coordinate tangent spaces use the same model vectors.
      exact (mfderiv_prod_eq_add_apply hf).trans
        ((congrArg₂ (· + ·) hfirst hv).trans (zero_add _))
    have hprod : mfderiv (I.prod I') (I.prod J) (fun q ↦ (q.1, f q)) p (0, v) = 0 := by
      rw [mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst]
      -- Product tangent spaces are the products of the coordinate model spaces by definition.
      exact Prod.ext rfl hfv
    exact congrArg Prod.snd (h _ hprod)
  · intro h v hv
    rw [mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst] at hv
    have h₁ : v.1 = (0 : TangentSpace I p.1) := congrArg Prod.fst hv
    have h₂ : mfderiv (I.prod I') J f p v = 0 := congrArg Prod.snd hv
    rw [mfderiv_prod_eq_add_apply hf] at h₂
    simp only [h₁, map_zero, zero_add] at h₂
    exact Prod.ext h₁ (h _ h₂)

/-- The differential of a parameter-preserving map has a continuous linear left inverse
if and only if the differential of its slice at the fixed parameter does.
This holds for manifolds with corners and infinite-dimensional models. -/
theorem MDifferentiableAt.hasLeftInverse_mfderiv_fst_prod_iff
    (hf : MDifferentiableAt (I.prod I') J f p) :
    (mfderiv (I.prod I') (I.prod J) (fun q => (q.1, f q)) p).HasLeftInverse ↔
      (mfderiv I' J (fun x => f (p.1, x)) p.2).HasLeftInverse := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst]
  -- Product tangent spaces use the model product, but their instance definitions
  -- require reducible unfolding to apply the operator-level product criterion.
  erw [ContinuousLinearMap.hasLeftInverse_fst_prod_iff]
  have hι : MDifferentiableAt I' (I.prod I') (fun x : M' => (p.1, x)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hslice := mfderiv_comp_of_eq hf hι (Prod.mk.eta (p := p))
  rw [mfderiv_prod_right] at hslice
  -- The composite with the fixed-parameter inclusion is precisely the slice; the
  -- tangent-space indices at `p` and `(p.1, p.2)` agree by the product eta law.
  exact (congrArg ContinuousLinearMap.HasLeftInverse hslice.symm).to_iff

end ParameterPreserving

section Curry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' G : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {J : ModelWithCorners 𝕜 F G}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace G N]
  {f : M → M' → N} {x : M} {y : M'}

/-- A curried function differentiable jointly at `(x, y)` is differentiable in the first variable
at `x`. -/
theorem MDifferentiableAt.curry_left
    (hf : MDifferentiableAt (I.prod I') J (Function.uncurry f) (x, y)) :
    MDifferentiableAt I J (fun x ↦ f x y) x :=
  hf.comp (f := fun x' : M ↦ (x', y)) x (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

/-- A curried function differentiable jointly at `(x, y)` is differentiable in the second variable
at `y`. -/
theorem MDifferentiableAt.curry_right
    (hf : MDifferentiableAt (I.prod I') J (Function.uncurry f) (x, y)) :
    MDifferentiableAt I' J (fun y ↦ f x y) y :=
  hf.comp (f := fun y' : M' ↦ (x, y')) y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

open Topology in
/-- Along the slice `M × {y}`, a map `τ : M × M' → N` agreeing near `x` with `g : M → N` there has
differential `dg` on horizontal vectors: `dτ_(x,y) (u, 0) = dg_x u`. -/
theorem MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq {τ : M × M' → N} {g : M → N}
    (hτ : MDifferentiableAt (I.prod I') J τ (x, y)) (hcore : (fun x' ↦ τ (x', y)) =ᶠ[𝓝 x] g)
    (u : TangentSpace I x) :
    mfderiv (I.prod I') J τ (x, y) (u, 0) = mfderiv I J g x u := by
  -- The chain rule along the slice inclusion `x' ↦ (x', y)`, whose differential is `inl`.
  have hz : HasMFDerivAt I (I.prod I') (fun x' ↦ (x', y)) x (ContinuousLinearMap.inl 𝕜 E E') :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const y x)
  rw [((hτ.hasMFDerivAt.comp x hz).congr_of_eventuallyEq_abuse hcore.symm).mfderiv]
  -- `(dτ ∘L inl) u` is `dτ (u, 0)` by definition; `comp_apply` cannot rewrite here, as the tangent
  -- space `TangentSpace I x` is only definitionally the model space `E` that `inl` acts on.
  rfl

open Topology in
/-- Along the slice `{x} × M'`, a map `τ : M × M' → N` agreeing near `y` with `g : M' → N` there has
differential `dg` on vertical vectors: `dτ_(x,y) (0, u) = dg_y u`. -/
theorem MDifferentiableAt.mfderiv_apply_inr_eq_of_eventuallyEq {τ : M × M' → N} {g : M' → N}
    (hτ : MDifferentiableAt (I.prod I') J τ (x, y)) (hcore : (fun y' ↦ τ (x, y')) =ᶠ[𝓝 y] g)
    (u : TangentSpace I' y) :
    mfderiv (I.prod I') J τ (x, y) (0, u) = mfderiv I' J g y u := by
  -- The chain rule along the slice inclusion `y' ↦ (x, y')`, whose differential is `inr`.
  have hz : HasMFDerivAt I' (I.prod I') (fun y' ↦ (x, y')) y (ContinuousLinearMap.inr 𝕜 E E') :=
    (hasMFDerivAt_const x y).prodMk (hasMFDerivAt_id y)
  rw [((hτ.hasMFDerivAt.comp y hz).congr_of_eventuallyEq_abuse hcore.symm).mfderiv]
  -- `(dτ ∘L inr) u` is `dτ (0, u)` by definition; `comp_apply` cannot rewrite here, as the tangent
  -- space `TangentSpace I' y` is only definitionally the model space `E'` that `inr` acts on.
  rfl

/-- The differential of an uncurried family `(x, y) ↦ f x y` on a vertical tangent vector `(0, v)`
is the differential of the member `f x` on `v`. -/
theorem MDifferentiableAt.mfderiv_uncurry_apply_zero_mk
    (hf : MDifferentiableAt (I.prod I') J (Function.uncurry f) (x, y)) (v : TangentSpace I' y) :
    mfderiv (I.prod I') J (Function.uncurry f) (x, y) (0, v) = mfderiv I' J (f x) y v :=
  hf.mfderiv_apply_inr_eq_of_eventuallyEq (g := f x) .rfl v

/-- **The differential of a family starting at the identity.** If `τ : M × M' → M'` is
differentiable at `(x, y)` and `τ (x, y') = y'` for all `y'`, then its differential at `(x, y)` is
the identity on vertical vectors `(0, u)`. -/
theorem MDifferentiableAt.mfderiv_apply_zero_mk_of_forall_eq {τ : M × M' → M'}
    (hτ : MDifferentiableAt (I.prod I') I' τ (x, y)) (hτx : ∀ y', τ (x, y') = y')
    (u : TangentSpace I' y) : mfderiv (I.prod I') I' τ (x, y) (0, u) = u := by
  rw [hτ.mfderiv_apply_inr_eq_of_eventuallyEq (g := id) (.of_forall hτx), mfderiv_id]
  -- `u` lies in `TangentSpace I' y`, only definitionally the model space `E'` on which `id` acts,
  -- so `ContinuousLinearMap.id_apply` closes the goal up to that identification but cannot rewrite.
  exact ContinuousLinearMap.id_apply u

open Topology in
/-- **A map constant along the axes has vanishing differential.** If a map `τ : M × M' → N`
differentiable at `(x, y)` is constant near `(x, y)` along both slices `M × {y}` and `{x} × M'`,
then its differential at `(x, y)` is zero. -/
theorem MDifferentiableAt.mfderiv_eq_zero_of_eventuallyEq_const {τ : M × M' → N}
    (hτ : MDifferentiableAt (I.prod I') J τ (x, y)) {c c' : N}
    (hl : (fun x' ↦ τ (x', y)) =ᶠ[𝓝 x] fun _ ↦ c) (hr : (fun y' ↦ τ (x, y')) =ᶠ[𝓝 y] fun _ ↦ c') :
    mfderiv (I.prod I') J τ (x, y) = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hl' : mfderiv I J (fun x' ↦ τ (x', y)) x = 0 :=
    ((hasMFDerivAt_const c x).congr_of_eventuallyEq_abuse hl).mfderiv
  have hr' : mfderiv I' J (fun y' ↦ τ (x, y')) y = 0 :=
    ((hasMFDerivAt_const c' y).congr_of_eventuallyEq_abuse hr).mfderiv
  -- The zero maps are evaluated in the model space `F` of `TangentSpace J _`.
  exact (mfderiv_prod_eq_add_apply hτ).trans ((congrArg₂ (fun (A : E →L[𝕜] F) (B : E' →L[𝕜] F) ↦
    A v.1 + B v.2) hl' hr').trans (add_zero (0 : F)))

open Topology in
/-- **The first variation on the diagonal vanishes.** If a map `τ : M × M → N` differentiable at
`(x, x)` is constant near `(x, x)` along both slices through this point, then `z ↦ τ (z, z)` has
differential zero at `x`. -/
theorem MDifferentiableAt.mfderiv_comp_diag_eq_zero_of_eventuallyEq_const {τ : M × M → N}
    (hτ : MDifferentiableAt (I.prod I) J τ (x, x)) {c c' : N}
    (hl : (fun x' ↦ τ (x', x)) =ᶠ[𝓝 x] fun _ ↦ c) (hr : (fun y' ↦ τ (x, y')) =ᶠ[𝓝 x] fun _ ↦ c') :
    mfderiv I J (fun z ↦ τ (z, z)) x = 0 := by
  have h := (HasMFDerivAt.comp (f := fun z : M ↦ (z, z)) x hτ.hasMFDerivAt
    (TauCeti.hasMFDerivAt_diag x)).mfderiv
  rw [hτ.mfderiv_eq_zero_of_eventuallyEq_const hl hr] at h
  exact h.trans (ContinuousLinearMap.zero_comp _)

/-- The differentials of two families inverse to each other at each parameter: if
`ψ x (φ x y) = y` for all `x` and `y`, then the differential of `(x, w) ↦ ψ x w` at
`(x, φ x y)` undoes that of `(x, y) ↦ φ x y` at `(x, y)`, keeping the parameter direction `μ`. -/
theorem MDifferentiableAt.mfderiv_uncurry_apply_mfderiv_uncurry_apply {φ : M → M' → N}
    {ψ : M → N → M'} {w : N} (hψ : MDifferentiableAt (I.prod J) I' (Function.uncurry ψ) (x, w))
    (hφ : MDifferentiableAt (I.prod I') J (Function.uncurry φ) (x, y))
    (hψφ : ∀ x y, ψ x (φ x y) = y) (hw : φ x y = w) (μ : TangentSpace I x)
    (v : TangentSpace I' y) :
    mfderiv (I.prod J) I' (Function.uncurry ψ) (x, w)
      (μ, mfderiv (I.prod I') J (Function.uncurry φ) (x, y) (μ, v)) = v := by
  subst hw
  -- `uncurry ψ ∘ (x, y) ↦ (x, φ x y)` is the second projection; compare their derivatives.
  have hG : HasMFDerivAt (I.prod I') (I.prod J) (fun p : M × M' ↦ (p.1, φ p.1 p.2)) (x, y)
      ((ContinuousLinearMap.fst 𝕜 (TangentSpace I x) (TangentSpace I' y)).prod
        (mfderiv (I.prod I') J (Function.uncurry φ) (x, y))) :=
    (hasMFDerivAt_fst _).prodMk hφ.hasMFDerivAt
  have hc := hψ.hasMFDerivAt.comp (x, y) hG
  rw [show Function.uncurry ψ ∘ (fun p : M × M' ↦ (p.1, φ p.1 p.2)) = Prod.snd from
    funext fun p ↦ hψφ p.1 p.2] at hc
  exact congrArg (· (μ, v)) (hc.mfderiv.symm.trans (hasMFDerivAt_snd _).mfderiv)

/-- A curve `G x = (a_x, k_x a_x)` on the graphs of a family of maps `k_x` with `k_{x₀} = id`,
differentiable at `x₀`, has velocity at `x₀` whose two components differ by the infinitesimal
motion `dk(ξ) a_{x₀}` of the family: `w₂ - w₁ = d(x ↦ k_x a_{x₀})(ξ)` for `w = dG(ξ)`. -/
theorem MDifferentiableAt.mfderiv_snd_sub_fst_eq_mfderiv_of_mem_graph {G : M → M' × M'}
    (hG : MDifferentiableAt I (I'.prod I') G x) {a : M'} (ha : (G x).1 = a) {k : M → M' → M'}
    (hk : MDifferentiableAt (I.prod I') I' (Function.uncurry k) (x, a)) (hk₀ : ∀ y, k x y = y)
    (hGk : ∀ x', (G x').2 = k x' (G x').1) {ξ : TangentSpace I x}
    {w : TangentSpace (I'.prod I') (G x)} (hw : mfderiv I (I'.prod I') G x ξ = w) :
    w.2 - w.1 = mfderiv I I' (fun x' ↦ k x' a) x ξ := by
  subst ha hw
  set D := mfderiv I (I'.prod I') G x
  have hD : HasMFDerivAt I (I'.prod I') G x D := hG.hasMFDerivAt
  -- The second component of `G` is `uncurry k ∘ F`, for `F x = (x, a_x)`.
  have hF := (hasMFDerivAt_id x).prodMk ((hasMFDerivAt_fst (G x)).comp x hD)
  have hKF := hk.hasMFDerivAt.comp x hF
  have hsnd := (hasMFDerivAt_snd (G x)).comp x hD
  have hfun : Prod.snd ∘ G = Function.uncurry k ∘ fun x' ↦ (id x', (Prod.fst ∘ G) x') :=
    funext hGk
  rw [hfun] at hsnd
  have h := DFunLike.congr_fun (hsnd.mfderiv.symm.trans hKF.mfderiv) ξ
  -- Split the derivative of `uncurry k` at `(x₀, a_{x₀})` into its two partial derivatives; the
  -- second is the identity, since `k_{x₀} = id`.
  have hsplit : mfderiv (I.prod I') I' (Function.uncurry k) (x, (G x).1)
      ((ξ, (D ξ).1) : E × E') =
      mfderiv I I' (fun z ↦ k z (G x).1) x ξ + mfderiv I' I' (fun y ↦ k x y) (G x).1 (D ξ).1 :=
    mfderiv_prod_eq_add_apply hk
  have hpart : mfderiv I' I' (fun y ↦ k x y) (G x).1 (D ξ).1 = (D ξ).1 := by
    rw [show (fun y ↦ k x y) = id from funext hk₀, mfderiv_id]
    rfl
  exact sub_eq_of_eq_add (h.trans (hsplit.trans (congrArg (_ + ·) hpart)))

end Curry

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F F' F'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {H G G' G'' : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  [TopologicalSpace G'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'}
  {J'' : ModelWithCorners 𝕜 F'' G''}
  {M N N' N'' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [TopologicalSpace N'] [ChartedSpace G' N']
  [TopologicalSpace N''] [ChartedSpace G'' N'']
  {f : M → N × N'} {x : M}

/-- The differential of the first coordinate of a map into a product is the first coordinate of
its differential. -/
theorem MDifferentiableAt.mfderiv_fst_apply (hf : MDifferentiableAt I (J.prod J') f x)
    (v : TangentSpace I x) :
    mfderiv I J (fun y ↦ (f y).1) x v = (mfderiv I (J.prod J') f x v).1 := by
  have h := mfderiv_comp_apply x mdifferentiableAt_fst hf v
  rw [mfderiv_fst, Function.comp_def] at h
  -- `ContinuousLinearMap.fst` is the first projection by definition. Its domain, the product
  -- of the coordinate tangent spaces, is the tangent space of the product only by definition, so
  -- `ContinuousLinearMap.coe_fst'` cannot be rewritten here.
  exact h

/-- The differential of the second coordinate of a map into a product is the second coordinate of
its differential. -/
theorem MDifferentiableAt.mfderiv_snd_apply (hf : MDifferentiableAt I (J.prod J') f x)
    (v : TangentSpace I x) :
    mfderiv I J' (fun y ↦ (f y).2) x v = (mfderiv I (J.prod J') f x v).2 := by
  have h := mfderiv_comp_apply x mdifferentiableAt_snd hf v
  rw [mfderiv_snd, Function.comp_def] at h
  -- `ContinuousLinearMap.snd` is the second projection by definition. Its domain, the product
  -- of the coordinate tangent spaces, is the tangent space of the product only by definition, so
  -- `ContinuousLinearMap.coe_snd'` cannot be rewritten here.
  exact h

/-- Differentiating a fibre-product condition: if the second coordinate of `f` agrees everywhere
with the first coordinate of `g`, then so do the corresponding coordinates of their
differentials. -/
theorem MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct {g : M → N' × N''}
    (hf : MDifferentiableAt I (J.prod J') f x) (hg : MDifferentiableAt I (J'.prod J'') g x)
    (hfg : ∀ y, (f y).2 = (g y).1) (v : TangentSpace I x) :
    (mfderiv I (J.prod J') f x v).2 = (mfderiv I (J'.prod J'') g x v).1 := by
  rw [← hf.mfderiv_snd_apply, ← hg.mfderiv_fst_apply]
  -- The two coordinate maps are equal; ascribing `F'` gives both sides one type, since the tangent
  -- spaces of `N'` at `(f x).2` and `(g x).1` are both `F'`.
  exact congrArg (fun φ : M → N' ↦ (mfderiv I J' φ x v : F')) (funext hfg)

/-- The differential of a map of products preserving the second coordinate preserves the second
component of tangent vectors: if `(f q).2 = q.2` for every `q`, then `(df_p w).2 = w.2`. In
particular `df_p` sends the horizontal vectors `(v, 0)` to vectors with vanishing second
component. -/
theorem MDifferentiableAt.snd_mfderiv_apply_of_forall_snd_eq {f : M × N' → N × N'} {p : M × N'}
    (hf : MDifferentiableAt (I.prod J') (J.prod J') f p) (hsnd : ∀ q, (f q).2 = q.2)
    (w : TangentSpace (I.prod J') p) :
    (mfderiv (I.prod J') (J.prod J') f p w).2 = w.2 := by
  rw [← hf.mfderiv_snd_apply, show (fun q ↦ (f q).2) = Prod.snd from funext hsnd]
  exact TauCeti.mfderiv_snd_apply p w

section Comp

variable {EL EL' HL HL' L L' : Type*} [NormedAddCommGroup EL] [NormedSpace 𝕜 EL]
  [NormedAddCommGroup EL'] [NormedSpace 𝕜 EL'] [TopologicalSpace HL] [TopologicalSpace HL']
  {K : ModelWithCorners 𝕜 EL HL} {K' : ModelWithCorners 𝕜 EL' HL'}
  [TopologicalSpace L] [ChartedSpace HL L] [TopologicalSpace L'] [ChartedSpace HL' L']
  {φ : L → N × N'} {ψ : L' → N' × N''} {a : M → L} {b : M → L'}

/-- The differential of `y ↦ ((φ (a y)).1, (ψ (b y)).2)` reads off the first coordinate of
`dφ (da v)` and the second coordinate of `dψ (db v)`. -/
theorem MDifferentiableAt.mfderiv_prodMk_fst_snd_comp_apply
    (hφ : MDifferentiableAt K (J.prod J') φ (a x)) (hψ : MDifferentiableAt K' (J'.prod J'') ψ (b x))
    (ha : MDifferentiableAt I K a x) (hb : MDifferentiableAt I K' b x) (v : TangentSpace I x) :
    mfderiv I (J.prod J'') (fun y ↦ ((φ (a y)).1, (ψ (b y)).2)) x v =
      ((mfderiv K (J.prod J') φ (a x) (mfderiv I K a x v)).1,
        (mfderiv K' (J'.prod J'') ψ (b x) (mfderiv I K' b x v)).2) := by
  have hφa : MDifferentiableAt I (J.prod J') (φ ∘ a) x := hφ.comp x ha
  have hψb : MDifferentiableAt I (J'.prod J'') (ψ ∘ b) x := hψ.comp x hb
  have hh := hφa.fst.prodMk hψb.snd
  rw [← mfderiv_comp_apply x hφ ha, ← mfderiv_comp_apply x hψ hb, ← hφa.mfderiv_fst_apply,
    ← hψb.mfderiv_snd_apply]
  exact Prod.ext (hh.mfderiv_fst_apply v).symm (hh.mfderiv_snd_apply v).symm

/-- Differentiating a fibre-product condition `(φ (a y)).2 = (ψ (b y)).1` along maps `a` and `b`:
the matching coordinates of `dφ (da v)` and `dψ (db v)` agree. -/
theorem MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct_comp
    (hφ : MDifferentiableAt K (J.prod J') φ (a x)) (hψ : MDifferentiableAt K' (J'.prod J'') ψ (b x))
    (ha : MDifferentiableAt I K a x) (hb : MDifferentiableAt I K' b x)
    (hab : ∀ y, (φ (a y)).2 = (ψ (b y)).1) (v : TangentSpace I x) :
    (mfderiv K (J.prod J') φ (a x) (mfderiv I K a x v)).2 =
      (mfderiv K' (J'.prod J'') ψ (b x) (mfderiv I K' b x v)).1 := by
  rw [← mfderiv_comp_apply x hφ ha, ← mfderiv_comp_apply x hψ hb]
  exact (hφ.comp x ha).mfderiv_snd_eq_mfderiv_fst_of_fiberProduct (hψ.comp x hb) hab v

end Comp

end Coordinates

/-! ### Product charts with values in a product of normed spaces -/

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N] {f : M → F} {g : N → F}

attribute [local instance low] chartedSpaceProd

/-- **The differential of a separated sum vanishes exactly where both differentials vanish**, in
the product charts with values in `E × E'`. When `f` is differentiable at `p.1` and `g` at `p.2`,
the differential of `f ∘ Prod.fst + g ∘ Prod.snd` for the model `𝓘(𝕜, E × E')` vanishes at `p`
exactly when the differentials of `f` at `p.1` and of `g` at `p.2` both vanish. -/
@[simp]
theorem mvfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd {p : M × N}
    (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f p.1)
    (hg : MDifferentiableAt 𝓘(𝕜, E') 𝓘(𝕜, F) g p.2) :
    mvfderiv 𝓘(𝕜, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 ↔
      mvfderiv 𝓘(𝕜, E) f p.1 = 0 ∧ mvfderiv 𝓘(𝕜, E') g p.2 = 0 := by
  rw [modelWithCornersSelf_prod]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff hf hg

/-- **The differential of a separated sum vanishes exactly where both differentials vanish**, in
the product charts with values in `E × E'`. When `f` is differentiable at `p.1` and `g` at `p.2`,
the differential of `f ∘ Prod.fst + g ∘ Prod.snd` for the model `𝓘(𝕜, E × E')` vanishes at `p`
exactly when the differentials of `f` at `p.1` and of `g` at `p.2` both vanish. -/
@[simp]
theorem mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd {p : M × N}
    (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f p.1)
    (hg : MDifferentiableAt 𝓘(𝕜, E') 𝓘(𝕜, F) g p.2) :
    mfderiv 𝓘(𝕜, E × E') 𝓘(𝕜, F) (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 ↔
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f p.1 = 0 ∧ mfderiv 𝓘(𝕜, E') 𝓘(𝕜, F) g p.2 = 0 := by
  rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd hf hg

end TauCeti
