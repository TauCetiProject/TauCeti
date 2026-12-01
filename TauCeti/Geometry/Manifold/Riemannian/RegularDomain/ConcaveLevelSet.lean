/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Level sets concave from the superlevel sets

Let `N` be a Riemannian manifold, `x : N → ℝ` and `y ∈ N`. The level set of `x` through `y` is
**strictly concave from the superlevel sets** at `y` (`TauCeti.IsStrictlyConcaveLevelSetAt`) if
`dx_y ≠ 0` and `Hess x(v, v) > 0` for every nonzero `v ∈ ker dx_y`; the level sets of `x` are
strictly concave from the superlevel sets on `U ⊆ N` (`TauCeti.IsStrictlyConcaveLevelSetOn`) if
this holds at every point of `U`.

## Main results

* `TauCeti.isStrictlyConcaveLevelSetAt_comp_iff`: the condition is invariant under increasing
  `C²` reparametrisations: it is unchanged under `x ↦ h ∘ x` for `h` which is `C²` with `h' > 0`
  at `x y`, in particular under `x ↦ a x + b` with `a > 0`
  (`TauCeti.isStrictlyConcaveLevelSetAt_affine_iff`). It depends on the superlevel sets of `x`, not
  only on its level sets: replacing `x` by `-x` can change it;
* `TauCeti.isStrictlyConcaveLevelSetAt_congr`: it depends only on the germ of `x` at `y`;
* `TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt`: for
  a local Riemannian isometry `j : M → N` from a manifold with boundary and `ρ` with `ρ ∘ j` a
  boundary defining function near `q ∈ ∂M`, the boundary is strictly convex at `q` iff the level
  set of `-ρ` through `j q` is strictly concave from the superlevel sets; it is strictly concave at
  `q` iff the level set of `ρ` is
  (`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_isStrictlyConcaveLevelSetAt`);
* `TauCeti.isStrictlyConvexAt_scalarRegularSublevel_iff`: for a regular value `c` of `x`, the
  boundary of the sublevel domain `{x ≤ c}` is strictly convex at `y` iff the level set of `x`
  through `y` is strictly concave from the superlevel sets at `y`; the boundary of the superlevel
  domain `{x ≥ c} = {-x ≤ -c}` is then strictly concave at `y`
  (`TauCeti.isStrictlyConcaveAt_scalarRegularSublevel_iff`).

Checks: the level sets of `|z|²` on an inner product space are strictly concave from the
superlevel sets exactly away from `0` (`TauCeti.isStrictlyConcaveLevelSetAt_norm_sq_iff`,
`TauCeti.isStrictlyConcaveLevelSetOn_norm_sq`, `TauCeti.not_isStrictlyConcaveLevelSetOn_norm_sq`),
and in dimension one the condition holds wherever `dx ≠ 0`
(`TauCeti.isStrictlyConcaveLevelSetAt_of_finrank_eq_one`).

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), Sections 1 and 3.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The level set of `x` through `y` is **strictly concave from the superlevel sets** at `y` if
`dx_y ≠ 0` and `Hess x(v, v) > 0` for every nonzero `v ∈ ker dx_y`. -/
def IsStrictlyConcaveLevelSetAt (x : N → ℝ) (y : N) : Prop :=
  mvfderiv J x y ≠ 0 ∧
    ∀ v : TangentSpace J y, v ≠ 0 → mvfderiv J x y v = 0 → 0 < hessian J x y v v

/-- The level sets of `x` are **strictly concave from the superlevel sets on** `U` if the level
set through every point of `U` is strictly concave from the superlevel sets there; in particular
`dx ≠ 0` on `U`. -/
def IsStrictlyConcaveLevelSetOn (x : N → ℝ) (U : Set N) : Prop :=
  ∀ y ∈ U, IsStrictlyConcaveLevelSetAt J x y

variable {J}

/-- The level set of `x` through `y` is strictly concave from the superlevel sets iff `dx_y ≠ 0`
and `Hess x(v, v) > 0` for every nonzero `v ∈ ker dx_y`. -/
theorem isStrictlyConcaveLevelSetAt_iff {x : N → ℝ} {y : N} :
    IsStrictlyConcaveLevelSetAt J x y ↔ mvfderiv J x y ≠ 0 ∧
      ∀ v : TangentSpace J y, v ≠ 0 → mvfderiv J x y v = 0 → 0 < hessian J x y v v :=
  Iff.rfl

/-- If the level set of `x` through `y` is strictly concave from the superlevel sets, then
`dx_y ≠ 0`. -/
theorem IsStrictlyConcaveLevelSetAt.mvfderiv_ne_zero {x : N → ℝ} {y : N}
    (h : IsStrictlyConcaveLevelSetAt J x y) : mvfderiv J x y ≠ 0 :=
  h.1

/-- If the level set of `x` through `y` is strictly concave from the superlevel sets, then
`Hess x(v, v) > 0` for every nonzero `v ∈ ker dx_y`. -/
theorem IsStrictlyConcaveLevelSetAt.hessian_pos {x : N → ℝ} {y : N}
    (h : IsStrictlyConcaveLevelSetAt J x y) {v : TangentSpace J y} (hv0 : v ≠ 0)
    (hv : mvfderiv J x y v = 0) : 0 < hessian J x y v v :=
  h.2 v hv0 hv

/-- The level sets of `x` are strictly concave from the superlevel sets on `U` iff the level set
through every `y ∈ U` is strictly concave from the superlevel sets at `y`. -/
theorem isStrictlyConcaveLevelSetOn_iff {x : N → ℝ} {U : Set N} :
    IsStrictlyConcaveLevelSetOn J x U ↔ ∀ y ∈ U, IsStrictlyConcaveLevelSetAt J x y :=
  Iff.rfl

/-- If the level sets of `x` are strictly concave from the superlevel sets on `U`, then the level
set through each `y ∈ U` is strictly concave from the superlevel sets at `y`. -/
theorem IsStrictlyConcaveLevelSetOn.isStrictlyConcaveLevelSetAt {x : N → ℝ} {U : Set N}
    (h : IsStrictlyConcaveLevelSetOn J x U) {y : N} (hy : y ∈ U) :
    IsStrictlyConcaveLevelSetAt J x y :=
  h y hy

/-- Strict concavity of the level sets from the superlevel sets on `U` passes to subsets. -/
theorem IsStrictlyConcaveLevelSetOn.mono {x : N → ℝ} {U V : Set N}
    (h : IsStrictlyConcaveLevelSetOn J x U) (hVU : V ⊆ U) : IsStrictlyConcaveLevelSetOn J x V :=
  fun y hy ↦ h y (hVU hy)

omit [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- If `dx_y ≠ 0`, then `ker dx_y` has codimension one in `T_y N`. -/
private theorem finrank_ker_mvfderiv_add_one {x : N → ℝ} {y : N} (hx : mvfderiv J x y ≠ 0) :
    finrank ℝ (LinearMap.ker (mvfderiv J x y).toLinearMap) + 1 =
      finrank ℝ (TangentSpace J y) :=
  Module.Dual.finrank_ker_add_one_of_ne_zero (ContinuousLinearMap.coe_injective.ne hx)

/-- **Invariance under increasing reparametrisations.** If `h : ℝ → ℝ` is `C²` at `x y` with
`h'(x y) > 0` and `x` is `C²` at `y`, then the level set of `h ∘ x` through `y` is strictly concave
from the superlevel sets iff that of `x` is: on `ker dx_y`, `Hess (h ∘ x) = h'(x y) Hess x`. The
condition depends on the superlevel sets of `x`, not only on its level sets, so `h` must be
increasing. -/
theorem isStrictlyConcaveLevelSetAt_comp_iff {h : ℝ → ℝ} {x : N → ℝ} {y : N}
    (hh : ContDiffAt ℝ 2 h (x y)) (hpos : 0 < deriv h (x y)) (hx : ContMDiffAt J 𝓘(ℝ) 2 x y) :
    IsStrictlyConcaveLevelSetAt J (h ∘ x) y ↔ IsStrictlyConcaveLevelSetAt J x y := by
  have hD : mvfderiv J (h ∘ x) y = deriv h (x y) • mvfderiv J x y :=
    mvfderiv_scalar_comp (hx.mdifferentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))
  rw [isStrictlyConcaveLevelSetAt_iff, isStrictlyConcaveLevelSetAt_iff, hD,
    smul_ne_zero_iff_right hpos.ne']
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hpos.ne']
  refine imp_congr_right fun hv ↦ ?_
  rw [hessian_comp hh hx, hv]
  simp only [mul_zero, add_zero]
  exact mul_pos_iff_of_pos_left hpos

/-- **Affine invariance.** For `a > 0` and `x` which is `C²` at `y`, the level set of `a x + b`
through `y` is strictly concave from the superlevel sets iff that of `x` is. -/
theorem isStrictlyConcaveLevelSetAt_affine_iff {x : N → ℝ} {y : N} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hx : ContMDiffAt J 𝓘(ℝ) 2 x y) :
    IsStrictlyConcaveLevelSetAt J (fun z ↦ a * x z + b) y ↔ IsStrictlyConcaveLevelSetAt J x y :=
  isStrictlyConcaveLevelSetAt_comp_iff (h := fun t ↦ a * t + b)
    ((contDiffAt_id.const_smul a).add contDiffAt_const) (by simpa using ha) hx

/-- **Locality.** If `x` is `C²` at `y` and `x'` agrees with `x` near `y`, then the level set of
`x'` through `y` is strictly concave from the superlevel sets iff that of `x` is. -/
theorem isStrictlyConcaveLevelSetAt_congr {x x' : N → ℝ} {y : N} (h : x =ᶠ[𝓝 y] x')
    (hx : ContMDiffAt J 𝓘(ℝ) 2 x y) :
    IsStrictlyConcaveLevelSetAt J x y ↔ IsStrictlyConcaveLevelSetAt J x' y := by
  have hH := J.hessianForm_congr_of_eventuallyEq (mdifferentiableAt_mgradient hx) h
  simp only [isStrictlyConcaveLevelSetAt_iff, h.mvfderiv_eq, ← J.hessianForm_apply, hH]

/-- **Dimension one.** If `N` has dimension one, the level set of `x` through `y` is strictly
concave from the superlevel sets whenever `dx_y ≠ 0`, since `ker dx_y = 0`. -/
theorem isStrictlyConcaveLevelSetAt_of_finrank_eq_one (hF : finrank ℝ F = 1) {x : N → ℝ}
    {y : N} (hx : mvfderiv J x y ≠ 0) : IsStrictlyConcaveLevelSetAt J x y := by
  refine ⟨hx, fun v hv0 hv ↦ absurd ?_ hv0⟩
  have hk := finrank_ker_mvfderiv_add_one hx
  have hF' : finrank ℝ (TangentSpace J y) = 1 := hF
  rw [hF', add_eq_right, Submodule.finrank_eq_zero] at hk
  have hmem : v ∈ LinearMap.ker (mvfderiv J x y).toLinearMap := LinearMap.mem_ker.2 hv
  rw [hk] at hmem
  exact (Submodule.mem_bot ℝ).1 hmem

end Definition

section Isometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M}

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The differential of `ρ` vanishes on `dj dι (T_q∂M)`, since `ρ ∘ j ∘ ι = 0` near `q`. -/
private theorem mvfderiv_mfderiv_mfderiv_eq_zero (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    mvfderiv J ρ (j q) (mfderiv (𝓡∂ (n + 1)) J j q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) = 0 := by
  have : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hj1 : MDifferentiableAt (𝓡∂ (n + 1)) J j q := hj.mdifferentiableAt q
  have hι : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q :=
    ((isImmersion_subtypeVal_boundary (n := n) (k := 1) M).contMDiff q).mdifferentiableAt
      one_ne_zero
  have hlevel : ρ ∘ (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) =ᶠ[𝓝 q] fun _ ↦ 0 := by
    have hU : ∀ᶠ y : (𝓡∂ (n + 1)).boundary M in 𝓝 q, (y : M) ∈ U :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (hρU.isOpen.mem_nhds hqU)
    filter_upwards [hU] with y hy
    exact hρU.eq_zero _ hy y.property
  rw [← inner_mgradient, ← mfderiv_comp_apply q hj1 hι]
  exact inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const q u hlevel

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The gradient of `ρ` at `j q` is nonzero. -/
private theorem norm_mgradient_pos_of_comp (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q)) : 0 < ‖mgradient J ρ (j q)‖ := by
  have hpos := hρU.norm_mvfderiv_pos hqU q.property
  rwa [hj.norm_mvfderiv_comp_eq_norm_mgradient hρ] at hpos

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The differential of `ρ` at `j q` is nonzero. -/
private theorem mvfderiv_ne_zero_of_comp (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q)) : mvfderiv J ρ (j q) ≠ 0 :=
  fun h0 ↦ norm_pos_iff.1 (norm_mgradient_pos_of_comp hρU hj hqU hρ) (mgradient_eq_zero_iff.2 h0)

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- **`dj ∘ dι` maps `T_q∂M` onto `ker dρ_{j q}`.** Its image lies in the kernel, it is injective
and both spaces have dimension `n`. -/
private theorem exists_mfderiv_mfderiv_eq (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q)) {v : TangentSpace J (j q)}
    (hv : mvfderiv J ρ (j q) v = 0) :
    ∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) = v := by
  let L := (mfderiv (𝓡∂ (n + 1)) J j q).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q).toLinearMap
  have hL : Function.Injective L :=
    (hj.isInvertible_mfderiv q).injective.comp (injective_mfderiv_subtypeVal_boundary q)
  have hle : LinearMap.range L ≤ LinearMap.ker (mvfderiv J ρ (j q)).toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact mvfderiv_mfderiv_mfderiv_eq_zero hρU hj hqU u
  have hF : finrank ℝ (TangentSpace J (j q)) = n + 1 :=
    (hj.isInvertible_mfderiv q).choose.toLinearEquiv.finrank_eq.symm.trans
      finrank_euclideanSpace_fin
  have hk := finrank_ker_mvfderiv_add_one (mvfderiv_ne_zero_of_comp hρU hj hqU hρ)
  have hr : finrank ℝ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hL]
    exact finrank_euclideanSpace_fin
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : v ∈ LinearMap.ker (mvfderiv J ρ (j q)).toLinearMap := LinearMap.mem_ker.2 hv
  rw [← heq] at hmem
  exact hmem

omit [IsManifold (𝓡∂ (n + 1)) 2 M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The vectors `dj dι u` with `u ≠ 0` are nonzero. -/
private theorem mfderiv_mfderiv_ne_zero (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) :
    mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) ≠ 0 := by
  intro h0
  refine hu (injective_mfderiv_subtypeVal_boundary q ?_)
  rw [map_zero]
  exact (hj.isInvertible_mfderiv q).injective (by rw [map_zero]; exact h0)

/-- `II_q(u, u) > 0` for all nonzero `u` iff `Hess (-ρ)(v, v) > 0` for all nonzero
`v ∈ ker dρ_{j q}`, and likewise with both signs reversed. -/
private theorem forall_pos_iff (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) (s : ℝ) :
    (∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
        0 < s * boundarySecondFundamentalForm q u u) ↔
      ∀ v : TangentSpace J (j q), v ≠ 0 → mvfderiv J ρ (j q) v = 0 →
        0 < s * -hessian J ρ (j q) v v := by
  have hρ1 : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt (by norm_num)
  have hg := norm_mgradient_pos_of_comp hρU hj hqU hρ1
  simp only [hρU.boundarySecondFundamentalForm_apply_of_comp hj hqU hρ, mul_div_assoc',
    div_pos_iff_of_pos_right hg]
  constructor
  · intro h v hv0 hv
    obtain ⟨u, rfl⟩ := exists_mfderiv_mfderiv_eq hρU hj hqU hρ1 hv
    exact h u fun hu ↦ hv0 (by rw [hu, map_zero, map_zero])
  · intro h u hu
    exact h _ (mfderiv_mfderiv_ne_zero hj hu) (mvfderiv_mfderiv_mfderiv_eq_zero hρU hj hqU u)

/-- **Strict convexity of the boundary and concave level sets.** If `j : M → N` is a local
Riemannian isometry, `ρ` is `C²` at `j q` and `ρ ∘ j` is a boundary defining function of `M` near
`q ∈ ∂M`, then the boundary is strictly convex at `q` iff the level set of `-ρ` through `j q` is
strictly concave from the superlevel sets. -/
theorem IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConvexAt q ↔ IsStrictlyConcaveLevelSetAt J (fun y ↦ -ρ y) (j q) := by
  have hρ1 : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt (by norm_num)
  have hD : mvfderiv J (fun y ↦ -ρ y) (j q) = -mvfderiv J ρ (j q) := mvfderiv_fun_neg
  have hH (v : TangentSpace J (j q)) :
      hessian J (fun y ↦ -ρ y) (j q) v v = -hessian J ρ (j q) v v := by
    simpa using hessian_const_sub 0 hρ v v
  have h := forall_pos_iff hρU hj hqU hρ 1
  simp only [one_mul] at h
  rw [isStrictlyConvexAt_iff, h, isStrictlyConcaveLevelSetAt_iff]
  simp only [hD, neg_ne_zero, neg_apply, neg_eq_zero, hH]
  exact ⟨fun h' ↦ ⟨mvfderiv_ne_zero_of_comp hρU hj hqU hρ1, h'⟩, fun h' ↦ h'.2⟩

/-- **Strict concavity of the boundary and concave level sets.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt`, the
boundary is strictly concave at `q` iff the level set of `ρ` through `j q` is strictly concave
from the superlevel sets. -/
theorem IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_isStrictlyConcaveLevelSetAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConcaveAt q ↔ IsStrictlyConcaveLevelSetAt J ρ (j q) := by
  have hρ1 : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt (by norm_num)
  have h := forall_pos_iff hρU hj hqU hρ (-1)
  simp only [neg_one_mul, neg_neg, neg_pos] at h
  rw [isStrictlyConcaveAt_iff, h, isStrictlyConcaveLevelSetAt_iff]
  exact ⟨fun h' ↦ ⟨mvfderiv_ne_zero_of_comp hρU hj hqU hρ1, h'⟩, fun h' ↦ h'.2⟩

end Isometry

section Sublevel

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {f : N → ℝ} {a : ℝ}

variable (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1)

/-- **Sublevel domains.** For a regular value `a` of a smooth `f` on a boundaryless Riemannian
manifold, the boundary of the sublevel domain `{f ≤ a}` with the pulled-back metric is strictly
convex at `q` iff the level set of `f` through `q` is strictly concave from the superlevel
sets. -/
theorem isStrictlyConvexAt_scalarRegularSublevel_iff
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    IsStrictlyConvexAt q ↔ IsStrictlyConcaveLevelSetAt I f ((q : {x | f x ≤ a}) : N) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hfx : ContMDiffAt I 𝓘(ℝ) 2 f ((q : {x | f x ≤ a}) : N) := (hf.of_le (by simp)) _
  rw [IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
    (contMDiffAt_const.sub hfx), ← isStrictlyConcaveLevelSetAt_affine_iff one_pos (-a) hfx]
  exact Iff.of_eq (congrArg (IsStrictlyConcaveLevelSetAt I · _) (funext fun y ↦ by ring))

/-- **Superlevel domains.** In the setting of
`TauCeti.isStrictlyConvexAt_scalarRegularSublevel_iff`, the boundary of `{f ≤ a}`, the superlevel
domain `{-f ≥ -a}`, is strictly concave at `q` iff the level set of `-f` through `q` is strictly
concave from the superlevel sets. -/
theorem isStrictlyConcaveAt_scalarRegularSublevel_iff
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    IsStrictlyConcaveAt q ↔
      IsStrictlyConcaveLevelSetAt I (fun y ↦ -f y) ((q : {x | f x ≤ a}) : N) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hfx : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ -f y) ((q : {x | f x ≤ a}) : N) :=
    ((hf.of_le (by simp)) _).neg
  rw [IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_isStrictlyConcaveLevelSetAt
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
    (contMDiffAt_const.sub ((hf.of_le (by simp)) _)),
    ← isStrictlyConcaveLevelSetAt_affine_iff one_pos a hfx]
  exact Iff.of_eq (congrArg (IsStrictlyConcaveLevelSetAt I · _) (funext fun y ↦ by ring))

end Sublevel

section NormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Check: the squared norm.** On an inner product space with its flat metric, the level set of
`|z|²` through `y` is strictly concave from the superlevel sets iff `y ≠ 0`: `d|z|² = 2⟪z, ·⟫`
vanishes only at `0`, and `Hess |z|² = 2g`. -/
theorem isStrictlyConcaveLevelSetAt_norm_sq_iff {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) y ↔ y ≠ 0 := by
  have hd (v : TangentSpace 𝓘(ℝ, E) y) :
      mvfderiv 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) y v = 2 * ⟪y, v⟫_ℝ := by
    rw [← inner_mgradient, inner_tangentSpace_vectorSpace,
      fromTangentSpace_mgradient_norm_sq_model_space, real_inner_smul_left,
      NormedSpace.fromTangentSpace_apply]
  refine ⟨fun h hy ↦ h.1 ?_, fun hy ↦ ⟨fun h0 ↦ hy ?_, fun v hv0 _ ↦ ?_⟩⟩
  · ext v
    simp [hy]
  · have h : 2 * ⟪y, y⟫_ℝ = 0 := (hd y).symm.trans (by rw [h0]; rfl)
    simpa using h
  · rw [hessian_norm_sq_model_space]
    exact mul_pos two_pos (real_inner_self_pos.2 hv0)

/-- **Check: the squared norm away from `0`.** The level sets of `|z|²` are strictly concave from
the superlevel sets on the complement of `0`. -/
theorem isStrictlyConcaveLevelSetOn_norm_sq :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) {0}ᶜ :=
  fun _ hy ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.2 hy

/-- **Check: the squared norm on the whole space.** The level sets of `|z|²` are not strictly
concave from the superlevel sets on all of `E`, since `d|z|²` vanishes at `0`. -/
theorem not_isStrictlyConcaveLevelSetOn_norm_sq :
    ¬IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) univ :=
  fun h ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.1 (h 0 (mem_univ _)) rfl

end NormSq

end TauCeti
