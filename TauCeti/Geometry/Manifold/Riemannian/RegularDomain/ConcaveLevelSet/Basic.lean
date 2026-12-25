/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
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
* `TauCeti.isStrictlyConcaveLevelSetAt_sub_const_iff`: it is unchanged under `x ↦ x - s`, with no
  differentiability assumption;
* `TauCeti.isStrictlyConcaveLevelSetAt_congr`: it depends only on the germ of `x` at `y`;
* `TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_hessian_neg_of_comp`: for a
  local Riemannian isometry `j : M → N` from a manifold with boundary and `ρ` with `ρ ∘ j` a
  boundary defining function near `q ∈ ∂M`, the boundary is strictly convex at `q` iff `Hess ρ < 0`
  on the nonzero vectors of `ker dρ_{j q}`, and strictly concave iff `Hess ρ > 0` there
  (`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_forall_hessian_pos_of_comp`);
* `TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt`: in the
  same setting, the boundary is strictly convex at `q` iff the level set of `-ρ` through `j q` is
  strictly concave from the superlevel sets; it is strictly concave at `q` iff the level set of `ρ`
  is (`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_isStrictlyConcaveLevelSetAt`);
* `TauCeti.isStrictlyConvexAt_scalarRegularSublevel_iff`: for a regular value `a` of a smooth `f`,
  the boundary of `{f ≤ a}` is strictly convex at `q` iff the level set of `f` through `q` is
  strictly concave from the superlevel sets, and strictly concave at `q` iff the level set of `-f`
  is (`TauCeti.isStrictlyConcaveAt_scalarRegularSublevel_iff`).

Check: in dimension one the condition holds wherever `dx ≠ 0`
(`TauCeti.isStrictlyConcaveLevelSetAt_of_finrank_eq_one`). If `Hess x ≤ 0` on `ker dx_y`, it
fails in dimension at least two (`TauCeti.not_isStrictlyConcaveLevelSetAt_of_hessian_nonpos`), so
it holds iff the dimension is one and `dx_y ≠ 0`
(`TauCeti.isStrictlyConcaveLevelSetAt_iff_of_hessian_nonpos`). The Checks for the distance to a
point and the squared norm on an inner product space are in
`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.DistanceLevelSet`, and those for
`-|z|²`, affine functions and dimension one in
`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ConcaveLevelSet`.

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

/-- **Constant shifts.** The level set of `x - s` through `y` is strictly concave from the
superlevel sets iff that of `x` is, without a differentiability assumption: `x - s` has the same
differential and Hessian as `x`. -/
@[simp]
theorem isStrictlyConcaveLevelSetAt_sub_const_iff (x : N → ℝ) (s : ℝ) (y : N) :
    IsStrictlyConcaveLevelSetAt J (fun z ↦ x z - s) y ↔ IsStrictlyConcaveLevelSetAt J x y := by
  simp only [isStrictlyConcaveLevelSetAt_iff, mvfderiv_sub_const, hessian_sub_const]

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
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero (ContinuousLinearMap.coe_injective.ne hx)
  have hF' : finrank ℝ (TangentSpace J y) = 1 := (finrank_tangentSpace y).trans hF
  rw [hF', add_eq_right, Submodule.finrank_eq_zero] at hk
  have hmem : v ∈ LinearMap.ker (mvfderiv J x y).toLinearMap := LinearMap.mem_ker.2 hv
  rw [hk] at hmem
  exact (Submodule.mem_bot ℝ).1 hmem

/-- **Nonpositive Hessian on the kernel.** If `N` has dimension at least two and
`Hess x(v, v) ≤ 0` for every `v ∈ ker dx_y`, the level set of `x` through `y` is not strictly
concave from the superlevel sets, since `ker dx_y` contains a nonzero vector. -/
theorem not_isStrictlyConcaveLevelSetAt_of_hessian_nonpos (hF : 2 ≤ finrank ℝ F) {x : N → ℝ}
    {y : N} (hH : ∀ v : TangentSpace J y, mvfderiv J x y v = 0 → hessian J x y v v ≤ 0) :
    ¬IsStrictlyConcaveLevelSetAt J x y := by
  have hker : LinearMap.ker (mvfderiv J x y : TangentSpace J y →ₗ[ℝ] ℝ) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self, finrank_tangentSpace]; omega)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact fun h ↦ (hH w hw).not_gt (h.hessian_pos hw0 hw)

/-- If `Hess x(v, v) ≤ 0` for every `v ∈ ker dx_y`, the level set of `x` through `y` is strictly
concave from the superlevel sets iff `N` has dimension one and `dx_y ≠ 0`. -/
theorem isStrictlyConcaveLevelSetAt_iff_of_hessian_nonpos {x : N → ℝ} {y : N}
    (hH : ∀ v : TangentSpace J y, mvfderiv J x y v = 0 → hessian J x y v v ≤ 0) :
    IsStrictlyConcaveLevelSetAt J x y ↔ finrank ℝ F = 1 ∧ mvfderiv J x y ≠ 0 := by
  refine ⟨fun h ↦ ⟨?_, h.mvfderiv_ne_zero⟩, fun h ↦
    isStrictlyConcaveLevelSetAt_of_finrank_eq_one h.1 h.2⟩
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero h.mvfderiv_ne_zero
  have hpos : 0 < finrank ℝ (TangentSpace J y) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨v, fun hv0 ↦ hv (by rw [hv0, map_zero])⟩
  have hle : ¬2 ≤ finrank ℝ F := fun hF ↦ not_isStrictlyConcaveLevelSetAt_of_hessian_nonpos hF hH h
  rw [finrank_tangentSpace] at hpos
  omega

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
  have hg := hρU.norm_mgradient_pos_of_comp hj hqU hρ1
  simp only [hρU.boundarySecondFundamentalForm_apply_of_comp hj hqU hρ, mul_div_assoc',
    div_pos_iff_of_pos_right hg]
  have hrange := hρU.range_mfderiv_comp_eq_ker_mvfderiv hqU (hj.mdifferentiableAt q)
    (hj.isInvertible_mfderiv q).surjective hρ1
  constructor
  · intro h v hv0 hv
    obtain ⟨u, rfl⟩ := hrange.ge (LinearMap.mem_ker.2 hv)
    exact h u fun hu ↦ hv0 (by simp [hu])
  · intro h u hu
    exact h _ (fun h0 ↦ hu (hj.injective_mfderiv_comp_mfderiv_subtypeVal q (by simpa using h0)))
      (LinearMap.mem_ker.1 (hrange.le ⟨u, rfl⟩))

/-- **Strict convexity of the boundary through the Hessian.** If `j : M → N` is a local Riemannian
isometry, `ρ` is `C²` at `j q` and `ρ ∘ j` is a boundary defining function of `M` near `q ∈ ∂M`,
then the boundary is strictly convex at `q` iff `Hess ρ (v, v) < 0` for every nonzero
`v ∈ ker dρ_{j q}`. -/
theorem IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_hessian_neg_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConvexAt q ↔ ∀ v : TangentSpace J (j q), v ≠ 0 → mvfderiv J ρ (j q) v = 0 →
      hessian J ρ (j q) v v < 0 := by
  simpa only [one_mul, neg_pos, isStrictlyConvexAt_iff] using forall_pos_iff hρU hj hqU hρ 1

/-- **Strict concavity of the boundary through the Hessian.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_hessian_neg_of_comp`, the
boundary is strictly concave at `q` iff `Hess ρ (v, v) > 0` for every nonzero `v ∈ ker dρ_{j q}`. -/
theorem IsBoundaryDefiningFunctionOn.isStrictlyConcaveAt_iff_forall_hessian_pos_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConcaveAt q ↔ ∀ v : TangentSpace J (j q), v ≠ 0 → mvfderiv J ρ (j q) v = 0 →
      0 < hessian J ρ (j q) v v := by
  simpa only [neg_one_mul, neg_neg, neg_pos, isStrictlyConcaveAt_iff] using
    forall_pos_iff hρU hj hqU hρ (-1)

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
  rw [hρU.isStrictlyConvexAt_iff_forall_hessian_neg_of_comp hj hqU hρ,
    isStrictlyConcaveLevelSetAt_iff]
  simp only [hD, neg_ne_zero, neg_apply, neg_eq_zero, hH, neg_pos]
  exact ⟨fun h' ↦ ⟨hρU.mvfderiv_ne_zero_of_comp hqU (hj.mdifferentiableAt q) hρ1, h'⟩,
    fun h' ↦ h'.2⟩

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
  rw [hρU.isStrictlyConcaveAt_iff_forall_hessian_pos_of_comp hj hqU hρ,
    isStrictlyConcaveLevelSetAt_iff]
  exact ⟨fun h' ↦ ⟨hρU.mvfderiv_ne_zero_of_comp hqU (hj.mdifferentiableAt q) hρ1, h'⟩,
    fun h' ↦ h'.2⟩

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

end TauCeti
