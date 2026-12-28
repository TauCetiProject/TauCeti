/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
public import TauCeti.Geometry.Manifold.Submersion.ConvexChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Chart
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Convexity charts of moment maps at locally free points

Let a Lie group `G` act smoothly on a finite-dimensional boundaryless manifold `M` with a two-form
`σ`, with moment map `μ : M → 𝔤*`. Read in the continuous dual `𝔤*`, `μ` is a smooth map whose
differential at `x` is the moment-map differential `dμ_x`, `⟨dμ_x(v), ξ⟩ = σ(ξ_M x, v)`. Where `σ`
is nondegenerate, `dμ_x` is surjective exactly when the isotropy algebra `𝔤_x` is trivial, that
is, when the action is locally free at `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`). At such a point `μ` is a
submersion, so the submersion normal form gives arbitrarily small convexity charts of `μ` around
`x` (`ContMDiffOn.exists_isConvexChart_subset_of_surjective_mfderiv`).

At a fixed point of a compact commutative Lie group, the weight normal form gives convexity charts
too (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart_subset`). These are the two extreme
cases of the convexity charts of a moment map of a compact commutative Lie group at an arbitrary
point, built from the local normal form at points with nontrivial stabilizers
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity`), from which the convexity theorem
for such moment maps follows.

For a circle, a compact connected commutative Lie group of dimension one, there are no other
points: its isotropy algebras are `0` or all of `𝔤`, and a point whose isotropy algebra is `𝔤` is
a critical point of every component of `μ`, hence fixed
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `contMDiff_toContinuousLinearMap`, `mfderiv_toContinuousLinearMap_apply`: a moment map read
  in the continuous dual is smooth, with differential `dμ_x`.
* `exists_forall_fderiv_eq_and_val_fundamentalVectorField_eq`: for a differentiable function `ψ`
  on `𝔤*`, `σ(ξ_M, ·) = d(ψ ∘ μ)` with `ξ = dψ(μ x)`.
* `isotropy_eq_bot_of_surjective_differential`: the action is locally free at every regular point of
  a moment map, even where `σ` is degenerate.
* `surjective_mfderiv_toContinuousLinearMap_iff`: where `σ` is nondegenerate, a moment map is a
  submersion exactly at the locally free points.
* `range_mfderiv_eq_ker_mfderiv_toContinuousLinearMap`: at a locally free point, the tangent space
  of a level is the kernel of the differential of the moment map.
* `exists_isConvexChart_subset_of_isotropy_eq_bot`: a moment map has arbitrarily small convexity
  charts around every point where the action is locally free and `σ` is nondegenerate.
* `mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one`: a circle action is locally free off its
  fixed points.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (connectedness of the fibres of the moment map of a circle action).
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Sections 3–4 (local convexity data of moment maps).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 27.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Regular points of a moment map -/

section Isotropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {σ : SmoothTwoForm I M}
  {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}

/-- **An action is locally free at the regular points of a moment map.** If the differential of the
moment map at `x` is surjective onto `𝔤*`, then the isotropy algebra of `x` is trivial, whether or
not the form is nondegenerate at `x`. The converse, where the form is nondegenerate, is part of
`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`. -/
theorem isotropy_eq_bot_of_surjective_differential (h : σ.IsMomentMap a μ) {x : M}
    (hx : Surjective (h.differential x)) : a.isotropy x = ⊥ := by
  refine (LieSubalgebra.eq_bot_iff _).2 fun ξ hξ ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℝ ξ).1 fun ν ↦ ?_
  obtain ⟨v, rfl⟩ := hx ν
  rw [h.differential_apply_eq_eval₂, (a.mem_isotropy_iff x).1 hξ, SmoothBundleForm.eval₂_zero_left]

end Isotropy

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- A moment map, read in the continuous dual `𝔤*`, is smooth. -/
theorem contMDiff_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) :
    ContMDiff I' 𝓘(ℝ, StrongDual ℝ E) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
  -- The evaluations of `LinearMap.toContinuousLinearMap (μ x)` are the components `μ_ξ`.
  fun _ ↦ contMDiffAt_clm_apply.2 fun ξ ↦ (h.contMDiff ξ).contMDiffAt

/-- The differential of a moment map, read in the continuous dual `𝔤*`, is the moment-map
differential `dμ_x`. -/
theorem mfderiv_toContinuousLinearMap_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (x : M)
    (v : TangentSpace I' x) :
    mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x v =
      LinearMap.toContinuousLinearMap (h.differential x v) := by
  have hf := (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp) : MDifferentiableAt _ _
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  -- Evaluation at `ξ` is continuous linear, so it commutes with the differential.
  have hcomp : (fun y ↦ μ y ξ) =
      ContinuousLinearMap.apply ℝ ℝ ξ ∘
        fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) := by
    ext y
    -- `μ y` lives in `Module.Dual ℝ (GroupLieAlgebra I G)`, not syntactically `E →ₗ[ℝ] ℝ`, so
    -- `simp` cannot use `LinearMap.coe_toContinuousLinearMap'`; we apply it directly.
    exact (congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ).symm
  have h' := mfderiv_comp_apply x (ContinuousLinearMap.apply ℝ ℝ ξ).mdifferentiableAt hf v
  rw [← hcomp, (ContinuousLinearMap.apply ℝ ℝ ξ).mfderiv_eq] at h'
  -- Both sides are `dμ_ξ (v)`.
  exact h'.symm.trans
    (((mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply (fun y ↦ μ y ξ) x v).trans
      (NormedSpace.fromTangentSpace_symm_apply _ _)).trans
    ((h.differential_apply x v ξ).symm.trans
      (congrFun (LinearMap.coe_toContinuousLinearMap' (h.differential x v)) ξ).symm))

/-- **The components of a moment map are Hamiltonians of orbit directions.** For a differentiable
function `ψ` on `𝔤*`, the derivative of `ψ` at `μ(x)` is an element `ξ ∈ 𝔤`, and
`σ(ξ_M(x), ·) = d(ψ ∘ μ)_x`. -/
theorem exists_forall_fderiv_eq_and_val_fundamentalVectorField_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {ψ : StrongDual ℝ E → ℝ}
    (hψ : Differentiable ℝ ψ) (x : M) :
    ∃ ξ : GroupLieAlgebra I G,
      (∀ ν : StrongDual ℝ E,
        fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ν = ν ξ) ∧
      ∀ v : TangentSpace I' x, σ.val x ![fundamentalVectorField I' ξ x, v] =
        mfderiv I' 𝓘(ℝ)
          (fun y ↦ ψ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x v := by
  let T : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  obtain ⟨ξ, hξ⟩ := (Module.evalEquiv ℝ E).surjective
    ((fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).toLinearMap ∘ₗ
      T.toLinearMap)
  have hν (ν : StrongDual ℝ E) :
      fderiv ℝ ψ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ν = ν ξ := by
    have := LinearMap.congr_fun hξ (T.symm ν)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨ξ, hν, fun v ↦ ?_⟩
  have hμ := (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp) :
    MDifferentiableAt _ _ (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x)
  have hc := mfderiv_comp_apply x hψ.differentiableAt.mdifferentiableAt hμ v
  rw [mfderiv_eq_fderiv, h.mfderiv_toContinuousLinearMap_apply x v] at hc
  -- `d(ψ ∘ μ)(v) = ⟨dμ_x(v), ξ⟩ = σ(ξ_M(x), v)`.
  refine Eq.trans ?_ ((hν _).symm.trans hc.symm)
  refine Eq.trans ?_ (congrFun (LinearMap.coe_toContinuousLinearMap' (h.differential x v)) ξ).symm
  have hd := h.differential_apply_eq_eval₂ x v (show GroupLieAlgebra I G from ξ)
  rw [SmoothBundleForm.eval₂_apply, InfinitesimalAction.fundamental_apply] at hd
  exact hd.symm

end Regular

section RegularChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I'.Boundaryless] in
/-- **A moment map is a submersion exactly at the locally free points.** At a point `x` where `σ`
is nondegenerate, the differential of a moment map, read in the continuous dual `𝔤*`, is
surjective exactly when the isotropy algebra `𝔤_x` is trivial. -/
theorem surjective_mfderiv_toContinuousLinearMap_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) :
    Surjective (mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  rw [← h.differential_surjective_iff hσ]
  -- Read in `𝔤*`, the differential is `dμ_x` followed by the linear equivalence `𝔤^* ≃ 𝔤*`.
  let T : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  have hd : ⇑(mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) =
      T ∘ h.differential x :=
    funext (h.mfderiv_toContinuousLinearMap_apply x)
  rw [hd]
  exact EquivLike.comp_surjective _ T

omit [I'.Boundaryless] in
/-- **The tangent space of a level of a moment map at a locally free point.** Let `i : Z → M` map
into the level of the moment map `μ` over `c` near `z`, with injective differential at `z`, from a
manifold of dimension `dim M - dim G`. If `σ` is nondegenerate and the isotropy algebra is trivial
at `i z`, the image of the differential of `i` at `z` is the kernel of the differential of `μ`, read
in the continuous dual `𝔤*`. -/
theorem range_mfderiv_eq_ker_mfderiv_toContinuousLinearMap
    {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] {i : Z → M} {z : Z}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : (σ.bilinFormAt (i z)).Nondegenerate)
    (hz : (InfinitesimalAction.fundamental I G I' M).isotropy (i z) = ⊥)
    {c : StrongDual ℝ E}
    (hi : ∀ᶠ z' in 𝓝 z, (LinearMap.toContinuousLinearMap (μ (i z')) : StrongDual ℝ E) = c)
    (hinj : Injective (mfderiv IZ I' i z))
    (hdim : Module.finrank ℝ EZ + Module.finrank ℝ E = Module.finrank ℝ E') :
    (mfderiv IZ I' i z).range = (mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (i z)).ker :=
  IsRegularPoint.range_mfderiv_eq_ker_mfderiv hi
    (isRegularPoint_iff.2 ((h.surjective_mfderiv_toContinuousLinearMap_iff hσ).2 hz)) hinj
    (by rw [← hdim, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq])

/-- **Convexity charts at locally free points.** Let a Lie group `G` act smoothly on a
finite-dimensional boundaryless manifold `M` with a two-form `σ`, with moment map `μ`. At a point
`x` where `σ` is nondegenerate and the isotropy algebra `𝔤_x` is trivial, `μ` is a submersion, and
every neighbourhood of `x` contains a convexity chart of `μ`, read in the continuous dual `𝔤*`,
containing `x`. -/
theorem exists_isConvexChart_subset_of_isotropy_eq_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate)
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U ⊆ N, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U :=
  h.contMDiff_toContinuousLinearMap.contMDiffOn
    |>.exists_isConvexChart_subset_of_surjective_mfderiv isOpen_univ (mem_univ x) (by simp)
      ((h.surjective_mfderiv_toContinuousLinearMap_iff hσ).2 hx) hN

end RegularChart

/-! ### Circle actions are locally free off their fixed points -/

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **A circle action is locally free off its fixed points.** Let a compact connected commutative
Lie group `G` of dimension one act smoothly on a boundaryless manifold `M` with a nondegenerate
two-form `σ`, with moment map `μ`. Then every point of `M` is fixed by `G` or has trivial isotropy
algebra. -/
theorem mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hE : Module.finrank ℝ E = 1) (x : M) :
    x ∈ MulAction.fixedPoints G M ∨ (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  refine or_iff_not_imp_right.2 fun hx ↦ ?_
  -- A nonzero subspace of the line `𝔤` is all of `𝔤`.
  have htop : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊤ := by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    -- `GroupLieAlgebra I G` is the tangent space at `1`, which is the model space `E` by
    -- definition, so `hE` is its dimension.
    rw [show Module.finrank ℝ (GroupLieAlgebra I G) = 1 from hE, Nat.one_le_iff_ne_zero,
      Ne, Submodule.finrank_eq_zero, LieSubalgebra.toSubmodule_eq_bot]
    exact hx
  -- So `x` is critical for every component, in particular for a generic one, whose critical
  -- set is the fixed-point set.
  obtain ⟨ξ, hξ⟩ := (dense_setOf_criticalPoints_eq_fixedPoints G h hσ).nonempty
  rw [← mem_ofPred_eq.mp hξ, h.mem_criticalPoints_iff_mem_isotropy (hσ.nondegenerate_bilinFormAt x),
    htop]
  exact LieSubalgebra.mem_top ξ

end Circle

end TauCeti.SmoothTwoForm.IsMomentMap
