/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity
import Mathlib.Topology.Maps.Strict.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Manifold.GroupAction.Slice.Submersion
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.PresymplecticSlice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Topology.Algebra.GroupAction.Orbit.ConnectedFiber
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The fibres of the moment map of a toric orbifold are orbits

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π` and `T` is
compact, and suppose that `P / K` is compact and connected. This file proves that the fibres of `μ`
are the orbits of `G`. Equivalently, the fibres of the map induced by `μ` on `P / K` are the orbits
of the torus `T`, so the moment polytope is the orbit space `(P / K) / T`. This is the theorem of
Lerman and Tolman which makes it possible to attach data to the points of the polytope: the order of
the orbifold isotropy group of `P / K`, and the isotropy group in `T`, at a point of `P` depend only
on its image under `μ`.

For symplectic toric manifolds this is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`.

## The proof

The fibres of the induced map on `P / K` are preconnected
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.isPreconnected_image_preimage_singleton`) and
the orbits of `G` are closed, so it suffices that the points of the fibre through `x` which are
close to `x` lie in the orbit of `x`.

Let `A` be a compact commutative subgroup of the stabilizer of `x` with the same one-parameter
subgroups
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isMulCommutative_le_stabilizer`). Take a
slice `s : ℂⁿ → P` at `x` for the locally free action of `K`, in which `A` rotates the coordinates
of `ℂⁿ` with real weights `β`, `σ` pulls back to the standard form at `0`, and `μ` is a quadratic
model along the Lie algebra of `A`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_weightModelSlice`).

* No component of `μ` is locally constant, since a local minimum of a component is global. So the
  weights `β` span the dual of the Lie algebra of `A`. This replaces the effectiveness of the
  action, used in the manifold case.
* `G` need not preserve the slice, so the orbit directions are read off from the moment map: the
  linear map `L : 𝔱 → ℂⁿ` dual to the derivative of `μ ∘ s` at `0` has isotropic image, which `ds`
  maps to directions of the `G`-orbit, and its kernel is the image of the isotropy algebra of `x`.
* As `n = dim T`, the linear algebra of the manifold case
  (`TauCeti.exists_submodule_eventually_eq_zero`) gives a subspace `S` of `ℂⁿ` which together with
  the image of `L` spans `ℂⁿ`, and which meets the fibre near `0` only in `0`. The points near `x`
  are in the orbits of points `s w`, `w ∈ S`
  (`TauCeti.eventually_exists_smul_slice_eq_of_submodule`), and those in the fibre have `w = 0`.

The same slice describes the isotropy algebra by the values of `μ`. The linear algebra also shows
that the nonzero weights take independent values, so the `η` in the Lie algebra of `A` on which they
are all negative form a nonempty open set. For such `η`, with image `τ ∈ 𝔱`, the component `⟨μ, τ⟩`
has a local, hence global, minimum at `x`. So the image in `𝔱` of the isotropy algebra at `x` is
spanned by the directions minimized at `x`, as for manifolds
(`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`).

## Main definitions and results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `orbitRelQuotientHomeomorph`: the homeomorphism from `P / G` onto the image of `μ`, the moment
  polytope, sending the orbit of `x` to `μ x` (`coe_orbitRelQuotientHomeomorph_mk`).
* `eq_zero_of_eventually_apply_eq`: no component of `μ` is locally constant.
* `span_setOf_isMinOn_eq_map_isotropy`: the directions `τ` whose component `⟨μ, τ⟩` attains its
  minimum at `x` span the image in `𝔱` of the isotropy algebra at `x`.
* `eventually_exists_smul_eq`: the points of the fibre through `x` near `x` lie in its orbit.
* `preimage_singleton_eq_orbit`: every fibre of `μ` is an orbit of `G`.
* `apply_eq_apply_iff_exists_smul_eq`: `μ x = μ y` exactly when `g • x = y` for some `g`.
* `exists_isOpen_preimage_eq_of_smul_mem`: every invariant open set is the preimage under `μ` of an
  open set.
* `natCard_stabilizer_ker_eq`, `map_stabilizer_eq_of_apply_eq`: the order of the orbifold isotropy
  group and the isotropy group in `T` depend only on the value of `μ`.
* `exists_mem_ker_add_mfderiv_eq`: a slice for the kernel of `π` is transverse to the null
  directions of `σ`.
* `exists_weightModelSlice`: a slice for the kernel of `π` on which a compact commutative group
  fixing its centre acts by rotations, `σ` is standard at `0` and `μ` is a quadratic model.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339 (the manifold case).
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff IsMulCommutative Manifold

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

omit [I.Boundaryless] [LieGroup I ∞ G] [LieGroup IT ∞ T] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [ContMDiffSMul I IP ∞ G P] in
/-- Reading `𝔱*` as the continuous dual of the model space `ET` loses nothing. The Lie algebra
`GroupLieAlgebra IT T` is the tangent space of `T` at `1`, which is `ET` by definition, so the
elements of its dual are linear forms on `ET`. -/
private theorem toContinuousLinearMap_eq_iff {ν ν' : Dual ℝ (GroupLieAlgebra IT T)} :
    (LinearMap.toContinuousLinearMap ν : StrongDual ℝ ET) = LinearMap.toContinuousLinearMap ν' ↔
      ν = ν' :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET) (F' := ℝ)).injective.eq_iff

/-! ### The moment map on a slice for the kernel -/

section Slice

variable {n : ℕ} {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P}

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- The derivative of the components of the moment map along a slice `s`: the component along
`dπ ξ` has derivative `v ↦ σ(ξ_P, ds v)`. -/
private theorem fderiv_comp_slice_apply (h : σ.IsToricOrbifoldPresentation I π μ)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    (ξ : GroupLieAlgebra I G) (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0 v
        (π.groupLieAlgebraMap I IT ξ) =
      σ.eval₂ (s 0) (fundamentalVectorField IP ξ (s 0))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v) := by
  set f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)
  have hf : MDifferentiableAt IP 𝓘(ℝ, StrongDual ℝ ET) f (s 0) :=
    h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (f ∘ s) 0 := (hf.comp _ hs).differentiableAt
  -- `GroupLieAlgebra IT T` is the model space `ET` by definition, so `dπ ξ` is a vector of `ET`.
  let τ : ET := π.groupLieAlgebraMap I IT ξ
  have h1 : fderiv ℝ (fun z ↦ f (s z) τ) 0 v = fderiv ℝ (f ∘ s) 0 v τ :=
    congr($(((ContinuousLinearMap.apply ℝ ℝ τ).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv) v)
  refine h1.symm.trans ?_
  have hm := h.isEquivariantMomentMap.toIsMomentMap.eval₂_apply ξ (s 0)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
  rw [InfinitesimalAction.fundamental_apply] at hm
  exact (mvfderiv_eq_fderiv_apply (fun z ↦ f (s z) τ) 0 v).symm.trans
    (congr($(mvfderiv_comp (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      ((h.contMDiff_apply τ).mdifferentiableAt (by simp)) hs) v) |>.trans hm.symm)

omit [I.Boundaryless] in
/-- **The orbit directions in a symplectic slice.** Let `s` be a slice at `s 0` transverse to the
null directions of `σ`, which pulls `σ` back to the standard form at `0`. Then there is a linear map
`A : 𝔱 → ℂⁿ` with isotropic image, dual to the derivative `D` of the moment map along `s` in the
sense that `ω(A τ, v) = D v τ`, such that `ds (A τ)` is an orbit direction `ξ_P`, `dπ ξ = τ`. -/
private theorem exists_orbitDirections (h : σ.IsToricOrbifoldPresentation I π μ)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w) :
    ∃ A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ τ v, stdSymplecticForm (A τ) v = fderiv ℝ
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0 v τ) ∧
      (∀ τ, ∃ ξ : GroupLieAlgebra I G, π.groupLieAlgebraMap I IT ξ = τ ∧
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) =
          fundamentalVectorField IP ξ (s 0)) ∧
      ∀ τ τ', stdSymplecticForm (A τ) (A τ') = 0 := by
  set D := fderiv ℝ
    ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0
  let Ω : SymplecticForm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := stdSymplecticForm
  let A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (Ω.flatEquiv.symm : (_ →L[ℝ] ℝ) →L[ℝ] _).toLinearMap ∘ₗ D.flip.toLinearMap
  have hA (τ : ET) (v) : stdSymplecticForm (A τ) v = D v τ :=
    Ω.apply_flatEquiv_symm_apply (D.flip τ) v
  -- `ds (A τ)` differs from an orbit direction by a null vector, which is an orbit direction too.
  have hdir (τ : ET) : ∃ ξ : GroupLieAlgebra I G, π.groupLieAlgebraMap I IT ξ = τ ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) =
        fundamentalVectorField IP ξ (s 0) := by
    obtain ⟨ξ, rfl⟩ := h.surjective_groupLieAlgebraMap τ
    have hnull : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
        (A (π.groupLieAlgebraMap I IT ξ)) - fundamentalVectorField IP ξ (s 0) ∈
          LinearMap.ker (σ.bilinFormAt (s 0)) := by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)
      obtain ⟨u, hu, v, rfl⟩ := hspan w
      have hu' (w' : TangentSpace IP (s 0)) : σ.bilinFormAt (s 0) w' u = 0 := by
        rw [← (σ.isAlt_bilinFormAt (s 0)).neg_eq, LinearMap.mem_ker.1 hu, LinearMap.zero_apply,
          neg_zero]
      rw [map_add, hu', zero_add, map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero,
        SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
      exact (hform _ _).trans ((hA _ _).trans (h.fderiv_comp_slice_apply hs ξ v))
    rw [h.ker_bilinFormAt] at hnull
    obtain ⟨κ, hκ, hκs⟩ := hnull
    refine ⟨ξ + κ, (map_add _ ξ κ).trans (add_eq_left.2 (LinearMap.mem_ker.1 hκ)), ?_⟩
    have hadd := ((InfinitesimalAction.fundamental I G IP P).eval (s 0)).map_add ξ κ
    simp only [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply] at hadd hκs
    rw [hadd, hκs, add_sub_cancel]
  refine ⟨A, hA, hdir, fun τ τ' ↦ ?_⟩
  -- The moment map is constant on orbits, so its derivative vanishes on orbit directions.
  obtain ⟨ξ, hξ, -⟩ := hdir τ
  obtain ⟨ξ', -, hξ'⟩ := hdir τ'
  have hm := h.isEquivariantMomentMap.toIsMomentMap.eval₂_apply ξ (s 0)
    (fundamentalVectorField IP ξ' (s 0))
  rw [InfinitesimalAction.fundamental_apply,
    mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
      (h.isEquivariantMomentMap.toIsMomentMap.mdifferentiableAt ξ (s 0))
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IP) (n := ∞) (s 0)).mdifferentiableAt
        (by simp)) (fun g ↦ by rw [h.apply_smul_eq])] at hm
  rw [hA, ← hξ, h.fderiv_comp_slice_apply hs ξ, hξ', hm]

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- The kernel of the map `A : 𝔱 → ℂⁿ` of `exists_orbitDirections` is the image under `dπ` of the
isotropy algebra. -/
private theorem orbitDirections_eq_zero_iff (h : σ.IsToricOrbifoldPresentation I π μ)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    {A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ∀ τ v, stdSymplecticForm (A τ) v = fderiv ℝ
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0 v τ)
    (hdir : ∀ τ, ∃ ξ : GroupLieAlgebra I G, π.groupLieAlgebraMap I IT ξ = τ ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) =
        fundamentalVectorField IP ξ (s 0)) (τ : ET) :
    A τ = 0 ↔ τ ∈ π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy (s 0) := by
  have hiso {ξ : GroupLieAlgebra I G} : ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy
      (s 0) ↔ fundamentalVectorField IP ξ (s 0) = 0 := by
    rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply]
  constructor
  · intro hτ
    obtain ⟨ξ, rfl, hξ⟩ := hdir τ
    exact ⟨ξ, hiso.2 (hξ.symm.trans ((congrArg _ hτ).trans (map_zero _))), rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    refine (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).nondegenerate.1 _ fun v ↦ ?_
    refine (hA _ v).trans ((h.fderiv_comp_slice_apply hs ξ v).trans ?_)
    rw [hiso.1 hξ, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply]

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **Sweeping a part of a slice.** Let `s` be a slice transverse to the null directions of `σ`, and
let `S ⊆ ℂⁿ` be a subspace which together with vectors that `ds` maps to orbit directions spans
`ℂⁿ`. Then every point near `s 0` is in the orbit of `s w` for some `w ∈ S` near `0`. -/
private theorem eventually_exists_smul_slice_mem_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP ∞ s U)
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hS : ∀ v, ∃ a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∃ ξ : GroupLieAlgebra I G,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 a =
        fundamentalVectorField IP ξ (s 0)) ∧ ∃ w ∈ S, a + w = v)
    {N : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hN : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (s 0), ∃ g : G, ∃ w ∈ N, w ∈ S ∧ g • s w = y := by
  refine eventually_exists_smul_slice_eq_of_submodule (I := I) (n := ∞) (by simp) hs hU h0
    (fun w ↦ ?_) hN
  -- A tangent vector is a null vector plus `ds (a + w)`, with `ds a` an orbit direction, `w ∈ S`.
  obtain ⟨u, hu, v, rfl⟩ := hspan w
  obtain ⟨a, ⟨ξ, hξ⟩, w, hw, rfl⟩ := hS v
  rw [h.ker_bilinFormAt] at hu
  obtain ⟨κ, -, hκ⟩ := hu
  refine ⟨κ + ξ, w, hw, ?_⟩
  have hadd := ((InfinitesimalAction.fundamental I G IP P).eval (s 0)).map_add κ ξ
  simp only [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply] at hadd hκ
  rw [hadd, hκ, ← hξ, add_assoc]
  exact congrArg (u + ·) (map_add _ a w).symm

/-- **Independent weights and fibres near a point, from a slice in weight coordinates.** Let `s` be
a slice at `s 0`, defined on the open set `U ⊆ ℂⁿ`, `n = dim T`, transverse to the null directions
of `σ` and pulling `σ` back to the standard form at `0`. Let `i : 𝔣 → 𝔱` be injective, with image
that of the isotropy algebra of `s 0`. Suppose that along `i` the moment map is the model
`μ (s 0) + weightMomentMap β`, that `μ ∘ s` is invariant under the rotations with weights `β`, and
that the weights `β` span `𝔣*`. Then the nonzero weights take independent values, and every point
`y` near `s 0` with `μ y = μ (s 0)` lies in the orbit of `s 0`. -/
private theorem surjective_pi_and_eventually_exists_smul_eq_of_slice
    (h : σ.IsToricOrbifoldPresentation I π μ) (hn : finrank ℝ ET = n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {i : F →L[ℝ] ET} (hi : Injective i)
    (hrange : range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy (s 0))
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP ∞ s U)
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w)
    {β : Fin n → StrongDual ℝ F}
    (hinv : ∀ z ∈ U, ∀ η, μ (s (weightRotation (fun k ↦ β k η) z)) = μ (s z))
    (hmodel : ∀ z ∈ U, ∀ η, μ (s z) (i η) = μ (s 0) (i η) + weightMomentMap β z η)
    (hweight : ∀ η, (∀ k, β k η = 0) → η = 0) :
    Surjective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      ∀ᶠ y in 𝓝 (s 0), μ y = μ (s 0) → ∃ g : G, g • s 0 = y := by
  have hs0 := (hs.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  obtain ⟨A, hA, hdir, hωA⟩ := h.exists_orbitDirections hs0 hspan hform
  set f := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s
  have hfμ {z z'} : f z = f z' ↔ μ (s z) = μ (s z') :=
    toContinuousLinearMap_eq_iff
  have hker : LinearMap.ker A = LinearMap.range i.toLinearMap := by
    ext τ
    have hτ : A τ = 0 ↔ τ ∈ range i := by
      rw [hrange]
      exact h.orbitDirections_eq_zero_iff hs0 hA hdir τ
    rw [LinearMap.mem_ker, hτ, mem_range, LinearMap.mem_range]
    simp only [ContinuousLinearMap.coe_coe]
  have hdim : finrank ℝ (LinearMap.ker A) = finrank ℝ F := by
    rw [hker, LinearMap.finrank_range_of_inj hi]
  have hAβ (τ : ET) (k : Fin n) (hk : β k ≠ 0) : (A τ).1 k = 0 ∧ (A τ).2 k = 0 :=
    coord_eq_zero_of_comp_weightRotation_eventuallyEq
      (fun η ↦ by filter_upwards [hU.mem_nhds h0] with z hz using hfμ.2 (hinv z hz η)) hA τ hk
  have hfd : ContDiffAt ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.1
    (h.contMDiff_toContinuousLinearMap.contMDiffAt.comp 0 (hs.contMDiffAt (hU.mem_nhds h0)))
  refine ⟨(surjective_pi_and_orthogonal_eq hn hdim hweight hAβ hωA).1, ?_⟩
  -- The slice `S` meets the fibre near `0` only in `0`; sweep it by the action of `G`.
  obtain ⟨S, hS, hSf⟩ := exists_submodule_eventually_eq_zero hn hdim hweight hAβ hωA
    (hfd.differentiableAt (by simp))
    (fun w hw τ ↦ by rw [hA, hw]; exact zero_apply _) (by
      filter_upwards [hU.mem_nhds h0] with z hz hfz
      ext η
      -- `i η` is a vector of `ET`, which is `GroupLieAlgebra IT T` by definition.
      exact left_eq_add.1 ((congr($(hfμ.1 hfz) (i η))).symm.trans (hmodel z hz η)))
  filter_upwards [h.eventually_exists_smul_slice_mem_eq hU h0 hs hspan
    (fun v ↦ let ⟨τ, w, hw, hv⟩ := hS v; let ⟨ξ, _, hξ⟩ := hdir τ
      ⟨A τ, ⟨ξ, hξ⟩, w, hw, hv⟩) hSf] with y ⟨g, w, hwN, hwS, hy⟩ hμy
  refine ⟨g, ?_⟩
  rw [← hy, hwN hwS (hfμ.2 (by rw [← hμy, ← hy, h.apply_smul_eq]))]

/-- **A slice for the kernel is transverse to the null directions.** If the slice map
`(k, z) ↦ k • s z` of the kernel `K` of `π` has surjective differential at `(1, 0)`, then every
tangent vector at `s 0` is the sum of a null vector of `σ` and a vector in the image of `ds`. -/
theorem exists_mem_ker_add_mfderiv_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I π.ker F)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    (hsurj : letI := d.chartedSpace
      Surjective (mfderiv (𝓘(ℝ, F).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) IP
          (fun p : π.ker × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.1 • s p.2)
          (1, 0))) (w : TangentSpace IP (s 0)) :
    ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  have : ContMDiffSMul 𝓘(ℝ, F) IP 1 π.ker P := ContMDiffSMul.of_le (M := P) (m := ∞) (by simp)
  obtain ⟨⟨κ, v⟩, hκ⟩ := hsurj w
  refine ⟨fundamentalVectorField (G := π.ker) (I := 𝓘(ℝ, F)) IP κ (s 0), ?_, v, ?_⟩
  · rw [h.ker_bilinFormAt_eq_orbitTangent d]
    exact (InfinitesimalAction.mem_orbitTangent_iff _ _).2
      ⟨κ, congrFun (InfinitesimalAction.fundamental_apply (G := π.ker) κ) (s 0)⟩
  · exact (mfderiv_smul_slice_apply hs κ v).symm.trans hκ

omit [FiniteDimensional ℝ ET] in
/-- A slice of real dimension `2 n` for the kernel `K` of `π` has `n = dim T`, because
`2 n = dim P - dim K = 2 dim T`. -/
private theorem finrank_eq_of_linearEquiv (h : σ.IsToricOrbifoldPresentation I π μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I π.ker F)
    (e : (F × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ≃ₗ[ℝ] EP) :
    finrank ℝ ET = n := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have he := e.finrank_eq
  have hdim := Subgroup.finrank_add_finrank_of_ker_eq ⟨π, h.contMDiff_hom⟩ rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  have := h.finrank_eq
  simp only [finrank_prod, finrank_euclideanSpace_fin] at he
  omega

end Slice

/-! ### A slice in weight coordinates -/

/-- **The weight normal form on a slice for the kernel of a toric orbifold presentation.** Let `A`
be a compact commutative subgroup of the stabilizer of `x`, with Lie algebra `F`. Then there are,
for `n = dim T`, continuous characters `χₖ : A → S¹` with weights `βₖ ∈ F*` and a slice
`s : ℂⁿ → P` at `x` for the kernel `K` of `π`, smooth on an open neighbourhood `U` of `0`, such that

* `s` is transverse to the null directions of `σ` and pulls `σ` back to the standard form at `0`;
* every point near `x` has the same value of `μ` as some point `s z`, `z ∈ U`;
* `exp η` acts on the slice as the rotation by the angles `βₖ(η)`, and along the Lie algebra of `A`
  the moment map on the slice is `μ x - ½ Σₖ |zₖ|² βₖ`.

This is `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice` for the actions of `K` and
`A`. -/
theorem exists_weightModelSlice [IP.Boundaryless] [T2Space G]
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P} {A : Subgroup G} [IsMulCommutative A]
    (hA : IsCompact (A : Set G)) (hAx : A ≤ stabilizer G x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (dA : Lie.EmbeddedLieSubgroupData I A F) :
    letI := dA.chartedSpace
    haveI := dA.lieGroup
    ∃ (n : ℕ) (χ : Fin n → A →ₜ* Circle) (β : Fin n → StrongDual ℝ F)
      (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P)
      (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      finrank ℝ ET = n ∧ IsOpen U ∧ 0 ∈ U ∧ s 0 = x ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP ∞ s U ∧
      (∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
        u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w) ∧
      (∀ v w, σ.eval₂ (s 0)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
          stdSymplecticForm v w) ∧
      (∀ᶠ y in 𝓝 x, ∃ z ∈ U, μ (s z) = μ y) ∧
      (∀ k (η : F), χ k (mulInvariantExp (I := 𝓘(ℝ, F)) η) = Circle.exp (β k η)) ∧
      ∀ z ∈ U, ∀ η : F, s (weightRotation (fun k ↦ β k η) z) =
          mulInvariantExp (I := 𝓘(ℝ, F)) (G := A) η • s z ∧
        μ (s z) (π.groupLieAlgebraMap I IT (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) =
          μ x (π.groupLieAlgebraMap I IT (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) +
            weightMomentMap β z η := by
  -- The kernel `K` of `π`, a Lie group acting on `P`.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  let _ := dA.chartedSpace
  have := dA.lieGroup
  have := dA.finiteDimensional
  have := dA.contMDiffSMul (I'' := IP) (M := P)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨n, χ, β, r, s, hχ, hr, rfl, hloc, hs⟩ :=
    (h.isEquivariantMomentMap.toIsMomentMap.comp_monoidHom A.subtype
      (dA.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).exists_weightModelSlice
        𝓘(ℝ, _) h.isClosed (h.ker_bilinFormAt_eq_orbitTangent d) (h.isotropy_ker_eq_bot d x)
        (fun a ↦ h.mpullback_smul a) (fun a ↦ hAx a.property)
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
    {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} := by simpa using pow_pos hr 2
  have hsU := contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn
  have hinvert := (hloc ⟨(1, 0), mem_univ _, h0⟩).isInvertible_mfderiv (by simp)
  refine ⟨n, χ, β, s, _, h.finrank_eq_of_linearEquiv d hinvert.choose.toLinearEquiv, hU, h0, rfl,
    hsU, h.exists_mem_ker_add_mfderiv_eq d
      ((hsU.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)) hinvert.surjective,
    (hs 0 h0).2.1, ?_, hχ, fun z hz η ↦ ⟨?_, (hs z hz).2.2 η⟩⟩
  · -- The orbits of the slice under `K` sweep out a neighbourhood of `s 0`.
    have hnhds := hloc.isLocalHomeomorphOn.map_nhds_eq (x := (1, 0)) ⟨mem_univ _, h0⟩
    rw [← one_smul π.ker (s 0), ← hnhds, eventually_map]
    filter_upwards [(continuous_snd.tendsto ((1 : π.ker), _)).eventually (hU.mem_nhds h0)]
      with ⟨k, z⟩ hz
    exact ⟨z, hz, (h.apply_smul_eq (k : G) (s z)).symm⟩
  · -- The rotation by the angles `βₖ(η)` is the action of `exp η`.
    have harg := (congrArg weightRotation (funext fun k ↦ congrArg (fun u : Circle ↦ Complex.arg u)
      (hχ k η))).trans (weightRotation_arg_circleExp fun k ↦ β k η)
    exact harg ▸ (hs z hz).1 (mulInvariantExp (I := 𝓘(ℝ, F)) η)

/-! ### The fibres are orbits -/

variable [CompactSpace T] [IP.Boundaryless] [CompactSpace (Quotient (orbitRel π.ker P))]
  [PreconnectedSpace (Quotient (orbitRel π.ker P))]

/-- **No component of the moment map of a toric orbifold is locally constant.** Let `P / K` be
compact and connected. If the component `y ↦ ⟨μ y, τ⟩` of the moment map of a toric orbifold
presentation is constant near a point, then `τ = 0`. -/
theorem eq_zero_of_eventually_apply_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {τ : GroupLieAlgebra IT T} {x : P} (hτ : ∀ᶠ y in 𝓝 x, μ y τ = μ x τ) : τ = 0 := by
  have h1 := h.isMinOn_of_isLocalMin (τ := τ) (x := x) (hτ.mono fun y hy ↦ hy.ge)
  have h2 := h.isMinOn_of_isLocalMin (τ := -τ) (x := x)
    (hτ.mono fun y hy ↦ by simp only [map_neg, hy, le_refl])
  have hx (y : P) : μ y τ = μ x τ :=
    le_antisymm (by simpa using h2 (mem_univ y)) (h1 (mem_univ y))
  exact h.eq_zero_of_forall_apply_eq fun y z ↦ (hx y).trans (hx z).symm

/-- If near `x` the components of `μ` along an injective linear map `i : 𝔣 → 𝔱` take values of the
model `μ x + weightMomentMap β`, then the weights `β` span `𝔣*`: if all weights vanish on `η`, the
component of `μ` along `i η` is constant near `x`. -/
private theorem eq_zero_of_forall_weight_apply_eq_zero (h : σ.IsToricOrbifoldPresentation I π μ)
    {x : P} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {β : Fin n → StrongDual ℝ F} {i : F →ₗ[ℝ] GroupLieAlgebra IT T} (hi : Injective i)
    (hμ : ∀ η, ∀ᶠ y in 𝓝 x, ∃ z, μ y (i η) = μ x (i η) + weightMomentMap β z η) {η : F}
    (hη : ∀ k, β k η = 0) : η = 0 := by
  refine hi ((h.eq_zero_of_eventually_apply_eq (τ := i η) (x := x) ?_).trans (map_zero i).symm)
  filter_upwards [hμ η] with y ⟨z, hz⟩
  exact hz.trans (add_eq_left.2 (by simp [weightMomentMap_apply, hη]))

/-- **Directions minimized at a point, from the weight model.** Let `i : 𝔣 → 𝔱` be a linear map such
that near `x` the components of `μ` along `i` take values of the model `μ x + weightMomentMap β`,
where the nonzero weights `β` take independent values. Then the image of `i` is spanned by
directions `τ` for which the component `y ↦ ⟨μ y, τ⟩` attains its minimum at `x`: the `η` on which
all nonzero weights are negative form a nonempty open set, and `i η` is such a direction. -/
private theorem apply_mem_span_setOf_isMinOn (h : σ.IsToricOrbifoldPresentation I π μ) {x : P}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {β : Fin n → StrongDual ℝ F} {i : F →ₗ[ℝ] GroupLieAlgebra IT T}
    (hβ : Surjective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ)))
    (hμ : ∀ η, ∀ᶠ y in 𝓝 x, ∃ z, μ y (i η) = μ x (i η) + weightMomentMap β z η) (η : F) :
    i η ∈ Submodule.span ℝ {τ | IsMinOn (fun y ↦ μ y τ) univ x} := by
  set S := (Submodule.span ℝ {τ | IsMinOn (fun y ↦ μ y τ) univ x}).comap i
  suffices hS : S = ⊤ from hS.ge (Submodule.mem_top (x := η))
  let O : Set F := {η | ∀ k, β k ≠ 0 → β k η < 0}
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (β k).continuous continuous_const
  have hOS : O ⊆ S := fun η hη ↦ Submodule.subset_span <| h.isMinOn_of_isLocalMin <| by
    filter_upwards [hμ η] with y ⟨z, hz⟩
    refine (le_add_of_nonneg_right ?_).trans_eq hz.symm
    refine (weightMomentMap_nonneg_and_eq_zero_iff (mem_coordSubmodule.2 fun k hk ↦ ?_)).1
    have hk : 0 < β k η := not_not.1 hk
    exact absurd hk (hη k fun h0 ↦ by simp [h0] at hk).not_gt
  obtain ⟨η₁, hη₁⟩ := hβ fun _ ↦ -1
  refine S.eq_top_of_nonempty_interior' ⟨η₁, interior_maximal hOS hO fun k hk ↦ ?_⟩
  exact (congrFun hη₁ ⟨k, hk⟩).trans_lt neg_one_lt_zero

/-- **The moment map near a point of a toric orbifold.** Every point `y` near `x` with `μ y = μ x`
lies in the orbit of `x`, and `dπ` maps the isotropy algebra of `x` into the span of the `τ` for
which the component `y ↦ ⟨μ y, τ⟩` attains its minimum at `x`. Both are read off from a slice at `x`
in weight coordinates. -/
private theorem eventually_exists_smul_eq_and_mem_span (h : σ.IsToricOrbifoldPresentation I π μ)
    (x : P) :
    (∀ᶠ y in 𝓝 x, μ y = μ x → ∃ g : G, g • x = y) ∧
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
        π.groupLieAlgebraMap I IT ξ ∈ Submodule.span ℝ {τ | IsMinOn (fun y ↦ μ y τ) univ x} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- A compact commutative Lie group `A` fixing `x`, with the Lie algebra of `G_x`, and its slice.
  obtain ⟨A, _, hA, hAx, hAexp⟩ := h.exists_isMulCommutative_le_stabilizer x
  let dA := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hA.isClosed
  let _ := dA.chartedSpace
  have := dA.lieGroup
  let FA := (Lie.lieSubalgebraOfSubgroup (I := I) A).toSubmodule
  let i : FA →L[ℝ] ET := (π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, FA) I)
  obtain ⟨hi, hrange⟩ : Injective i ∧ range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy x :=
    h.injective_and_range_groupLieAlgebraMap_comp_subtype dA hAexp
  obtain ⟨n, -, β, s, U, hn, hU, h0, rfl, hsU, hspan, hform, hnhds, -, hs⟩ :=
    h.exists_weightModelSlice hA hAx dA
  -- Near `s 0` the components of `μ` along `i` take values of the model.
  have hμ (η : FA) : ∀ᶠ y in 𝓝 (s 0), ∃ z, μ y (i η) = μ (s 0) (i η) + weightMomentMap β z η := by
    filter_upwards [hnhds] with y ⟨z, hz, hzy⟩
    exact ⟨z, congr($hzy.symm (i η)).trans (hs z hz η).2⟩
  obtain ⟨hsurj, hfib⟩ := h.surjective_pi_and_eventually_exists_smul_eq_of_slice hn hi hrange hU h0
    hsU hspan hform (fun z hz η ↦ (congrArg μ (hs z hz η).1).trans (h.apply_smul_eq _ _))
    (fun z hz η ↦ (hs z hz η).2)
    fun η hη ↦ h.eq_zero_of_forall_weight_apply_eq_zero (i := i.toLinearMap) hi hμ hη
  refine ⟨hfib, fun ξ hξ ↦ ?_⟩
  obtain ⟨η, hη⟩ := hrange.ge (mem_image_of_mem _ hξ)
  exact hη ▸ h.apply_mem_span_setOf_isMinOn (i := i.toLinearMap) hsurj hμ η

/-- **The fibres of the moment map of a toric orbifold are locally orbits.** Let `σ`, `π : G → T`
and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K`
is the kernel of `π`, is compact and connected. Then every point `y` near `x` with `μ y = μ x` lies
in the orbit of `x` under `G`. -/
theorem eventually_exists_smul_eq (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∀ᶠ y in 𝓝 x, μ y = μ x → ∃ g : G, g • x = y :=
  (h.eventually_exists_smul_eq_and_mem_span x).1

/-- **The components minimized at a point span its isotropy algebra.** Let `σ`, `π : G → T` and `μ`
be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. Then for every `x ∈ P` the `τ ∈ 𝔱` such that the component
`y ↦ ⟨μ y, τ⟩` attains its minimum at `x` span the image under `dπ` of the isotropy algebra `𝔤_x`,
which is the Lie algebra of the isotropy group in `T` of the class of `x`.

For symplectic manifolds this is `TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`.
-/
theorem span_setOf_isMinOn_eq_map_isotropy (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    Submodule.span ℝ {τ | IsMinOn (fun y ↦ μ y τ) univ x} =
      ((InfinitesimalAction.fundamental I G IP P).isotropy x).toSubmodule.map
        (π.groupLieAlgebraMap I IT).toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 fun τ hτ ↦ ?_)
    (Submodule.map_le_iff_le_comap.2 (h.eventually_exists_smul_eq_and_mem_span x).2)
  -- A minimum is a critical point.
  exact h.mem_criticalPoints_iff.1 (IsLocalMin.mem_criticalPoints (hτ.isLocalMin univ_mem)
    BoundarylessManifold.isInteriorPoint)

/-- **The fibres of the moment map of a toric orbifold are orbits.** Let `σ`, `π : G → T` and `μ` be
a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. Then the fibre of `μ` through `x` is the orbit of `x` under
`G`: its image in `P / K` is a single orbit of `T`. -/
theorem preimage_singleton_eq_orbit (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    μ ⁻¹' {μ x} = orbit G x := by
  have := h.properSMul
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  exact TauCeti.MulAction.preimage_singleton_eq_orbit_of_isPreconnected_image h.apply_smul_eq
    (q := Quotient.mk (orbitRel π.ker P)) isOpenQuotientMap_quotientMk.isOpenMap
    (fun _ _ hy ↦ orbit_subgroup_subset _ _ (Quotient.exact hy)) (ProperSMul.isClosed_orbit x)
    (h.isPreconnected_image_preimage_singleton (μ x)) fun y _ ↦ h.eventually_exists_smul_eq y

/-- **The moment map of a toric orbifold separates orbits.** Let `σ`, `π : G → T` and `μ` be a toric
orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the kernel of
`π`, is compact and connected. Then `μ x = μ y` exactly when `g • x = y` for some `g ∈ G`. -/
theorem apply_eq_apply_iff_exists_smul_eq (h : σ.IsToricOrbifoldPresentation I π μ) {x y : P} :
    μ x = μ y ↔ ∃ g : G, g • x = y := by
  rw [eq_comm, ← mem_singleton_iff, ← mem_preimage, h.preimage_singleton_eq_orbit x, mem_orbit_iff]

omit [I.Boundaryless] [CompactSpace T] [IP.Boundaryless]
  [PreconnectedSpace (Quotient (orbitRel π.ker P))] in
/-- The moment map, read in the continuous dual of `𝔱`, is a quotient map onto its image: it factors
through the compact space `P / K`. -/
private theorem isQuotientMap_rangeFactorization (h : σ.IsToricOrbifoldPresentation I π μ) :
    IsQuotientMap (rangeFactorization
      fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) := by
  obtain ⟨μ', hμ'⟩ := h.exists_forall_quotientMk_eq
  have hc := h.continuous_toContinuousLinearMap_quotient hμ'
  have hstrict := isQuotientMap_quotient_mk'.isStrictMap_iff.1 (hc.isClosedMap.isStrictMap hc)
  rw [← isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact (funext fun y ↦ congrArg LinearMap.toContinuousLinearMap (hμ' y) :
    (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET)) ∘ Quotient.mk _ =
      fun y ↦ LinearMap.toContinuousLinearMap (μ y)) ▸ hstrict

/-- **The orbit space of a toric orbifold is its moment polytope.** Let `σ`, `π : G → T` and `μ` be
a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. Then `[x] ↦ μ x` is a homeomorphism from the orbit space
`P / G = (P / K) / T` onto the image of `μ`, with `μ x` read in the continuous dual of `𝔱`. The
image is convex by `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.convex_range`. -/
def orbitRelQuotientHomeomorph (h : σ.IsToricOrbifoldPresentation I π μ) :
    orbitRel.Quotient G P ≃ₜ
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) :=
  h.isQuotientMap_rangeFactorization.orbitRelQuotientHomeomorph fun _ _ ↦
    (rangeFactorization_eq_rangeFactorization_iff _ _).trans <|
      toContinuousLinearMap_eq_iff.trans <|
        eq_comm.trans (h.apply_eq_apply_iff_exists_smul_eq.trans mem_orbit_iff.symm)

/-- The orbit space homeomorphism sends the orbit of `x` to `μ x`. -/
@[simp]
theorem coe_orbitRelQuotientHomeomorph_mk (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    (h.orbitRelQuotientHomeomorph (Quotient.mk _ x) : StrongDual ℝ ET) =
      LinearMap.toContinuousLinearMap (μ x) := by
  rw [orbitRelQuotientHomeomorph, IsQuotientMap.orbitRelQuotientHomeomorph_mk]
  exact subtypeVal_rangeFactorization _ _

/-- The inverse of the orbit space homeomorphism sends `μ x` to the orbit of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_apply (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    h.orbitRelQuotientHomeomorph.symm
        ⟨LinearMap.toContinuousLinearMap (μ x), mem_range_self x⟩ = Quotient.mk _ x :=
  IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply _ _ x

/-- **Invariant open sets of a toric orbifold are preimages of open sets.** Let `σ`, `π : G → T` and
`μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is
the kernel of `π`, is compact and connected. Then an open subset `S` of `P` invariant under `G` is
the preimage under `μ`, read in the continuous dual of `𝔱`, of an open set `W`. -/
theorem exists_isOpen_preimage_eq_of_smul_mem (h : σ.IsToricOrbifoldPresentation I π μ)
    {S : Set P} (hS : IsOpen S) (hSg : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    ∃ W : Set (StrongDual ℝ ET), IsOpen W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⁻¹' W = S := by
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  let e := h.orbitRelQuotientHomeomorph
  -- The image of `S` in `P / G` is open, so it is the preimage of an open set `W`.
  obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.1
    (e.isOpenMap _ (isOpenQuotientMap_quotientMk.isOpenMap S hS))
  refine ⟨W, hW, ext fun y ↦ ?_⟩
  refine (iff_of_eq (congrArg (· ∈ W) (h.coe_orbitRelQuotientHomeomorph_mk y))).symm.trans ?_
  rw [← mem_preimage, hWS, e.injective.mem_set_image]
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hzy.symm
  exact hSg g z hz

/-! ### Isotropy over a point of the polytope -/

/-- **The orders of the orbifold isotropy groups are functions on the polytope.** Let `σ`,
`π : G → T` and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold
`P / K`, where `K` is the kernel of `π`, is compact and connected. If `μ x = μ y`, then the finite
stabilizers of `x` and `y` in `K`, the isotropy groups of the orbifold at their classes, have the
same order. -/
theorem natCard_stabilizer_ker_eq (h : σ.IsToricOrbifoldPresentation I π μ) {x y : P}
    (hxy : μ x = μ y) : Nat.card (stabilizer π.ker x) = Nat.card (stabilizer π.ker y) := by
  obtain ⟨g, rfl⟩ := h.apply_eq_apply_iff_exists_smul_eq.1 hxy
  -- Conjugation by `g` maps the stabilizer of `x` in the normal subgroup `K` onto that of `g • x`.
  rw [TauCeti.MulAction.stabilizer_smul_eq_conjNormal_smul]
  exact Nat.card_congr (Subgroup.equivSMul _ _).toEquiv

/-- **The isotropy groups of the torus are functions on the polytope.** Let `σ`, `π : G → T` and `μ`
be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. If `μ x = μ y`, then the stabilizers of `x` and `y` in `G`
have the same image in `T`, the isotropy group of the action of `T` on `P / K` at their classes. -/
theorem map_stabilizer_eq_of_apply_eq (h : σ.IsToricOrbifoldPresentation I π μ) {x y : P}
    (hxy : μ x = μ y) : (stabilizer G x).map π = (stabilizer G y).map π := by
  obtain ⟨g, rfl⟩ := h.apply_eq_apply_iff_exists_smul_eq.1 hxy
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map]
  congr 1
  ext a
  simp

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
