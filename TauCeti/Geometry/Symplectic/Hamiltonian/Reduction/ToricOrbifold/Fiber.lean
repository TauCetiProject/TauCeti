/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Manifold.GroupAction.Slice.Submersion
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.PresymplecticSlice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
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

Take a slice `s : ℂⁿ → P` at `x` for the locally free action of `K`, in coordinates in which the
torus of `x` rotates the coordinates of `ℂⁿ` with real weights `β`, `σ` pulls back to the standard
form at `0`, and `μ` is a quadratic model along the Lie algebra of this torus
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`).

* No component of `μ` is locally constant, since a local minimum of a component is global. So the
  weights `β` span the dual of the Lie algebra of the torus of `x`. This replaces the effectiveness
  of the action, used in the manifold case.
* `G` need not preserve the slice, so the orbit directions are read off from the moment map: the
  linear map `A : 𝔱 → ℂⁿ` dual to the derivative of `μ ∘ s` at `0` has isotropic image, which `ds`
  maps to directions of the `G`-orbit, and its kernel is the image of the isotropy algebra of `x`.
* As `n = dim T`, the linear algebra of the manifold case
  (`TauCeti.exists_submodule_eventually_eq_zero`) gives a subspace `S` of `ℂⁿ` which together with
  the image of `A` spans `ℂⁿ`, and which meets the fibre near `0` only in `0`. The points
  near `x` are in the orbits of points `s w`, `w ∈ S` (`TauCeti.eventually_exists_smul_slice_eq`),
  and those in the fibre have `w = 0`.

## Main definitions and results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `orbitRelQuotientHomeomorph`: the homeomorphism from `P / G` onto the image of `μ`, the moment
  polytope, sending the orbit of `x` to `μ x` (`coe_orbitRelQuotientHomeomorph_mk`).
* `eq_zero_of_eventually_apply_eq`: no component of `μ` is locally constant.
* `eventually_exists_smul_eq`: the points of the fibre through `x` near `x` lie in its orbit.
* `preimage_singleton_eq_orbit`: every fibre of `μ` is an orbit of `G`.
* `apply_eq_apply_iff_exists_smul_eq`: `μ x = μ y` exactly when `g • x = y` for some `g`.
* `exists_isOpen_preimage_subset_of_smul_mem`: an invariant open set contains the preimage of an
  open set of the polytope around each of its points.
* `natCard_stabilizer_ker_eq`, `map_stabilizer_eq_of_apply_eq`: the order of the orbifold isotropy
  group and the isotropy group in `T` depend only on the value of `μ`.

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

omit [FiniteDimensional ℝ ET] in
/-- If `f : ℂⁿ → 𝔱*` is invariant near `0` under the rotations with weights `β`, and `A : 𝔱 → ℂⁿ`
is dual to its derivative at `0`, then `A τ` has no coordinates of nonzero weight. -/
private theorem coord_eq_zero_of_comp_weightRotation_eventuallyEq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Fin n → StrongDual ℝ F}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → StrongDual ℝ ET}
    (hf : ∀ η, (fun z ↦ f (weightRotation (fun k ↦ β k η) z)) =ᶠ[𝓝 0] f)
    {A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ∀ τ v, stdSymplecticForm (A τ) v = fderiv ℝ f 0 v τ) (τ : ET) (k : Fin n)
    (hk : β k ≠ 0) : (A τ).1 k = 0 ∧ (A τ).2 k = 0 := by
  have hz (a b : ℝ) : stdSymplecticForm (A τ)
      (EuclideanSpace.single k a, EuclideanSpace.single k b) = 0 := by
    rw [hA, fderiv_apply_eq_zero_of_comp_weightRotation_eventuallyEq hf fun j hj ↦ ?_]
    · exact zero_apply _
    · have hjk : j ≠ k := by rintro rfl; exact hk hj
      simp [hjk]
  constructor
  · simpa [stdSymplecticForm_apply, EuclideanSpace.inner_single_right] using hz 0 1
  · simpa [stdSymplecticForm_apply, EuclideanSpace.inner_single_right] using hz 1 0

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
  have hs0 := (hs.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  have hS0 : S.subtypeL (0 : S) = 0 := map_zero _
  have hsweep := eventually_exists_smul_slice_eq (I := I) (G := G) (J := 𝓘(ℝ, S)) (n := ∞)
    (by simp) (s := s ∘ S.subtypeL) (z₀ := 0) (U := S.subtypeL ⁻¹' U)
    (hs.comp S.subtypeL.contDiff.contMDiff.contMDiffOn fun _ hw ↦ hw)
    (hU.preimage S.subtypeL.continuous) (by rwa [mem_preimage, hS0]) (fun w ↦ ?_)
    (S.subtypeL.continuous.continuousAt.preimage_mem_nhds (by rwa [hS0]))
  · exact hsweep.mono fun y ⟨g, w, hw, hy⟩ ↦ ⟨g, w, hw, w.property, hy⟩
  -- A tangent vector is a null vector plus `ds (a + w)`, with `ds a` an orbit direction, `w ∈ S`.
  obtain ⟨u, hu, v, rfl⟩ := hspan w
  obtain ⟨a, ⟨ξ, hξ⟩, w, hw, rfl⟩ := hS v
  rw [h.ker_bilinFormAt] at hu
  obtain ⟨κ, -, hκ⟩ := hu
  refine ⟨κ + ξ, (⟨w, hw⟩ : S), ?_⟩
  have hadd := ((InfinitesimalAction.fundamental I G IP P).eval (s 0)).map_add κ ξ
  simp only [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply] at hadd hκ
  have hds : mfderiv 𝓘(ℝ, S) IP (s ∘ S.subtypeL) 0 (⟨w, hw⟩ : S) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w :=
    congr($((HasMFDerivAt.comp (0 : S) (hS0.symm ▸ hs0.hasMFDerivAt)
      S.subtypeL.hasMFDerivAt).mfderiv) (⟨w, hw⟩ : S))
  exact (congrArg₂ (fun a b : TangentSpace IP (s 0) ↦ a + b)
    (hadd.trans (congrArg₂ (· + ·) hκ hξ.symm)) hds).trans
      ((add_assoc _ _ _).trans (congrArg (u + ·) (map_add _ a w).symm))

/-- **Fibres near a point lie in its orbit, from a slice in weight coordinates.** Let `s` be a slice
at `s 0`, defined on the open set `U ⊆ ℂⁿ`, `n = dim T`, transverse to the null directions of `σ`
and pulling `σ` back to the standard form at `0`. Let `i : 𝔣 → 𝔱` be injective, with image that of
the isotropy algebra of `s 0`. Suppose that along `i` the moment map is the model
`μ (s 0) + weightMomentMap β`, that `μ ∘ s` is invariant under the rotations with weights `β`, and
that the weights `β` span `𝔣*`. Then every point `y` near `s 0` with `μ y = μ (s 0)` lies in the
orbit of `s 0`. -/
private theorem eventually_exists_smul_eq_of_slice (h : σ.IsToricOrbifoldPresentation I π μ)
    (hn : finrank ℝ ET = n)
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
    ∀ᶠ y in 𝓝 (s 0), μ y = μ (s 0) → ∃ g : G, g • s 0 = y := by
  have hs0 := (hs.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  obtain ⟨A, hA, hdir, hωA⟩ := h.exists_orbitDirections hs0 hspan hform
  set f := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s
  have hfμ {z z'} : f z = f z' ↔ μ (s z) = μ (s z') :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET) (F' := ℝ)).injective.eq_iff
  have hker : LinearMap.ker A = LinearMap.range i.toLinearMap := by
    ext τ
    exact (h.orbitDirections_eq_zero_iff hs0 hA hdir τ).trans (iff_of_eq (hrange ▸ rfl))
  have hAβ := coord_eq_zero_of_comp_weightRotation_eventuallyEq (β := β)
    (fun η ↦ by filter_upwards [hU.mem_nhds h0] with z hz using hfμ.2 (hinv z hz η)) hA
  have hfd : ContDiffAt ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.1
    (h.contMDiff_toContinuousLinearMap.contMDiffAt.comp 0 (hs.contMDiffAt (hU.mem_nhds h0)))
  -- The slice `S` meets the fibre near `0` only in `0`; sweep it by the action of `G`.
  obtain ⟨S, hS, hSf⟩ := exists_submodule_eventually_eq_zero hn
    (by rw [hker, LinearMap.finrank_range_of_inj hi]) hweight hAβ hωA
    (hfd.differentiableAt (by simp))
    (fun w hw τ ↦ by rw [hA, hw]; exact zero_apply _) (by
      filter_upwards [hU.mem_nhds h0] with z hz hfz
      ext η
      exact left_eq_add.1 ((congr($(hfμ.1 hfz) (i η))).symm.trans (hmodel z hz η)))
  filter_upwards [h.eventually_exists_smul_slice_mem_eq hU h0 hs hspan
    (fun v ↦ let ⟨τ, w, hw, hv⟩ := hS v; let ⟨ξ, _, hξ⟩ := hdir τ
      ⟨A τ, ⟨ξ, hξ⟩, w, hw, hv⟩) hSf] with y ⟨g, w, hwN, hwS, hy⟩ hμy
  refine ⟨g, ?_⟩
  rw [← hy, hwN hwS (hfμ.2 (by rw [← hμy, ← hy, h.apply_smul_eq]))]

/-- **A slice for the kernel is transverse to the null directions.** If the slice map
`(k, z) ↦ k • s z` of the kernel `K` of `π` has surjective differential at `(1, 0)`, then every
tangent vector at `s 0` is the sum of a null vector of `σ` and a vector in the image of `ds`. -/
private theorem exists_mem_ker_add_mfderiv_eq (h : σ.IsToricOrbifoldPresentation I π μ)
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

/-- **The fibres of the moment map of a toric orbifold are locally orbits.** Let `σ`, `π : G → T`
and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K`
is the kernel of `π`, is compact and connected. Then every point `y` near `x` with `μ y = μ x` lies
in the orbit of `x` under `G`. -/
theorem eventually_exists_smul_eq (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∀ᶠ y in 𝓝 x, μ y = μ x → ∃ g : G, g • x = y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The kernel `K` of `π`, a Lie group acting on `P`.
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  -- The torus `A` of `x`, a compact commutative Lie group fixing `x`, and its weight slice.
  obtain ⟨A, _, hA, hAx, hAexp⟩ := h.exists_isMulCommutative_le_stabilizer x
  let dA := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hA.isClosed
  let _ := dA.chartedSpace
  have := dA.lieGroup
  have := dA.contMDiffSMul (I'' := IP) (M := P)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let FA := (Lie.lieSubalgebraOfSubgroup (I := I) A).toSubmodule
  let i : FA →L[ℝ] ET := (π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, FA) I)
  obtain ⟨hi, hrange⟩ : Injective i ∧ range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy x :=
    h.injective_and_range_groupLieAlgebraMap_comp_subtype dA hAexp
  obtain ⟨n, χ, β, r, s, hχ, hr, rfl, hloc, hs⟩ :=
    (h.isEquivariantMomentMap.toIsMomentMap.comp_monoidHom A.subtype
      (dA.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).exists_weightModelSlice
        𝓘(ℝ, _) h.isClosed (h.ker_bilinFormAt_eq_orbitTangent d) (h.isotropy_ker_eq_bot d x)
        (fun a ↦ h.mpullback_smul a) (fun a ↦ hAx a.property)
  let U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ U := by
    simpa [U] using pow_pos hr 2
  have hsU := contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn
  have hinvert := (hloc ⟨(1, 0), mem_univ _, h0⟩).isInvertible_mfderiv (by simp)
  have hs0 := (hsU.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  refine h.eventually_exists_smul_eq_of_slice
    (h.finrank_eq_of_linearEquiv d hinvert.choose.toLinearEquiv) hi hrange hU h0 hsU
    (h.exists_mem_ker_add_mfderiv_eq d hs0 hinvert.surjective)
    (hs 0 h0).2.1 (β := β) (fun z hz η ↦ ?_) (fun z hz η ↦ (hs z hz).2.2 η) fun η hη ↦ ?_
  · -- The rotation by the angles `βₖ(η)` is the action of `exp η`.
    have hrot := (hs z hz).1 (mulInvariantExp (I := 𝓘(ℝ, FA)) (G := A) η)
    have harg := (congrArg weightRotation (funext fun k ↦ congrArg (fun u : Circle ↦ Complex.arg u)
      (hχ k η))).trans (weightRotation_arg_circleExp fun k ↦ β k η)
    exact (congrArg μ (harg ▸ hrot)).trans (h.apply_smul_eq _ _)
  · -- If all weights vanish on `η`, the component of `μ` along `i η` is constant near `s 0`.
    refine hi ((h.eq_zero_of_eventually_apply_eq (τ := i η) (x := s 0) ?_).trans (map_zero i).symm)
    have hnhds := hloc.isLocalHomeomorphOn.map_nhds_eq (x := (1, 0)) ⟨mem_univ _, h0⟩
    rw [one_smul] at hnhds
    rw [← hnhds, eventually_map]
    filter_upwards [(continuous_snd.tendsto ((1 : π.ker), _)).eventually (hU.mem_nhds h0)]
      with ⟨k, z⟩ hz
    have hz0 : weightMomentMap β z η = 0 := by simp [weightMomentMap_apply, hη]
    exact congr($(h.apply_smul_eq (k : G) (s z)) (i η)).trans
      (((hs z hz).2.2 η).trans (add_eq_left.2 hz0))

/-- **The fibres of the moment map of a toric orbifold are orbits.** Let `σ`, `π : G → T` and `μ` be
a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is the
kernel of `π`, is compact and connected. Then the fibre of `μ` through `x` is the orbit of `x` under
`G`: its image in `P / K` is a single orbit of `T`. -/
theorem preimage_singleton_eq_orbit (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    μ ⁻¹' {μ x} = orbit G x := by
  have := h.properSMul
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  refine Subset.antisymm (fun z hz ↦ ?_) (by rintro _ ⟨g, rfl⟩; exact h.apply_smul_eq g x)
  let q : P → Quotient (orbitRel π.ker P) := Quotient.mk _
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  -- Being in the orbit of `x` depends only on the class in `P / K`.
  have hqO {y y' : P} (hy : q y = q y') (hy' : y' ∈ orbit G x) : y ∈ orbit G x := by
    obtain ⟨k, rfl⟩ := Quotient.exact hy
    obtain ⟨g, rfl⟩ := hy'
    exact ⟨k * g, mul_smul (k : G) g x⟩
  let V : Set P := {y | ∀ᶠ y' in 𝓝 y, μ y' = μ x → y' ∈ orbit G x}
  have hV (y) (hy : y ∈ orbit G x) : y ∈ V := by
    obtain ⟨g, rfl⟩ := hy
    filter_upwards [h.eventually_exists_smul_eq (g • x)] with y' hy' hμ
    obtain ⟨g', rfl⟩ := hy' (hμ.trans (h.apply_smul_eq g x).symm)
    exact ⟨g' * g, mul_smul g' g x⟩
  -- The images of `V` and of the complement of the orbit are open and cover the connected image of
  -- the fibre, and they do not meet there.
  have hcases := isPreconnected_iff_subset_of_disjoint.1
    (h.isPreconnected_image_preimage_singleton (μ x)) (q '' V) (q '' (orbit G x)ᶜ)
    (hq.isOpenMap _ isOpen_setOfPred_eventually_nhds)
    (hq.isOpenMap _ (ProperSMul.isClosed_orbit x).isOpen_compl)
    (by
      rintro _ ⟨y, -, rfl⟩
      exact (em (y ∈ orbit G x)).imp (fun hy ↦ ⟨y, hV y hy, rfl⟩) fun hy ↦ ⟨y, hy, rfl⟩)
    (eq_empty_iff_forall_notMem.2 ?_)
  · rcases hcases with hs | hs
    · obtain ⟨y, hy, hyz⟩ := hs ⟨z, hz, rfl⟩
      obtain ⟨k, rfl⟩ := Quotient.exact hyz
      exact hqO hyz.symm (hy.self_of_nhds ((h.apply_smul_eq (k : G) z).trans hz))
    · obtain ⟨y, hy, hyx⟩ := hs ⟨x, rfl, rfl⟩
      exact absurd (hqO hyx (mem_orbit_self x)) hy
  · rintro _ ⟨⟨y, hy, rfl⟩, ⟨y₁, hy₁, h₁⟩, y₂, hy₂, h₂⟩
    obtain ⟨k, hk⟩ := Quotient.exact h₁
    have hy₁x : y₁ ∈ orbit G x :=
      hy₁.self_of_nhds (by rw [← hk]; exact (h.apply_smul_eq (k : G) y).trans hy)
    exact hy₂ (hqO (h₂.trans h₁.symm) hy₁x)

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
  let f (q : Quotient (orbitRel π.ker P)) :
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) :=
    ⟨LinearMap.toContinuousLinearMap (μ' q), by
      induction q using Quotient.inductionOn with
      | h y => exact ⟨y, congrArg _ (hμ' y).symm⟩⟩
  have hf : Continuous f := (h.continuous_toContinuousLinearMap_quotient hμ').subtype_mk _
  have hfq : f ∘ Quotient.mk _ = rangeFactorization
      fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) :=
    funext fun y ↦ Subtype.ext (congrArg LinearMap.toContinuousLinearMap (hμ' y))
  rw [← hfq]
  exact (hf.isClosedMap.isQuotientMap hf
    (Surjective.of_comp (hfq ▸ rangeFactorization_surjective))).comp isQuotientMap_quotient_mk'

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
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET) (F' := ℝ)).injective.eq_iff.trans <|
        eq_comm.trans (h.apply_eq_apply_iff_exists_smul_eq.trans mem_orbit_iff.symm)

/-- The orbit space homeomorphism sends the orbit of `x` to `μ x`. -/
@[simp]
theorem coe_orbitRelQuotientHomeomorph_mk (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    (h.orbitRelQuotientHomeomorph (Quotient.mk _ x) : StrongDual ℝ ET) =
      LinearMap.toContinuousLinearMap (μ x) := by
  rw [orbitRelQuotientHomeomorph, IsQuotientMap.orbitRelQuotientHomeomorph_mk]
  rfl

/-- The inverse of the orbit space homeomorphism sends `μ x` to the orbit of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_apply (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    h.orbitRelQuotientHomeomorph.symm
        ⟨LinearMap.toContinuousLinearMap (μ x), mem_range_self x⟩ = Quotient.mk _ x :=
  IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply _ _ x

/-- **Invariant open sets of a toric orbifold are preimages locally on the polytope.** Let `σ`,
`π : G → T` and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold
`P / K`, where `K` is the kernel of `π`, is compact and connected. Then an open subset `S` of `P`
invariant under `G` contains, for each of its points `x`, the preimage under `μ`, read in the
continuous dual of `𝔱`, of an open neighbourhood `W` of `μ x`. -/
theorem exists_isOpen_preimage_subset_of_smul_mem (h : σ.IsToricOrbifoldPresentation I π μ)
    {S : Set P} (hS : IsOpen S) (hSg : ∀ g : G, ∀ x ∈ S, g • x ∈ S) {x : P} (hx : x ∈ S) :
    ∃ W : Set (StrongDual ℝ ET), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ⁻¹' W ⊆ S := by
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  let e := h.orbitRelQuotientHomeomorph
  -- The image of `S` in `P / G` is open, so it is the preimage of an open set `W`.
  obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.1
    (e.isOpenMap _ (isOpenQuotientMap_quotientMk.isOpenMap S hS))
  have hmem (y : P) : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET) ∈ W ↔ y ∈ S := by
    refine (iff_of_eq (congrArg (· ∈ W) (h.coe_orbitRelQuotientHomeomorph_mk y))).symm.trans ?_
    rw [← mem_preimage, hWS, e.injective.mem_set_image]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hzy.symm
    exact hSg g z hz
  exact ⟨W, hW, (hmem x).2 hx, fun y hy ↦ (hmem y).1 hy⟩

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
  refine Nat.card_congr ((MulAut.conjNormal g : MulAut π.ker).toEquiv.subtypeEquiv fun k ↦ ?_)
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  change (k : G) • x = x ↔ (g * k * g⁻¹) • g • x = g • x
  rw [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff]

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
