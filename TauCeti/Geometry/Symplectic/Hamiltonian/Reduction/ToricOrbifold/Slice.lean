/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Presymplectic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.PresymplecticSlice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice

/-!
# The weight model at a point of a toric orbifold

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of a symplectic toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π`, and let
`x ∈ P`. The vectors of `T_x P` orthogonal to the orbit of `G`, modulo orbit directions, form the
symplectic slice at `x`, on which the stabilizer `G_x` acts. This file describes the symplectic
slice in weight coordinates, together with the germ at `μ x` of the images under `μ` of small
neighbourhoods of `x`. When `T` is compact and `P / K` is compact and connected, this is the germ at
`μ x` of the whole image of `μ`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.map_nhds_eq_nhdsWithin_range`).

The main theorem, `exists_weightModel`, assumes that `G` acts properly on `P`, for which compactness
of `T` is enough, and that `P / K` is connected. It provides characters `χₖ` of `G_x`, with weights
`βₖ` in the dual of its Lie algebra `𝔣`, and an equivariant symplectic linear map `j : ℂ^ι → T_x P`
which identifies `ℂ^ι`, rotated by the characters, with the symplectic slice. The characters
separate the elements of `G_x`, the weights are a basis, and `μ` maps the neighbourhoods of `x` onto
the neighbourhoods of `μ x` in the cone `μ x + {ν | ν ∘ dπ|_𝔣 ∈ cone{-βₖ}}`. By
`TauCeti.exists_equiv_apply_eq_of_range_weightMomentMap_eq`, such weights are determined up to order
by the cone and the group `G_x`.

For symplectic toric manifolds the corresponding statement is
`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_linearEquiv_symplecticSlice_weightRotation`.

## The proof

If `G` acts properly and `P / K` is connected, the stabilizer `G_x` is a torus
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.isTorus_stabilizer`), so there is a slice
`s : ℂⁿ → P` at `x` for the locally free action of `K`, `n = dim T`, in which `G_x` rotates the
coordinates of `ℂⁿ` by characters, `σ` pulls back to the standard form and `μ` is a quadratic model
along the Lie algebra of `G_x` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice`). The
map `j` is the restriction of the differential of `s` to the coordinates of nonzero weight.

The group `G` need not preserve the slice, so the directions of its orbit are read off from the
moment map: the linear map `A : 𝔱 → ℂⁿ` dual to the derivative of `μ ∘ s` at `0` has isotropic
image, which `ds` maps to orbit directions, and its kernel is the image of the isotropy algebra. The
linear algebra of the manifold case (`TauCeti.surjective_pi_and_orthogonal_eq`) then shows that the
nonzero weights are independent, and that the orthogonal of the image of `A` is the sum of this
image and the coordinate space of the nonzero weights.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `exists_weightModel`: the weight model at a point.
* `injective_characters_of_weightModelSlice`: the characters by which a subgroup rotates the
  coordinates of a slice separate its elements.
* `eq_one_of_eventually_smul_slice_eq`: an element of `G` which fixes a slice is `1`.
* `exists_mem_ker_add_mfderiv_eq`: a slice for `K` is transverse to the null directions of `σ`.
* `exists_weightModelSlice`: a slice for `K` in weight coordinates of a compact commutative
  subgroup of the stabilizer, on which `σ` is standard at `0` and `μ` is a quadratic model.
* `exists_linearMap_stdSymplecticForm_apply_eq_fderiv`, `ker_eq_range_of_range_eq_image_isotropy`:
  the orbit directions of `G` in a slice for `K`, and those which vanish.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 6 (the
  local models of a symplectic toric orbifold).
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339 (the manifold case).
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff IsMulCommutative Manifold Pointwise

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
  {n : ℕ} {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → P}

/-! ### The orbit directions in a slice for the kernel -/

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
theorem exists_linearMap_stdSymplecticForm_apply_eq_fderiv
    (h : σ.IsToricOrbifoldPresentation I π μ)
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
    have hform' (v) : σ.bilinFormAt (s 0) (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
          (A (π.groupLieAlgebraMap I IT ξ)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v) =
        σ.bilinFormAt (s 0) (fundamentalVectorField IP ξ (s 0))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v) := by
      simp only [SmoothForm.bilinFormAt_apply]
      exact (hform _ _).trans ((hA _ _).trans (h.fderiv_comp_slice_apply hs ξ v))
    have hnull : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
        (A (π.groupLieAlgebraMap I IT ξ)) - fundamentalVectorField IP ξ (s 0) ∈
          LinearMap.ker (σ.bilinFormAt (s 0)) := by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)
      obtain ⟨u, hu, v, rfl⟩ := hspan w
      have hu' (w' : TangentSpace IP (s 0)) : σ.bilinFormAt (s 0) w' u = 0 :=
        (σ.isAlt_bilinFormAt (s 0)).isRefl.apply_eq_zero_of_mem_ker w' hu
      rw [map_add, hu', zero_add, map_sub]
      exact sub_eq_zero.2 (hform' v)
    rw [h.ker_bilinFormAt] at hnull
    obtain ⟨κ, hκ, hκs⟩ := hnull
    refine ⟨ξ + κ, (map_add _ ξ κ).trans (add_eq_left.2 (LinearMap.mem_ker.1 hκ)), ?_⟩
    have hadd := ((InfinitesimalAction.fundamental I G IP P).eval (s 0)).map_add ξ κ
    simp only [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply] at hadd hκs
    rw [hadd, hκs, add_sub_cancel]
  refine ⟨A, hA, hdir, fun τ τ' ↦ ?_⟩
  -- The moment map is constant on orbits, so orbits are isotropic.
  obtain ⟨ξ, -, hξ⟩ := hdir τ
  obtain ⟨ξ', -, hξ'⟩ := hdir τ'
  refine (hform _ _).symm.trans ?_
  rw [hξ, hξ']
  exact h.isEquivariantMomentMap.toIsMomentMap.eval₂_fundamentalVectorField_eq_zero_of_apply_smul_eq
    (fun g ↦ by rw [h.apply_smul_eq]) ξ ξ'

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- The kernel of the map `A : 𝔱 → ℂⁿ` of `exists_linearMap_stdSymplecticForm_apply_eq_fderiv` is
the image under `dπ` of the isotropy algebra. -/
private theorem apply_eq_zero_iff_mem_image_isotropy (h : σ.IsToricOrbifoldPresentation I π μ)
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

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- The kernel of the map `A : 𝔱 → ℂⁿ` of `exists_linearMap_stdSymplecticForm_apply_eq_fderiv` is
the range of any linear map `i : 𝔣 → 𝔱` whose image is the image under `dπ` of the isotropy
algebra. -/
theorem ker_eq_range_of_range_eq_image_isotropy (h : σ.IsToricOrbifoldPresentation I π μ)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    {A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ∀ τ v, stdSymplecticForm (A τ) v = fderiv ℝ
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0 v τ)
    (hdir : ∀ τ, ∃ ξ : GroupLieAlgebra I G, π.groupLieAlgebraMap I IT ξ = τ ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) =
        fundamentalVectorField IP ξ (s 0))
    {F : Type*} [AddCommGroup F] [Module ℝ F] {i : F →ₗ[ℝ] ET}
    (hrange : range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy (s 0)) :
    LinearMap.ker A = LinearMap.range i := by
  ext τ
  have hτ : A τ = 0 ↔ τ ∈ range i := by
    rw [hrange]
    exact h.apply_eq_zero_iff_mem_image_isotropy hs hA hdir τ
  rw [LinearMap.mem_ker, hτ, mem_range, LinearMap.mem_range]

/-- **A slice for the kernel is transverse to the null directions.** If the slice map
`(k, z) ↦ k • s z` of the kernel `K` of `π` has surjective differential at `(1, 0)`, then every
tangent vector at `s 0` is the sum of a null vector of `σ` and a vector in the image of `ds`. -/
theorem exists_mem_ker_add_mfderiv_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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
  have := d.finiteDimensional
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
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I π.ker F)
    (e : (F × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ≃ₗ[ℝ] EP) :
    finrank ℝ ET = n := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := d.finiteDimensional
  have he := e.finrank_eq
  have hdim := Subgroup.finrank_add_finrank_of_ker_eq ⟨π, h.contMDiff_hom⟩ rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  have := h.finrank_eq
  simp only [finrank_prod, finrank_euclideanSpace_fin] at he
  omega

/-! ### The weight model -/

omit [I.Boundaryless] [LieGroup IT ∞ T] in
/-- Let `A : 𝔱 → ℂⁿ` be the map of `exists_linearMap_stdSymplecticForm_apply_eq_fderiv`, and let
`C ⊆ ℂⁿ` be a subspace which together with the image of `A` spans the orthogonal of this image.
Then every vector orthogonal to the orbit directions of `G` is, up to an orbit direction, the image
under `ds` of a vector of `C`. -/
private theorem exists_sub_mfderiv_mem_orbitTangent (h : σ.IsToricOrbifoldPresentation I π μ)
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    {A : ET →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ∀ τ v, stdSymplecticForm (A τ) v = fderiv ℝ
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s) 0 v τ)
    (hdir : ∀ τ, ∃ ξ : GroupLieAlgebra I G, π.groupLieAlgebraMap I IT ξ = τ ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) =
        fundamentalVectorField IP ξ (s 0))
    {C : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (horth : LinearMap.range A ⊔ C =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A))
    {u : TangentSpace IP (s 0)}
    (hu : ∀ ξ : GroupLieAlgebra I G, σ.eval₂ (s 0) (fundamentalVectorField IP ξ (s 0)) u = 0) :
    ∃ c ∈ C, u - mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 c ∈
      (InfinitesimalAction.fundamental I G IP P).orbitTangent (s 0) := by
  -- Up to a null vector, `u = ds v` with `v` orthogonal to the image of `A`.
  obtain ⟨u₀, hu₀, v, rfl⟩ : ∃ u₀ ∈ LinearMap.ker (σ.bilinFormAt (s 0)),
      ∃ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        u₀ + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = u :=
    hspan u
  have hnull (w : TangentSpace IP (s 0)) : σ.eval₂ (s 0) w u₀ = 0 := by
    rw [← SmoothForm.bilinFormAt_apply]
    exact (σ.isAlt_bilinFormAt (s 0)).isRefl.apply_eq_zero_of_mem_ker _ hu₀
  have hv : v ∈ LinearMap.range A ⊔ C := by
    rw [horth, SymplecticForm.mem_orthogonal_iff]
    rintro _ ⟨τ, rfl⟩
    obtain ⟨ξ, rfl⟩ := h.surjective_groupLieAlgebraMap τ
    have hξ := hu ξ
    rw [SmoothBundleForm.eval₂_add_right, hnull, zero_add] at hξ
    exact (hA _ v).trans ((h.fderiv_comp_slice_apply hs ξ v).trans hξ)
  obtain ⟨_, ⟨τ, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
  have hsub : u₀ + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
        (A τ + c) - mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 c =
      u₀ + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 (A τ) :=
    sub_eq_of_eq_add ((congrArg (u₀ + ·) (map_add _ (A τ) c)).trans (add_assoc _ _ _).symm)
  refine ⟨c, hc, hsub ▸ Submodule.add_mem _ (h.ker_bilinFormAt_le_orbitTangent _ hu₀) ?_⟩
  obtain ⟨ξ, -, hξ⟩ := hdir τ
  exact (InfinitesimalAction.mem_orbitTangent_iff _ _).2
    ⟨ξ, (congrFun (InfinitesimalAction.fundamental_apply ξ) _).trans hξ.symm⟩

omit [I.Boundaryless] in
/-- **The coordinates of nonzero weight are the symplectic slice.** Let `s` be a slice at `s 0`
transverse to the null directions of `σ` and pulling `σ` back to the standard form at `0`, and let
`i : 𝔣 → 𝔱` be injective, with image that of the isotropy algebra of `s 0`. Suppose that `μ ∘ s` is
invariant near `0` under the rotations with weights `βₖ ∈ 𝔣*`, and that these weights span `𝔣*`.
Then the nonzero weights are a basis of `𝔣*`, and `ds` maps their coordinate space to vectors
orthogonal to the orbit directions, which together with orbit directions give all of them. -/
private theorem bijective_pi_and_exists_sub_mem_orbitTangent
    (h : σ.IsToricOrbifoldPresentation I π μ) (hn : finrank ℝ ET = n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : F →L[ℝ] ET} (hi : Injective i)
    (hrange : range i = π.groupLieAlgebraMap I IT ''
      (InfinitesimalAction.fundamental I G IP P).isotropy (s 0))
    (hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0)
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    (hform : ∀ v w, σ.eval₂ (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 w) =
        stdSymplecticForm v w)
    {β : Fin n → StrongDual ℝ F}
    (hinv : ∀ η, ∀ᶠ z in 𝓝 0, μ (s (weightRotation (fun k ↦ β k η) z)) = μ (s z))
    (hβ : ∀ η, (∀ k, β k η = 0) → η = 0) {J : Set (Fin n)} (hJ : ∀ k, k ∈ J ↔ β k ≠ 0) :
    Bijective (LinearMap.pi fun k : J ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      (∀ (ξ : GroupLieAlgebra I G) (z : EuclideanSpace ℝ J × EuclideanSpace ℝ J),
        σ.eval₂ (s 0) (fundamentalVectorField IP ξ (s 0))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
            (realExtension 0 z)) = 0) ∧
      ∀ u : TangentSpace IP (s 0),
        (∀ ξ : GroupLieAlgebra I G, σ.eval₂ (s 0) (fundamentalVectorField IP ξ (s 0)) u = 0) →
        ∃ z : EuclideanSpace ℝ J × EuclideanSpace ℝ J,
          u - mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
            (realExtension 0 z) ∈
              (InfinitesimalAction.fundamental I G IP P).orbitTangent (s 0) := by
  have : FiniteDimensional ℝ F := .of_injective i.toLinearMap hi
  obtain ⟨A, hA, hdir, hωA⟩ := h.exists_linearMap_stdSymplecticForm_apply_eq_fderiv hs hspan hform
  have hker : LinearMap.ker A = LinearMap.range i.toLinearMap :=
    h.ker_eq_range_of_range_eq_image_isotropy hs hA hdir hrange
  have hAβ (τ : ET) (k : Fin n) (hk : β k ≠ 0) : (A τ).1 k = 0 ∧ (A τ).2 k = 0 :=
    coord_eq_zero_of_comp_weightRotation_eventuallyEq
      (g := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∘ s)
      (fun η ↦ (hinv η).mono fun z hz ↦ congrArg LinearMap.toContinuousLinearMap hz) hA τ hk
  obtain ⟨hsurj, horth⟩ := surjective_pi_and_orthogonal_eq hn
    (by rw [hker, LinearMap.finrank_range_of_inj hi]) hβ hAβ hωA
  have hJ' : J = {k | β k ≠ 0} := Set.ext hJ
  -- `σ(ξ_P, ds v) = ω(A (dπ ξ), v)`.
  have hσ (ξ : GroupLieAlgebra I G) (v) : σ.eval₂ (s 0) (fundamentalVectorField IP ξ (s 0))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v) =
        stdSymplecticForm (A (π.groupLieAlgebraMap I IT ξ)) v :=
    (h.fderiv_comp_slice_apply hs ξ v).symm.trans (hA _ v).symm
  refine ⟨⟨?_, fun t ↦ ?_⟩, fun ξ z ↦ (hσ ξ _).trans ?_, fun u hu ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun η hη ↦ hβ η fun k ↦ ?_
    by_cases hk : k ∈ J
    · exact congrFun hη ⟨k, hk⟩
    · rw [not_not.1 fun h ↦ hk ((hJ k).2 h), zero_apply]
  · obtain ⟨η, hη⟩ := hsurj fun k ↦ t ⟨k, (hJ k).2 k.property⟩
    exact ⟨η, funext fun k ↦ congrFun hη ⟨k, (hJ k).1 k.property⟩⟩
  · -- The orbit directions have no coordinates in `J`.
    refine stdSymplecticForm_eq_zero_of_mem_coordSubmodule (s := Jᶜ)
      (mem_coordSubmodule.2 fun k hk ↦ hAβ _ k ((hJ k).1 (by simpa using hk))) ?_
    rw [compl_compl]
    exact mem_coordSubmodule.2 fun k hk ↦
      ⟨realExtension_fst_of_notMem 0 z hk, realExtension_snd_of_notMem 0 z hk⟩
  · obtain ⟨c, hc, hcu⟩ := h.exists_sub_mfderiv_mem_orbitTangent hs hspan hA hdir horth hu
    exact ⟨coordRestrict J c, by rwa [realExtension_zero_coordRestrict (hJ' ▸ hc)]⟩

variable [IP.Boundaryless]

/-- **A slice is moved by every nontrivial element.** An element of `G` which fixes the points near
`0` of a slice `s` transverse to the null directions of `σ` is `1`: it acts trivially on the tangent
space of the orbifold `P / K`. -/
theorem eq_one_of_eventually_smul_slice_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    [ProperSMul G P] [PreconnectedSpace (orbitRel.Quotient π.ker P)]
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    {g : G} (hg : ∀ᶠ z in 𝓝 0, g • s z = s z) : g = 1 := by
  have hg0 : g ∈ stabilizer G (s 0) := hg.self_of_nhds
  refine h.eq_one_of_forall_mfderiv_smul_eq_add hg0 fun w ↦ ?_
  obtain ⟨u, hu, v, rfl⟩ := hspan w
  -- `dg` fixes `ds v`, and moves the null vector `u`, an orbit direction, by a null vector.
  have hv : mfderiv IP IP (fun y : P ↦ g • y) (s 0)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v := by
    have h' := congr($(Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp (J := IP) (f := s)
      (g := id) (h := fun y ↦ g • y) (hg.mono fun _ hz ↦ hz.symm) rfl mdifferentiableAt_id
      (ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g (s 0))) v)
    rw [mfderiv_id] at h'
    exact h'.symm
  obtain ⟨w, hw, huw⟩ := h.exists_mem_ker_mfderiv_smul_eq_add hg0
    (h.ker_bilinFormAt_le_orbitTangent _ hu)
  refine ⟨w, hw, (map_add _ _ _).trans ((congrArg₂ (· + ·) huw hv).trans ?_)⟩
  exact add_right_comm _ _ _

/-- **The characters of a slice are faithful.** Let `s` be a slice at `s 0` transverse to the null
directions of `σ`, in which a subgroup `S` of `G` rotates the coordinates near `0` by characters
`χₖ`. If `G` acts properly on `P` and `P / K` is connected, the characters separate the elements of
`S`. -/
theorem injective_characters_of_weightModelSlice (h : σ.IsToricOrbifoldPresentation I π μ)
    [ProperSMul G P] [PreconnectedSpace (orbitRel.Quotient π.ker P)]
    (hspan : ∀ w : TangentSpace IP (s 0), ∃ u ∈ LinearMap.ker (σ.bilinFormAt (s 0)), ∃ v,
      u + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0 v = w)
    {S : Subgroup G} {χ : Fin n → S →ₜ* Circle} (hequiv : ∀ g : S, ∀ᶠ z in 𝓝 0,
      s (weightRotation (fun k ↦ Complex.arg (χ k g)) z) = (g : G) • s z) :
    Injective fun g k ↦ χ k g := by
  refine (injective_iff_map_eq_one (MonoidHom.mk' (fun g k ↦ χ k g)
    fun g g' ↦ funext fun k ↦ map_mul (χ k) g g')).2 fun g hg ↦ Subtype.ext ?_
  refine h.eq_one_of_eventually_smul_slice_eq hspan ((hequiv g).mono fun z hz ↦ ?_)
  have hg' (k : Fin n) : χ k g = 1 := congrFun hg k
  simp only [hg', Circle.coe_one, Complex.arg_one] at hz
  exact hz.symm.trans (congrArg s (congr($(weightRotation_zero) z)))

/-- **The weight normal form on a slice for the kernel of a toric orbifold presentation.** Let `A`
be a compact commutative subgroup of the stabilizer of `x`, a Lie group with Lie algebra `F` by the
embedded Lie subgroup data `d`. Then there are, for `n = dim T`, continuous characters
`χₖ : A → S¹` with weights `βₖ ∈ F*` and a slice `s : ℂⁿ → P` at `x` for the kernel `K` of `π`,
smooth on an open neighbourhood `U` of `0`, such that

* `s` is transverse to the null directions of `σ` and pulls `σ` back to the standard form at `0`;
* every point near `x` has the same value of `μ` as some point `s z`, `z ∈ U`;
* on `U`, `s` intertwines the rotation by the `χₖ(g)` with `g ∈ A`, so that `exp η` acts as the
  rotation by the angles `βₖ(η)`, and along the Lie algebra of `A` the moment map is
  `μ x - ½ Σₖ |zₖ|² βₖ`;
* if `A` has the same one-parameter subgroups as the stabilizer of `x`, then `μ` maps the
  neighbourhood filter of `x` onto the neighbourhood filter of `μ x` within
  `μ x + {ν | ν ∘ dπ|_F ∈ cone{-βₖ}}`.

This is `TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelSlice` for the actions of `K` and
`A`. -/
theorem exists_weightModelSlice [T2Space G] (h : σ.IsToricOrbifoldPresentation I π μ) {x : P}
    {A : Subgroup G} [IsMulCommutative A] (hA : IsCompact (A : Set G)) (hAx : A ≤ stabilizer G x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I A F) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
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
      (∀ g : A, ∀ z ∈ U,
        s (weightRotation (fun k ↦ Complex.arg (χ k g)) z) = (g : G) • s z) ∧
      (∀ z ∈ U, ∀ η : F, s (weightRotation (fun k ↦ β k η) z) =
          mulInvariantExp (I := 𝓘(ℝ, F)) (G := A) η • s z ∧
        μ (s z) (π.groupLieAlgebraMap I IT (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) =
          μ x (π.groupLieAlgebraMap I IT (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η)) +
            weightMomentMap β z η) ∧
      ((∀ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ A) ↔
          ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ stabilizer G x) →
        map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) (𝓝 x) =
          𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) +ᵥ
            {ν : StrongDual ℝ ET | ν.comp ((π.groupLieAlgebraMap I IT).comp
              (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I) : F →L[ℝ] ET) ∈ range (weightMomentMap β)}]
            (LinearMap.toContinuousLinearMap (μ x))) := by
  -- The kernel `K` of `π` and the group `A`, Lie groups acting on `P`.
  let dK := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := dK.chartedSpace
  have := dK.lieGroup
  have := dK.contMDiffSMul (I'' := IP) (M := P)
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := IP) (M := P)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨n, χ, β, r, s, hχ, hr, rfl, hloc, hs⟩ :=
    (h.isEquivariantMomentMap.toIsMomentMap.comp_monoidHom A.subtype
      (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).exists_weightModelSlice
        𝓘(ℝ, _) h.isClosed (h.ker_bilinFormAt_eq_orbitTangent dK) (h.isotropy_ker_eq_bot dK _)
        (fun a ↦ h.mpullback_smul a) (fun a ↦ hAx a.property)
  let U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ U := by
    simpa [U] using pow_pos hr 2
  have hsU := contMDiffOn_of_contMDiffOn_smul_slice hloc.contMDiffOn
  have hs0 := (hsU.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  have hinvert := (hloc ⟨(1, 0), mem_univ _, h0⟩).isInvertible_mfderiv (by simp)
  -- The rotation by the angles `βₖ(η)` is the action of `exp η`.
  have hexp (z) (hz : z ∈ U) (η : F) : s (weightRotation (fun k ↦ β k η) z) =
      mulInvariantExp (I := 𝓘(ℝ, F)) (G := A) η • s z :=
    ((congrArg weightRotation (funext fun k ↦ congrArg (fun u : Circle ↦ Complex.arg u)
      (hχ k η))).trans (weightRotation_arg_circleExp fun k ↦ β k η)) ▸
        (hs z hz).1 (mulInvariantExp (I := 𝓘(ℝ, F)) η)
  refine ⟨n, χ, β, s, U, h.finrank_eq_of_linearEquiv dK hinvert.choose.toLinearEquiv, hU, h0, rfl,
    hsU, h.exists_mem_ker_add_mfderiv_eq dK hs0 hinvert.surjective, (hs 0 h0).2.1, ?_, hχ,
    fun g z hz ↦ (hs z hz).1 g, fun z hz η ↦ ⟨hexp z hz η, (hs z hz).2.2 η⟩, fun hAexp ↦ ?_⟩
  · -- The orbits of the slice under `K` sweep out a neighbourhood of `s 0`.
    have hnhds := hloc.isLocalHomeomorphOn.map_nhds_eq (x := (1, 0)) ⟨mem_univ _, h0⟩
    rw [← one_smul π.ker (s 0), ← hnhds, eventually_map]
    filter_upwards [(continuous_snd.tendsto ((1 : π.ker), _)).eventually (hU.mem_nhds h0)]
      with ⟨k, z⟩ hz
    exact ⟨z, hz, (h.apply_smul_eq (k : G) (s z)).symm⟩
  · obtain ⟨μ', hμ'⟩ := h.exists_forall_quotientMk_eq
    let i : F →L[ℝ] ET := (π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I)
    obtain ⟨hi, hrange⟩ : Injective i ∧ range i = π.groupLieAlgebraMap I IT ''
        (InfinitesimalAction.fundamental I G IP P).isotropy (s 0) :=
      h.injective_and_range_groupLieAlgebraMap_comp_subtype d hAexp
    have : ContinuousSMul π.ker P := dK.contMDiffSMul (I'' := IP) (M := P) |>.continuousSMul
    exact (exists_isConvexChart_and_map_nhds_eq_of_slice hr hloc
      ((contMDiffAt_iff_contDiffAt.1 (h.contMDiff_toContinuousLinearMap.contMDiffAt.comp 0
        (hsU.contMDiffAt (hU.mem_nhds h0)))).hasStrictFDerivAt_fderiv (by simp))
      (f' := fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET))
      (fun y ↦ congrArg _ (hμ' y)) hi
      (fun z hz η ↦ congrArg _ ((congrArg μ (hexp z hz η)).trans (h.apply_smul_eq _ _)))
      (fun z hz ↦ ContinuousLinearMap.ext fun η ↦ sub_eq_iff_eq_add'.2 ((hs z hz).2.2 η))
      fun τ hτ ↦ hrange.ge (h.mem_criticalPoints_iff.1 hτ)).2

/-- **The weight model at a point of a toric orbifold.** Let `σ`, `π : G → T` and `μ` be a toric
orbifold presentation with `G` acting properly on `P`, such that the orbifold `P / K`, where `K` is
the kernel of `π`, is connected. Let `x ∈ P`, with stabilizer `S = G_x`, and let `𝔣` be the Lie
algebra of `S`. Then there are finitely many characters `χₖ` of `S`, with weights `βₖ ∈ 𝔣*`
determined by `χₖ (exp η) = e^{i βₖ(η)}`, and a linear map `j : ℂ^ι → T_x P` such that

* the characters separate the elements of `S`, and the weights are a basis of `𝔣*`;
* `j` intertwines the rotation `zₖ ↦ χₖ(g) zₖ` with the differential of `g` at `x`;
* `j` pulls `σ_x` back to the standard symplectic form;
* the image of `j` is orthogonal to the orbit directions `𝔤 · x`, and with them it spans the
  orthogonal of `𝔤 · x`;
* `μ` maps the neighbourhood filter of `x` onto the neighbourhood filter of `μ x` within the cone
  `μ x + {ν | ν ∘ dπ|_𝔣 ∈ cone{-βₖ}}`.

The second to fourth points say that `ℂ^ι`, rotated by the characters, is the symplectic slice at
`x`. The Lie group structure of `S` is given by the embedded Lie subgroup data `d`. -/
theorem exists_weightModel [T2Space G] [ProperSMul G P]
    [PreconnectedSpace (orbitRel.Quotient π.ker P)]
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P} {S : Subgroup G} (hS : stabilizer G x = S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I S F) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → S →ₜ* Circle) (β : ι → StrongDual ℝ F)
      (j : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →ₗ[ℝ] TangentSpace IP x),
      (∀ k (η : GroupLieAlgebra 𝓘(ℝ, F) S),
        χ k (mulInvariantExp (I := 𝓘(ℝ, F)) η) = Circle.exp (β k η)) ∧
      (∀ g, (∀ k, χ k g = 1) → g = 1) ∧
      Bijective (LinearMap.pi fun k ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      (∀ (g : S) z, j (weightRotation (fun k ↦ Complex.arg (χ k g)) z) =
        mfderiv IP IP (fun y : P ↦ (g : G) • y) x (j z)) ∧
      (∀ z w, σ.eval₂ x (j z) (j w) = stdSymplecticForm z w) ∧
      (∀ (ξ : GroupLieAlgebra I G) z, σ.eval₂ x (fundamentalVectorField IP ξ x) (j z) = 0) ∧
      (∀ u : TangentSpace IP x,
        (∀ ξ : GroupLieAlgebra I G, σ.eval₂ x (fundamentalVectorField IP ξ x) u = 0) →
        ∃ z, u - j z ∈ (InfinitesimalAction.fundamental I G IP P).orbitTangent x) ∧
      map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) (𝓝 x) =
        𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) +ᵥ
          {ν : StrongDual ℝ ET | ν.comp ((π.groupLieAlgebraMap I IT).comp
            (S.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I) : F →L[ℝ] ET) ∈ range (weightMomentMap β)}]
          (LinearMap.toContinuousLinearMap (μ x)) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have hST : Lie.IsTorus S := hS ▸ h.isTorus_stabilizer x
  have := hST.isMulCommutative
  have : PreconnectedSpace S := Subtype.preconnectedSpace hST.isConnected.isPreconnected
  obtain ⟨hi, hrange⟩ := h.injective_and_range_groupLieAlgebraMap_comp_subtype (x := x) d
    fun ξ ↦ by rw [hS]
  obtain ⟨n, χ, β, s, U, hn, hUo, h0, rfl, hsU, hspan, hform, -, hχ, hequiv, hmodel, hcone⟩ :=
    h.exists_weightModelSlice hST.isCompact hS.ge d
  have hU := hUo.mem_nhds h0
  replace hequiv (g : S) := eventually_of_mem hU (hequiv g)
  replace hcone := hcone fun ξ ↦ by rw [hS]
  have hs := (hsU.contMDiffAt hU).mdifferentiableAt (by simp)
  have hfaith := h.injective_characters_of_weightModelSlice hspan hequiv
  have hβ (η : F) (hη : ∀ k, β k η = 0) : η = 0 :=
    ContinuousMonoidHom.eq_zero_of_forall_weight_apply_eq_zero hfaith hχ hη
  let J : Set (Fin n) := {k | β k ≠ 0}
  have hJ (k) : k ∈ J ↔ β k ≠ 0 := by simp [J]
  have hJ' (k) (hk : k ∉ J) : β k = 0 := not_not.1 fun h ↦ hk ((hJ k).2 h)
  obtain ⟨hbij, horb, hcompl⟩ := h.bijective_pi_and_exists_sub_mem_orbitTangent (F := F) hn hi
    hrange hs hspan hform (fun η ↦ eventually_of_mem hU fun z hz ↦
      (congrArg μ (hmodel z hz η).1).trans (h.apply_smul_eq _ _)) hβ hJ
  rw [← range_weightMomentMap_of_forall_notMem_eq_zero J hJ'] at hcone
  set ds := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) IP s 0
  obtain ⟨j, hj⟩ : ∃ j : (EuclideanSpace ℝ J × EuclideanSpace ℝ J) →ₗ[ℝ] TangentSpace IP (s 0),
      ∀ z, j z = ds (realExtension 0 z) :=
    ⟨ds.toLinearMap ∘ₗ coordExtend J, fun z ↦ congrArg ds (coordExtend_apply z)⟩
  refine ⟨J, inferInstance, fun k ↦ χ k, fun k ↦ β k, j, fun k η ↦ hχ k η,
    fun g hg ↦ hfaith (funext fun k ↦ (?_ : χ k g = 1).trans (map_one _).symm), hbij,
    ?_, ?_, ?_, ?_, hcone⟩
  · -- The characters of weight zero are trivial, since `exp` is onto `S`.
    obtain ⟨η, rfl⟩ := mulInvariantExp_surjective (I := 𝓘(ℝ, F)) (G := S) g
    by_cases hk : k ∈ J
    exacts [hg ⟨k, hk⟩, (hχ k η).trans <| by
      rw [(congr($(hJ' k hk) η) : β k η = 0), Circle.exp_zero]]
  all_goals simp only [hj]
  -- `ds` intertwines the rotations with the action, since `s` does near `0`.
  exacts [fun g z ↦ (congrArg ds (realExtension_zero_weightRotation
      (Complex.arg <| χ · g) z)).trans (by
    have h' := DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp (J := IP)
        (hequiv g) (map_zero _) (weightRotation (Complex.arg <| χ · g)).mdifferentiableAt
        (ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) (g : G) (s 0)))
      (realExtension 0 z)
    rwa [ContinuousLinearMap.mfderiv_eq] at h'),
    fun z w ↦ (hform _ _).trans (stdSymplecticForm_realExtension 0 0 z w), horb, hcompl]

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
