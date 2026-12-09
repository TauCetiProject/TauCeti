/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Analysis.Calculus.Morse.WeightMomentNormSq
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormSq
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Minimal degeneracy of the norm square of a torus moment map

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a finite-dimensional
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`, and
let `T : 𝔤* → V` be a linear map into a real inner product space, for instance an isometry for an
inner product on `𝔤*`. The critical points of the norm square `f = ‖T ∘ μ‖²` are degenerate in
general, but Kirwan showed that `f` is *minimally degenerate*: each component `C` of the critical
set lies in a submanifold `Σ` on which `f` attains its minimum exactly along `C`, and whose
tangent space at *every* point of `C` is a maximal subspace on which the Hessian of `f` is
positive semidefinite. This is the local input to Kirwan's Morse theory of the norm-square
stratification.

This file proves this condition near every critical point `x₀`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_minimizingManifold_norm_apply_sq`): there is a
submanifold `Σ` through `x₀` on which, near `x₀`, `f` is bounded below by `f x₀`, which contains
every nearby critical point, and on which the critical points are exactly the points where this
minimum is attained; and at every critical point `y` near `x₀` the tangent space of `Σ` at `y` is
a maximal subspace on which the Hessian of `f` at `y` is positive semidefinite.

The submanifold is cut out as `Σ = Ψ⁻¹ S` by a map `Ψ` into a Euclidean space, smooth at `x₀` with
surjective differential at every point near `x₀`, and a linear subspace `S`; its tangent space at
a point `y` is the preimage of `S` under the differential of `Ψ` at `y`, and at a critical point
its dimension is that of `M` minus the Morse index of `f` at `y`.
By `TauCeti.finrank_add_morseIndex_le`, applied to the Hessian in the preferred chart
(`TauCeti.criticalHessian_apply_self`), no subspace of larger dimension carries a positive
semidefinite critical Hessian.

## The argument

In the weight chart `ψ` of the stabilizer `G_{x₀}` at its fixed point `x₀`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`), the moment map reads as the
weight model on the isotropy algebra, so near `0 = ψ x₀` the function `f ∘ ψ⁻¹` is the polynomial
`p(a, z) = ‖ν + a + ∑ₖ ‖zₖ‖² wₖ‖²` composed with a smooth map `Φ` whose derivative at `0` is onto
(`TauCeti.exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap`). The polynomial `p` is
minimally degenerate along the linear subspace `Σ₀ = {zₖ = 0 whenever ⟪b, wₖ⟫ < 0}`, with `b` the
residual at the critical point (`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq`,
`TauCeti.finrank_add_morseIndex_norm_add_sum_smul_sq`), and minimal degeneracy passes to `p ∘ Φ`
along `Φ⁻¹ Σ₀` (`TauCeti.eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp`,
`TauCeti.finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp`). Finally `Ψ` is
`Φ ∘ ψ` followed by a linear identification of the model space with a Euclidean space, and the
critical Hessian of `f` at a critical point `y` of the chart is the Hessian of `f ∘ ψ⁻¹` at `ψ y`
read through the differential of `ψ`
(`TauCeti.toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph`). The same model
statements apply at every critical point `y` near `x₀`, where `dΦ` is still onto, with the
subspace `Σ₀` of the residual at `y`. This residual is that of `x₀`
(`TauCeti.eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp`), so `Σ₀` and
hence `Σ` serve all these critical points at once.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984 (minimally degenerate functions, and the minimal
  degeneracy of the norm square of a moment map).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (the local normal form of the norm square of a moment map).
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Read in the weight chart `ψ` of the stabilizer at `x₀`, the norm square `‖T ∘ μ‖²` is near
`ψ x₀` the polynomial model `p(a, z) = ‖ν + a + ∑ₖ ‖zₖ‖² wₖ‖²` composed with a smooth map `Φ`
whose derivative at `ψ x₀` has a continuous right inverse. -/
private theorem exists_eventuallyEq_norm_add_sum_smul_sq_comp
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V) (x₀ : M) :
    ∃ (n : ℕ) (ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞)
      (W : Submodule ℝ V) (_ : FiniteDimensional ℝ W) (s : Finset (Fin n)) (ν : V) (w : s → V)
      (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → W × (s → ℂ))
      (R : W × (s → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      x₀ ∈ ψ.source ∧ ContDiffAt ℝ ∞ Φ (ψ x₀) ∧ fderiv ℝ Φ (ψ x₀) ∘L R = .id ℝ _ ∧
        (fun y ↦ ‖T (μ y)‖ ^ 2) ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)]
          (fun x : W × (s → ℂ) ↦ ‖ν + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2) ∘ Φ := by
  obtain ⟨n, F, β, ψ, -, hx₀, hψ0, hg, hgF, hrange, hvan⟩ :=
    h.exists_weightChart_comp_eq_weightMomentMap hσ hG x₀
  set m : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  -- Read `T` as a continuous linear map `T'` on the continuous dual `𝔤*`; `𝔤` is the model space
  -- `E`, so `μ y` is a linear form on `E`.
  set T' : StrongDual ℝ E →L[ℝ] V := LinearMap.compCoeStrongDual (F := E) T
  have hT' (y : M) : T' (m y) = T (μ y) := T.compCoeStrongDual_toContinuousLinearMap (F := E) (μ y)
  obtain ⟨W, hW, s, w, Φ, R, -, hΦ, hR, hpΦ⟩ :=
    exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap (by simp) hg hgF hrange hvan T'
  have hfun : (fun y ↦ ‖T (μ y)‖ ^ 2) ∘ ψ.symm = fun v ↦ ‖T' ((m ∘ ψ.symm) v)‖ ^ 2 :=
    funext fun v ↦ by simp only [comp_apply, hT']
  refine ⟨n, ψ, W, hW, s, T' ((m ∘ ψ.symm) 0), w, Φ, R, hx₀, ?_, ?_, ?_⟩ <;> rw [hψ0]
  exacts [hΦ, hR, hfun ▸ hpΦ]

section Chart

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {ψ : PartialDiffeomorph I' 𝓘(ℝ, N) M N ∞} {W : Submodule ℝ V} [FiniteDimensional ℝ W]
  {ι : Type*} [Fintype ι] {ν : V} {w : ι → V} {Φ : N → W × (ι → ℂ)}
  {R : W × (ι → ℂ) →L[ℝ] N} {f : M → ℝ} {x₀ : M}

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [T2Space M]
  [FiniteDimensional ℝ N] [FiniteDimensional ℝ W] in
/-- If `f` reads near `ψ x₀` as the polynomial model composed with a submersion `Φ`, then near a
critical point `x₀` it is bounded below by `f x₀` on `(Φ ∘ ψ)⁻¹ Σ₀`, and its critical points are
the points there at which it takes the value `f x₀`. -/
private theorem eventually_le_and_mvfderiv_eq_zero_iff (hx₀ψ : x₀ ∈ ψ.source)
    (hfM : ContMDiff I' 𝓘(ℝ) 2 f) (hΦ : ContDiffAt ℝ 2 Φ (ψ x₀))
    (hR : fderiv ℝ Φ (ψ x₀) ∘L R = .id ℝ _)
    (hf : f ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)]
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2) ∘ Φ)
    (hcrit : fderiv ℝ (f ∘ ψ.symm) (ψ x₀) = 0) :
    ∀ᶠ x in 𝓝 x₀,
      ((∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
        (Φ (ψ x)).2 i = 0) → f x₀ ≤ f x) ∧
      (mvfderiv I' f x = 0 ↔
        (∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
          (Φ (ψ x)).2 i = 0) ∧ f x = f x₀) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hΦ1 : ContDiffAt ℝ 1 Φ (ψ x₀) := hΦ.of_le one_le_two
  have hψc : Tendsto ψ (𝓝 x₀) (𝓝 (ψ x₀)) :=
    (ψ.contMDiffOn_toFun.continuousOn.continuousAt (ψ.open_source.mem_nhds hx₀ψ)).tendsto
  have hfψ : ∀ᶠ x in 𝓝 x₀, (f ∘ ψ.symm) (ψ x) = f x :=
    eventually_of_mem (ψ.open_source.mem_nhds hx₀ψ) fun x hx ↦ by simp [ψ.left_inv hx]
  filter_upwards [hψc.eventually
      (eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ1 hR hcrit),
    hψc.eventually
      (eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ1 hR hcrit),
    hfψ, ψ.open_source.mem_nhds hx₀ψ] with x h₁ h₂ hfx hxs
  rw [hfx, hfψ.self_of_nhds] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [ψ.mvfderiv_eq_zero_iff_fderiv_comp_symm_eq_zero hn hxs
    ((hfM x).mdifferentiableAt two_ne_zero), h₂]

omit [IsManifold I' ∞ M] [T2Space M] in
/-- If `f` reads near `ψ x₀` as the polynomial model composed with a submersion `Φ`, then at a
critical point `x₀` its critical Hessian is positive semidefinite on the preimage `K` under
`d(Φ ∘ ψ)_{x₀}` of `Σ₀`, and `dim K + ind_{x₀} f = dim M`, for any description of `K` by
membership. -/
private theorem criticalHessian_nonneg_and_finrank_comap_add_manifoldMorseIndex
    (hx₀ψ : x₀ ∈ ψ.source) (hfM : ContMDiff I' 𝓘(ℝ) 2 f) (hΦ : ContDiffAt ℝ 2 Φ (ψ x₀))
    (hR : fderiv ℝ Φ (ψ x₀) ∘L R = .id ℝ _)
    (hf : f ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)]
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2) ∘ Φ)
    (hx₀ : mvfderiv I' f x₀ = 0) (hcrit : fderiv ℝ (f ∘ ψ.symm) (ψ x₀) = 0) :
    (∀ v : TangentSpace I' x₀,
      (∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
        (fderiv ℝ Φ (ψ x₀) (mvfderiv I' ψ x₀ v)).2 i = 0) →
      0 ≤ criticalHessian I' f x₀ v v) ∧
    ∀ K : Submodule ℝ (TangentSpace I' x₀), (∀ v, v ∈ K ↔
      ∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
        (fderiv ℝ Φ (ψ x₀) (mvfderiv I' ψ x₀ v)).2 i = 0) →
      finrank ℝ K + manifoldMorseIndex I' f x₀ = finrank ℝ E' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : FiniteDimensional ℝ (TangentSpace I' x₀) := inferInstanceAs (FiniteDimensional ℝ E')
  -- The critical Hessian of `f` at `x₀` is the Hessian of `f ∘ ψ⁻¹` read through `dψ_{x₀}`.
  have hQ := toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph (κ := ψ)
    (by simp) hx₀ψ (hfM x₀) hx₀
  have hcH (v : TangentSpace I' x₀) : criticalHessian I' f x₀ v v =
      hessianQuadraticForm (f ∘ ψ.symm) (ψ x₀) (mvfderiv I' ψ x₀ v) := by
    have h₁ : criticalHessian I' f x₀ v v = ((hessianQuadraticForm (f ∘ ψ.symm) (ψ x₀)).comp
        (mfderiv I' 𝓘(ℝ, N) ψ x₀ : TangentSpace I' x₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, N) (ψ x₀))) v := by
      simpa using congr($hQ v)
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ψ x₀ v,
      NormedSpace.fromTangentSpace_apply]
    exact h₁.trans (QuadraticMap.comp_apply _ _ _)
  have hidx : manifoldMorseIndex I' f x₀ = morseIndex (f ∘ ψ.symm) (ψ x₀) := by
    rw [manifoldMorseIndex_eq_sigNeg_criticalHessian, hQ, morseIndex_def]
    exact QuadraticForm.sigNeg_comp_of_surjective _ (ψ.isInvertible_mfderiv hn hx₀ψ).surjective
  refine ⟨fun v hv ↦ ?_, fun K hK ↦ ?_⟩
  · rw [hcH]
    exact hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ hR hcrit hv
  -- `K` is the preimage of `Σ₀` under `dΦ_{ψ x₀} ∘ dψ_{x₀}`.
  obtain rfl : K = (((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))).comap (fderiv ℝ Φ (ψ x₀) : N →ₗ[ℝ] W × (ι → ℂ))).comap
          (mvfderiv I' ψ x₀ : TangentSpace I' x₀ →ₗ[ℝ] N) := by
    ext v
    rw [hK, Submodule.mem_comap, Submodule.mem_comap]
    simp
  -- The differential of `ψ` at `x₀`, read in `N`, is a linear isomorphism `Lψ`, which preserves
  -- the dimension of subspaces.
  set Lψ : TangentSpace I' x₀ ≃ₗ[ℝ] N :=
    LinearEquiv.ofBijective (mvfderiv I' ψ x₀ : TangentSpace I' x₀ →ₗ[ℝ] N)
      (ψ.bijective_mvfderiv hn hx₀ψ)
  rw [show (mvfderiv I' ψ x₀ : TangentSpace I' x₀ →ₗ[ℝ] N) = (Lψ : TangentSpace I' x₀ →ₗ[ℝ] N)
    from LinearMap.ext fun v ↦ (LinearEquiv.ofBijective_apply _ v).symm,
    Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, hidx,
    finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ hR hcrit]
  exact Lψ.finrank_eq.symm

omit [IsManifold I' ∞ M] [T2Space M] in
/-- If `f` reads near `ψ x₀` as the polynomial model composed with a submersion `Φ`, then near a
critical point `x₀` the conclusions of
`criticalHessian_nonneg_and_finrank_comap_add_manifoldMorseIndex` hold at every critical point `y`
of `f`, for the preimage under `d(Φ ∘ ψ)_y` of the subspace `Σ₀` of the residual at `x₀`: the
residual is the same at all these critical points. -/
private theorem eventually_criticalHessian_nonneg_and_finrank_comap_add_manifoldMorseIndex
    (hx₀ψ : x₀ ∈ ψ.source) (hfM : ContMDiff I' 𝓘(ℝ) 2 f) (hΦ : ContDiffAt ℝ 2 Φ (ψ x₀))
    (hR : fderiv ℝ Φ (ψ x₀) ∘L R = .id ℝ _)
    (hf : f ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)]
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ k, ‖x.2 k‖ ^ 2 • w k‖ ^ 2) ∘ Φ)
    (hcrit : fderiv ℝ (f ∘ ψ.symm) (ψ x₀) = 0) :
    ∀ᶠ y in 𝓝 x₀, mvfderiv I' f y = 0 →
      (∀ v : TangentSpace I' y,
        (∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
          (fderiv ℝ Φ (ψ y) (mvfderiv I' ψ y v)).2 i = 0) →
        0 ≤ criticalHessian I' f y v v) ∧
      ∀ K : Submodule ℝ (TangentSpace I' y), (∀ v, v ∈ K ↔
        ∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 →
          (fderiv ℝ Φ (ψ y) (mvfderiv I' ψ y v)).2 i = 0) →
        finrank ℝ K + manifoldMorseIndex I' f y = finrank ℝ E' := by
  have hψc : Tendsto ψ (𝓝 x₀) (𝓝 (ψ x₀)) :=
    (ψ.contMDiffOn_toFun.continuousOn.continuousAt (ψ.open_source.mem_nhds hx₀ψ)).tendsto
  -- Near `ψ x₀`, `Φ` stays `C²`, its derivative keeps a right inverse, `f ∘ ψ⁻¹` stays `p ∘ Φ`,
  -- and every critical point has the residual of `ψ x₀`.
  filter_upwards [hψc.eventually (hΦ.eventually (by simp)), hψc.eventually hf.eventuallyEq_nhds,
    hψc.eventually (ContinuousLinearMap.eventually_exists_rightInverse_norm_le
      (hΦ.fderiv_right (m := 1) le_rfl).continuousAt hR),
    hψc.eventually (eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp hf
      (hΦ.of_le one_le_two) hR hcrit), ψ.open_source.mem_nhds hx₀ψ]
    with y hΦy hfy hQ hres hy hy₀
  obtain ⟨Q, hQ, -⟩ := hQ
  have hcy : fderiv ℝ (f ∘ ψ.symm) (ψ y) = 0 :=
    (ψ.mvfderiv_eq_zero_iff_fderiv_comp_symm_eq_zero (by simp) hy
      ((hfM y).mdifferentiableAt two_ne_zero)).1 hy₀
  rw [← hres hcy]
  exact criticalHessian_nonneg_and_finrank_comap_add_manifoldMorseIndex hy hfM hΦy hQ hfy hy₀ hcy

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [T2Space M]
  [FiniteDimensional ℝ N] [FiniteDimensional ℝ W] in
/-- If `Φ` is `C¹` at `ψ x₀`, then near `x₀` the differential of `Ψ = e ∘ Φ ∘ ψ`, for a continuous
linear equivalence `e`, is `e ∘ dΦ_{ψ y} ∘ dψ_y`. -/
private theorem eventually_mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : (W × (ι → ℂ)) ≃L[ℝ] F) (hx₀ψ : x₀ ∈ ψ.source) (hΦ : ContDiffAt ℝ 1 Φ (ψ x₀)) :
    ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace I' y, mvfderiv I' (fun x ↦ e (Φ (ψ x))) y v =
      e (fderiv ℝ Φ (ψ y) (mvfderiv I' ψ y v)) := by
  have hψc : Tendsto ψ (𝓝 x₀) (𝓝 (ψ x₀)) :=
    (ψ.contMDiffOn_toFun.continuousOn.continuousAt (ψ.open_source.mem_nhds hx₀ψ)).tendsto
  filter_upwards [ψ.open_source.mem_nhds hx₀ψ, hψc.eventually (hΦ.eventually (by simp))]
    with y hy hΦy v
  have hΦd : DifferentiableAt ℝ Φ (ψ y) := hΦy.differentiableAt one_ne_zero
  have hcomp := mvfderiv_comp_apply y (g := fun z ↦ e (Φ z))
    (e.differentiableAt.comp _ hΦd).mdifferentiableAt (ψ.mdifferentiableAt (by simp) hy) v
  have hfd : fderiv ℝ (fun z ↦ e (Φ z)) (ψ y) = (e : _ →L[ℝ] _).comp (fderiv ℝ Φ (ψ y)) :=
    (e.hasFDerivAt.comp (ψ y) hΦd.hasFDerivAt).fderiv
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hfd] at hcomp
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ψ y v, NormedSpace.fromTangentSpace_apply]
  exact hcomp

end Chart

/-- **Minimal degeneracy of the norm square of a torus moment map.** Let a compact commutative Lie
group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and let `T : 𝔤* → V` be a linear map into a real inner
product space. Let `x₀` be a critical point of `f = ‖T ∘ μ‖²`. Then there are a map `Ψ` from `M`
to a Euclidean space and a linear subspace `S` such that `Ψ` is smooth at `x₀` and has surjective
differential at every point near `x₀`, so that near `x₀` the set `Σ = Ψ⁻¹ S` is a `C¹`
submanifold, with tangent space `(dΨ_y)⁻¹ S` at `y`, and:

* near `x₀`, `f` is bounded below by `f x₀` on `Σ`;
* near `x₀`, the critical points of `f` are exactly the points of `Σ` where `f = f x₀`;
* at every critical point `y` of `f` near `x₀`, the critical Hessian of `f` at `y` is positive
  semidefinite on the tangent space `K_y = (dΨ_y)⁻¹ S` of `Σ` at `y`, and
  `dim K_y + ind_y f = dim M`, so that `K_y` is a maximal subspace on which the critical Hessian is
  positive semidefinite (`TauCeti.finrank_add_morseIndex_le`, read in the preferred chart).

This is Kirwan's minimal degeneracy near `x₀`: the critical set of `f` near `x₀` is the set where
`f` attains its minimum on `Σ`, and the tangent space of `Σ` is maximal for the Hessian at each of
its points, not only at `x₀`. -/
theorem exists_minimizingManifold_norm_apply_sq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V) {x₀ : M}
    (hx₀ : mvfderiv I' (fun y ↦ ‖T (μ y)‖ ^ 2) x₀ = 0) :
    ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
      (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I' Ψ y)) ∧
      (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → ‖T (μ x₀)‖ ^ 2 ≤ ‖T (μ x)‖ ^ 2) ∧
      (∀ᶠ x in 𝓝 x₀, mvfderiv I' (fun y ↦ ‖T (μ y)‖ ^ 2) x = 0 ↔
        Ψ x ∈ S ∧ ‖T (μ x)‖ ^ 2 = ‖T (μ x₀)‖ ^ 2) ∧
      ∀ᶠ y in 𝓝 x₀, mvfderiv I' (fun y ↦ ‖T (μ y)‖ ^ 2) y = 0 →
        (∀ v : TangentSpace I' y, mvfderiv I' Ψ y v ∈ S →
          0 ≤ criticalHessian I' (fun y ↦ ‖T (μ y)‖ ^ 2) y v v) ∧
        finrank ℝ (S.comap (mvfderiv I' Ψ y : TangentSpace I' y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
          manifoldMorseIndex I' (fun y ↦ ‖T (μ y)‖ ^ 2) y = finrank ℝ E' := by
  obtain ⟨n, ψ, W, _, s, ν, w, Φ, R, hx₀ψ, hΦ, hR, hf⟩ :=
    exists_eventuallyEq_norm_add_sum_smul_sq_comp h hσ hG T x₀
  have hfM : ContMDiff I' 𝓘(ℝ) 2 fun y ↦ ‖T (μ y)‖ ^ 2 := h.contMDiff_two_norm_apply_sq T
  have hΦ2 : ContDiffAt ℝ 2 Φ (ψ x₀) := hΦ.of_le (by simp)
  -- `x₀` is a critical point of the reading `f ∘ ψ⁻¹` of `f` through `ψ`.
  have hcrit : fderiv ℝ ((fun y ↦ ‖T (μ y)‖ ^ 2) ∘ ψ.symm) (ψ x₀) = 0 :=
    (ψ.mvfderiv_eq_zero_iff_fderiv_comp_symm_eq_zero (by simp) hx₀ψ
      ((hfM x₀).mdifferentiableAt two_ne_zero)).1 hx₀
  have hA := eventually_le_and_mvfderiv_eq_zero_iff hx₀ψ hfM hΦ2 hR hf hcrit
  have hB :=
    eventually_criticalHessian_nonneg_and_finrank_comap_add_manifoldMorseIndex hx₀ψ hfM hΦ2 hR hf
      hcrit
  -- `Ψ` is `Φ ∘ ψ` followed by a linear identification `e` of the model with a Euclidean space,
  -- and `S` is the image of `Σ₀` under `e`.
  set e : (W × (s → ℂ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (W × (s → ℂ)))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set Ψ : M → EuclideanSpace ℝ (Fin (finrank ℝ (W × (s → ℂ)))) := fun x ↦ e (Φ (ψ x))
  set S := ((⊤ : Submodule ℝ W).prod
    (Submodule.pi {i | ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0}
      fun _ ↦ (⊥ : Submodule ℝ ℂ))).comap
    (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ (W × (s → ℂ)))) →ₗ[ℝ] _)
  have hmem (z : W × (s → ℂ)) : e z ∈ S ↔
      ∀ i, ⟪ν + (Φ (ψ x₀)).1 + ∑ j, ‖(Φ (ψ x₀)).2 j‖ ^ 2 • w j, w i⟫ < 0 → z.2 i = 0 := by
    simp [S]
  have hD := eventually_mvfderiv_apply e hx₀ψ (hΦ.of_le (by simp))
  have hΨ : ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (W × (s → ℂ))))) ∞ Ψ x₀ :=
    (e.contDiff.contDiffAt.comp _ hΦ).contMDiffAt.comp x₀
      (ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds hx₀ψ))
  -- `dΨ_{x₀}` is onto: `dψ_{x₀}` is invertible and `dΦ_{ψ x₀}` has a right inverse; so is `dΨ_y`
  -- for `y` near `x₀`.
  have hsurj : Surjective (mvfderiv I' Ψ x₀) := fun z ↦ by
    obtain ⟨u, hu⟩ := (ψ.bijective_mvfderiv (by simp) hx₀ψ).2 (R (e.symm z))
    refine ⟨u, ?_⟩
    rw [hD.self_of_nhds, hu]
    simpa using congr(e $(DFunLike.congr_fun hR (e.symm z)))
  refine ⟨_, Ψ, S, hΨ, ((isRegularPoint_iff_surjective_mvfderiv.2 hsurj).eventually_isRegularPoint
      hΨ (by simp)).mono fun _ hy ↦ isRegularPoint_iff_surjective_mvfderiv.1 hy,
    hA.mono fun x hx hxS ↦ hx.1 ((hmem _).1 hxS), hA.mono fun x hx ↦ by rw [hx.2, hmem],
    (hB.and hD).mono fun y ⟨hBy, hDy⟩ hy₀ ↦
      ⟨fun v hv ↦ (hBy hy₀).1 v ((hmem _).1 (hDy v ▸ hv)), (hBy hy₀).2 _ fun v ↦ ?_⟩⟩
  -- The tangent space of `Σ` at `y` is the preimage of `Σ₀` under `d(Φ ∘ ψ)_y`.
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hDy, hmem]

end SmoothTwoForm.IsMomentMap

end TauCeti
