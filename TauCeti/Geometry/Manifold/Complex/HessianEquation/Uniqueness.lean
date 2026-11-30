/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.HessianEquation
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.PDE.FullyNonlinear.SpectralLinearization
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Chart
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Comparison
import Mathlib.Topology.Order.Compact

/-!
# Uniqueness for complex Hessian equations

At a maximum of the difference of two admissible potentials, their relative spectra are
ordered coordinatewise. The admissible function preserves this order and the common positive
density cancels. On a compact manifold, using the maximum of each difference identifies the
two constants.

With equal constants, `f` takes the same value on the two eigenvalue functions, and the difference
`w = ψ - φ` solves a linear elliptic equation. In the coordinates of a holomorphic chart and a
basis of the model space, the two Hermitian forms `H_{χ + i ∂∂bar φ}` and `H_{χ + i ∂∂bar ψ}` and
the metric become Hermitian matrices. Their difference is twice the coordinate Levi matrix of `w`,
and `TauCeti.relativeSpectralLinearization` of `f` along the segment between them annihilates this
Levi matrix. That functional is continuous in the point and strictly positive on rank-one
directions, so the strong maximum principle for Levi-form operators
(`TauCeti.eqOn_const_of_apply_leviFormMatrix_nonneg_of_isMaxOn`) makes `w` constant near each of
its local maxima. On a compact connected manifold `w` is then constant, and the normalization
`sup φ = sup ψ = 0` makes it zero.

## Main declarations

* `TauCeti.IsNormalizedSolution.constant_eq`: two normalized solutions have the same constant.
* `TauCeti.IsAdmissiblePotential.eventually_sub_eq_of_isLocalMax`: the difference of two
  admissible potentials with the same values of `f` is constant near each of its local maxima.
* `TauCeti.IsAdmissiblePotential.exists_sub_eq_const`: on a compact connected manifold, that
  difference is constant.
* `TauCeti.IsNormalizedSolution.unique`: **uniqueness**, two normalized solutions `(c, φ)` and
  `(c', ψ)` have `c = c'` and `φ = ψ`.

## References

* V. Tosatti, B. Weinkove, *The complex Monge–Ampère equation on compact Hermitian manifolds*,
  J. Amer. Math. Soc. 23 (2010), 1187–1195, Corollary 1 (uniqueness for the Monge–Ampère
  equation, by the maximum principle).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 3.5 (the strong maximum principle).
-/

public section

open Complex Filter Module Set Topology
open scoped ComplexOrder ContDiff Manifold Matrix.Norms.Frobenius TauCeti.ComplexManifold

namespace TauCeti


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2}
  {Γ : Set (Fin (finrank ℂ E) → ℝ)} {f : (Fin (finrank ℂ E) → ℝ) → ℝ}
  {φ ψ F : X → ℝ} {c c' : ℝ}

namespace IsAdmissiblePotential

/-- At a local maximum of `ψ - φ`, the constant for `ψ` is at most the constant for `φ`. -/
theorem constant_le_of_isLocalMax_sub
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {x : X} (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hmax : IsLocalMax (ψ - φ) x) : c' ≤ c := by
  have h := hκ.apply_relEigenvalueFunction_le_of_isLocalMax_sub hχ
    hφ.contMDiff.contMDiffAt hψ.contMDiff.contMDiffAt hmax hf hΓ
    (hψ.mem_cone x)
  rw [hψ_eq x, hφ_eq x] at h
  exact (mul_le_mul_iff_of_pos_right (Real.exp_pos (F x))).mp h

/-- Two admissible solutions with the same data on a compact manifold have the same constant
when the admissible cone is stable under strictly positive increments. -/
theorem constant_eq_of_add_mem [CompactSpace X] [Nonempty X]
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  have hmax (w : X → ℝ) (hw : Continuous w) : ∃ x, IsLocalMax w x := by
    obtain ⟨x, _, hx⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hw.continuousOn
    exact ⟨x, hx.isLocalMax univ_mem⟩
  obtain ⟨x, hx⟩ := hmax (ψ - φ) (hψ.contMDiff.continuous.sub
    hφ.contMDiff.continuous)
  obtain ⟨y, hy⟩ := hmax (φ - ψ) (hφ.contMDiff.continuous.sub
    hψ.contMDiff.continuous)
  exact le_antisymm (hψ.constant_le_of_isLocalMax_sub hφ hψ_eq hφ_eq hf hΓ hκ (hχ y) hy)
    (hφ.constant_le_of_isLocalMax_sub hψ hφ_eq hψ_eq hf hΓ hκ (hχ x) hx)

/-- Two admissible solutions for the same admissible pair with convex cone have the same
constant on a compact complex manifold. -/
theorem constant_eq [CompactSpace X] [Nonempty X]
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hφ_eq : ∀ x, f (relEigenvalueFunction E κ χ φ x) = c * Real.exp (F x))
    (hψ_eq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = c' * Real.exp (F x))
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' :=
  hφ.constant_eq_of_add_mem hψ hφ_eq hψ_eq hf
    (fun _ hμ _ hd ↦ hf.isAdmissibleCone.add_mem_of_convex_of_forall_pos hconv hμ hd) hκ hχ

end IsAdmissiblePotential

namespace IsNormalizedSolution

/-- At a local maximum of `ψ - φ`, the constant for `ψ` is at most the constant for `φ`. -/
theorem constant_le_of_isLocalMax_sub
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {x : X} (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hmax : IsLocalMax (ψ - φ) x) : c' ≤ c :=
  hφ.admissible.constant_le_of_isLocalMax_sub hψ.admissible hφ.equation hψ.equation hf hΓ hκ hχ hmax

/-- Two normalized solutions with the same data on a compact manifold have the same constant
when the admissible cone is stable under strictly positive increments. -/
theorem constant_eq_of_add_mem [CompactSpace X]
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  let : Nonempty X := ⟨hφ.exists_eq_zero.choose⟩
  exact hφ.admissible.constant_eq_of_add_mem hψ.admissible hφ.equation hψ.equation hf hΓ hκ hχ

/-- Two normalized solutions for the same admissible pair with convex cone have the same
constant on a compact complex manifold. -/
theorem constant_eq [CompactSpace X]
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' := by
  let : Nonempty X := ⟨hφ.exists_eq_zero.choose⟩
  exact hφ.admissible.constant_eq hψ.admissible hφ.equation hψ.equation hf hconv hκ hχ

end IsNormalizedSolution

/-! ### Uniqueness of the potential -/

section Potential

local notation "Hermitian" =>
  selfAdjoint.submodule ℝ (Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ)

/-- The admissible pair and its convex cone, reindexed along the cast to the indices of the
normalized coordinate spectrum; an instance of `TauCeti.IsAdmissiblePair.comp_equiv`. -/
private theorem isAdmissiblePair_comp_castOrderIso (hf : IsAdmissiblePair Γ f)
    (hconv : Convex ℝ Γ) :
    IsAdmissiblePair
        {μ | μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)) ∈ Γ}
        (fun μ ↦ f (μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)))) ∧
      Convex ℝ {μ | μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)) ∈ Γ} :=
  ⟨hf.comp_equiv (Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E))).toEquiv,
    hconv.linear_preimage (LinearMap.funLeft ℝ ℝ _)⟩

/-- The linearization at `y` of the equation along the segment from `φ` to `ψ`, in the coordinates
of the chart at `x₀`. -/
private noncomputable def chartLinearization (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (Γ : Set (Fin (finrank ℂ E) → ℝ)) (f : (Fin (finrank ℂ E) → ℝ) → ℝ)
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ) (x₀ y : X) :
    Hermitian →L[ℝ] ℝ :=
  relativeSpectralLinearization
    {μ | μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)) ∈ Γ}
    (fun μ ↦ f (μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E))))
    (chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y) (ddbarChartHermitian hχ hφ x₀ y)
    (ddbarChartHermitian hχ hψ x₀ y)

/-- On the chart source, the normalized coordinate spectrum of an admissible potential lies in the
transported cone. -/
private theorem eigenvalues₀_ddbarChartHermitian_mem
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : IsAdmissiblePotential κ χ Γ φ) {x₀ y : X} (hy : y ∈ (chartAt E x₀).source) :
    (Matrix.relativeHermitianMatrix (chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y)
      (ddbarChartHermitian hχ hφ.contMDiff x₀ y)).property.isHermitian.eigenvalues₀ ∈
        {μ | μ ∘ Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E)) ∈ Γ} := by
  have h := hφ.mem_cone y
  rwa [relEigenvalueFunction_eq_chartFormMatrix hκ hχ hφ.contMDiff hy] at h

/-- The coordinate linearization is continuous on the chart source. -/
private theorem continuousOn_chartLinearization
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχc : IsSmoothForm 𝓘(ℝ, E) 0 χ)
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) (x₀ : X) :
    ContinuousOn (chartLinearization κ Γ f hχ hφ.contMDiff hψ.contMDiff x₀)
      (chartAt E x₀).source := by
  obtain ⟨hf', hconv'⟩ := isAdmissiblePair_comp_castOrderIso hf hconv
  have hH (u : X → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
      ContinuousOn (ddbarChartHermitian hχ hu x₀) (chartAt E x₀).source :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((continuousOn_chartFormMatrix_ddbarHermitianForm hχc hu x₀).congr fun y _ ↦
        coe_ddbarChartHermitian hχ hu x₀ y)
  exact (hf'.continuousOn_relativeSpectralLinearization hconv').comp
    ((continuousOn_chartFormMatrix_twoFormHermitianForm (κ.isSmoothForm.of_le (by simp)) x₀).prodMk
      ((hH φ hφ.contMDiff).prodMk (hH ψ hψ.contMDiff)))
    fun y hy ↦ ⟨posDef_chartFormMatrix_twoFormHermitianForm hκ hy,
      eigenvalues₀_ddbarChartHermitian_mem hκ hχ hφ hy,
      eigenvalues₀_ddbarChartHermitian_mem hκ hχ hψ hy⟩

/-- The coordinate linearization is strictly positive on nonzero rank-one directions. -/
private theorem chartLinearization_rankOne_pos
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {x₀ y : X}
    (hy : y ∈ (chartAt E x₀).source) {v : Fin (finrank ℂ E) → ℂ} (hv : v ≠ 0) :
    0 < chartLinearization κ Γ f hχ hφ.contMDiff hψ.contMDiff x₀ y
      ⟨Matrix.vecMulVec v (star v),
        (Matrix.posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩ := by
  obtain ⟨hf', hconv'⟩ := isAdmissiblePair_comp_castOrderIso hf hconv
  exact hf'.relativeSpectralLinearization_rankOne_pos hconv'
    (posDef_chartFormMatrix_twoFormHermitianForm hκ hy)
    (eigenvalues₀_ddbarChartHermitian_mem hκ hχ hφ hy)
    (eigenvalues₀_ddbarChartHermitian_mem hκ hχ hψ hy) hv

/-- At a point where `f` takes the same value on the two eigenvalue functions, the coordinate
linearization annihilates the coordinate Levi matrix of `ψ - φ`. -/
private theorem chartLinearization_leviFormMatrix
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {x₀ y : X}
    (hy : y ∈ (chartAt E x₀).source)
    (heq : f (relEigenvalueFunction E κ χ ψ y) = f (relEigenvalueFunction E κ χ φ y))
    (hcd : ContDiffAt ℝ 2 ((ψ - φ) ∘ (chartAt E x₀).symm) (chartAt E x₀ y)) :
    chartLinearization κ Γ f hχ hφ.contMDiff hψ.contMDiff x₀ y
      (leviFormMatrix ((ψ - φ) ∘ (chartAt E x₀).symm) (chartAt E x₀ y)
        (Module.finBasis ℂ E) hcd) = 0 := by
  obtain ⟨hf', hconv'⟩ := isAdmissiblePair_comp_castOrderIso hf hconv
  have hdiff : ddbarChartHermitian hχ hψ.contMDiff x₀ y - ddbarChartHermitian hχ hφ.contMDiff x₀ y =
      (2 : ℝ) • leviFormMatrix ((ψ - φ) ∘ (chartAt E x₀).symm) (chartAt E x₀ y)
        (Module.finBasis ℂ E) hcd := by
    ext1
    rw [Submodule.coe_sub, Submodule.coe_smul, coe_leviFormMatrix, coe_ddbarChartHermitian,
      coe_ddbarChartHermitian,
      chartFormMatrix_ddbarHermitianForm_sub hy hφ.contMDiff.contMDiffAt hψ.contMDiff.contMDiffAt]
    ext i j
    simp
  have h := hf'.relativeSpectralLinearization_sub hconv'
    (eigenvalues₀_ddbarChartHermitian_mem hκ hχ hφ hy)
    (eigenvalues₀_ddbarChartHermitian_mem hκ hχ hψ hy)
  have hval (u : X → ℝ) (hu : IsAdmissiblePotential κ χ Γ u) :
      f ((Matrix.relativeHermitianMatrix (chartFormMatrix x₀ (twoFormHermitianForm E κ.val) y)
        (ddbarChartHermitian hχ hu.contMDiff x₀ y)).property.isHermitian.eigenvalues₀ ∘
          Fin.castOrderIso (finrank_eq_card_basis (Module.finBasis ℂ E))) =
        f (relEigenvalueFunction E κ χ u y) := by
    rw [relEigenvalueFunction_eq_chartFormMatrix hκ hχ hu.contMDiff hy]
  rw [hdiff, map_smul, hval φ hφ, hval ψ hψ, heq, sub_self] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- **Local constancy at a maximum.** Let `φ` and `ψ` be admissible potentials, for an admissible
pair with convex cone, a Hermitian metric `κ` and a continuous real (1,1)-form `χ`, such that `f`
takes the same value on their eigenvalue functions near a local maximum `x₀` of `ψ - φ`. Then
`ψ - φ` is constant near `x₀`. -/
theorem IsAdmissiblePotential.eventually_sub_eq_of_isLocalMax
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    {x₀ : X} (heq : ∀ᶠ x in 𝓝 x₀,
      f (relEigenvalueFunction E κ χ ψ x) = f (relEigenvalueFunction E κ χ φ x))
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχc : IsSmoothForm 𝓘(ℝ, E) 0 χ)
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v])
    (hmax : IsLocalMax (ψ - φ) x₀) :
    ∀ᶠ y in 𝓝 x₀, (ψ - φ) y = (ψ - φ) x₀ := by
  set c := chartAt E x₀
  set T := (Module.finBasis ℂ E).equivFunL.symm
  set τ := (complexToRealEuclidean (Fin (finrank ℂ E))).symm
  -- The point of `X` with split real coordinates `z` in the chart at `x₀`.
  let Y := fun z ↦ c.symm (T (τ z))
  let P := fun y ↦ τ.symm (T.symm (c y))
  have hYP (y : X) (hy : y ∈ c.source) : Y (P y) = y := by simp [Y, P, c.left_inv hy]
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (ψ - φ) := hψ.contMDiff.sub hφ.contMDiff
  have hcd (y : X) (hy : y ∈ c.source) : ContDiffAt ℝ 2 ((ψ - φ) ∘ c.symm) (c y) :=
    hw.contMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := 2) x₀)) hy
  have hY : ContinuousAt Y (P x₀) := by
    refine (c.continuousAt_symm ?_).comp (T.continuous.comp τ.continuous).continuousAt
    simpa [P] using c.map_source (mem_chart_source E x₀)
  have hO : {z | T (τ z) ∈ c.target ∧ (ψ - φ) (Y z) ≤ (ψ - φ) x₀ ∧
      f (relEigenvalueFunction E κ χ ψ (Y z)) = f (relEigenvalueFunction E κ χ φ (Y z))} ∈
        𝓝 (P x₀) := by
    have hT : T (τ (P x₀)) ∈ c.target := by simpa [P] using c.map_source (mem_chart_source E x₀)
    rw [← hYP x₀ (mem_chart_source E x₀)] at hmax heq
    filter_upwards [(T.continuous.comp τ.continuous).continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hT), hY.preimage_mem_nhds hmax, hY.preimage_mem_nhds heq]
      with z hz hz' hz'' using ⟨hz, (hYP x₀ (mem_chart_source E x₀)) ▸ hz', hz''⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hO
  have hsrc (z : _) (hz : z ∈ Metric.ball (P x₀) r) : Y z ∈ c.source := c.map_target (hball hz).1
  have hcY (z : _) (hz : z ∈ Metric.ball (P x₀) r) : c (Y z) = T (τ z) := c.right_inv (hball hz).1
  have hcdT (z : _) (hz : z ∈ Metric.ball (P x₀) r) :
      ContDiffAt ℝ 2 (((ψ - φ) ∘ c.symm) ∘ T) (τ z) :=
    ((hcY z hz) ▸ hcd _ (hsrc z hz)).comp _ (T.contDiff.restrict_scalars ℝ).contDiffAt
  have hconst := eqOn_const_of_apply_leviFormMatrix_nonneg_of_isMaxOn
    (f := ((ψ - φ) ∘ c.symm) ∘ T)
    (L := fun z ↦ chartLinearization κ Γ f hχ hφ.contMDiff hψ.contMDiff x₀ (Y z)) Metric.isOpen_ball
    (Metric.mem_ball_self hr) (convex_ball _ _).isPreconnected
    ((continuousOn_chartLinearization hφ hψ hf hconv hκ hχc hχ x₀).comp
      (c.continuousOn_symm.comp (T.continuous.comp τ.continuous).continuousOn
        fun z hz ↦ (hball hz).1) hsrc)
    (fun z hz v hv ↦ chartLinearization_rankOne_pos hφ hψ hf hconv hκ hχ (hsrc z hz) hv) hcdT
    (fun z hz ↦ (chartLinearization_leviFormMatrix hφ hψ hf hconv hκ hχ (hsrc z hz)
      (hball hz).2.2 (hcd _ (hsrc z hz))).ge.trans_eq (congrArg _
        ((Module.finBasis ℂ E).leviFormMatrix_comp_equivFunL_symm (hcY z hz).symm
          (hcd _ (hsrc z hz)) _).symm))
    (fun z hz ↦ by
      -- The function read in split real coordinates is `ψ - φ` at the point `Y z`.
      change (ψ - φ) (Y z) ≤ (ψ - φ) (Y (P x₀))
      rw [hYP x₀ (mem_chart_source E x₀)]
      exact (hball hz).2.1)
  filter_upwards [((τ.symm.continuous.comp T.symm.continuous).continuousAt.comp
      (c.continuousAt (mem_chart_source E x₀))).preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    c.open_source.mem_nhds (mem_chart_source E x₀)] with y hy hys
  have h : (ψ - φ) (Y (P y)) = (ψ - φ) (Y (P x₀)) :=
    hconst (show P y ∈ Metric.ball (P x₀) r from hy)
  rwa [hYP y hys, hYP x₀ (mem_chart_source E x₀)] at h

/-- **The difference of two solutions with the same constant is constant.** On a compact
preconnected complex manifold with a Hermitian metric `κ` and a continuous real (1,1)-form `χ`, if
`φ` and `ψ` are admissible potentials for an admissible pair with convex cone and `f` takes the
same value on their eigenvalue functions at every point, then `ψ - φ` is constant. -/
theorem IsAdmissiblePotential.exists_sub_eq_const [CompactSpace X] [PreconnectedSpace X]
    (hφ : IsAdmissiblePotential κ χ Γ φ) (hψ : IsAdmissiblePotential κ χ Γ ψ)
    (heq : ∀ x, f (relEigenvalueFunction E κ χ ψ x) = f (relEigenvalueFunction E κ χ φ x))
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχc : IsSmoothForm 𝓘(ℝ, E) 0 χ)
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) :
    ∃ a : ℝ, ψ - φ = fun _ ↦ a := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
  have hw : Continuous (ψ - φ) := hψ.contMDiff.continuous.sub hφ.contMDiff.continuous
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hw.continuousOn
  -- The set where `ψ - φ` attains its maximum is closed, and open by local constancy.
  have hopen : IsOpen {x | (ψ - φ) x = (ψ - φ) x₀} := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hmax : IsLocalMax (ψ - φ) x :=
      Filter.Eventually.of_forall fun y ↦ (hx₀ (mem_univ y)).trans_eq hx.symm
    filter_upwards [hφ.eventually_sub_eq_of_isLocalMax hψ (Eventually.of_forall heq) hf hconv hκ
      hχc hχ hmax]
      with y hy using hy.trans hx
  have huniv := IsClopen.eq_univ ⟨isClosed_eq hw continuous_const, hopen⟩ ⟨x₀, rfl⟩
  exact ⟨(ψ - φ) x₀, funext fun x ↦ (Set.eq_univ_iff_forall.mp huniv x : _)⟩

/-- **Uniqueness of normalized solutions.** On a compact connected complex manifold with a
Hermitian metric `κ`, for an admissible pair with convex cone, a continuous real (1,1)-form `χ`
and the same right-hand side, two normalized solutions `(c, φ)` and `(c', ψ)` coincide: `c = c'`
and `φ = ψ`. -/
theorem IsNormalizedSolution.unique [CompactSpace X] [PreconnectedSpace X]
    (hφ : IsNormalizedSolution κ χ Γ f F c φ)
    (hψ : IsNormalizedSolution κ χ Γ f F c' ψ)
    (hf : IsAdmissiblePair Γ f) (hconv : Convex ℝ Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχc : IsSmoothForm 𝓘(ℝ, E) 0 χ)
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) : c = c' ∧ φ = ψ := by
  have hc := hφ.constant_eq hψ hf hconv hκ hχ
  subst hc
  obtain ⟨a, ha⟩ := hφ.admissible.exists_sub_eq_const hψ.admissible
    (fun x ↦ (hψ.equation x).trans (hφ.equation x).symm) hf hconv hκ hχc hχ
  have hpt (x : X) : ψ x = φ x + a := by
    have := congrFun ha x
    simp only [Pi.sub_apply] at this
    linarith
  obtain ⟨x₁, hx₁⟩ := hφ.exists_eq_zero
  obtain ⟨x₂, hx₂⟩ := hψ.exists_eq_zero
  have ha0 : a = 0 := le_antisymm (by linarith [hψ.nonpos x₁, hpt x₁])
    (by linarith [hφ.nonpos x₂, hpt x₂])
  exact ⟨rfl, funext fun x ↦ by rw [hpt x, ha0, add_zero]⟩

end Potential

end TauCeti
