/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection

/-!
# Elliptic equations in the space of all distributional sections

Let `M` be a σ-compact manifold of positive dimension modelled on `ℝⁿ`, let `E` and `F` be smooth
complex vector bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). It acts on
distributional sections, `P : 𝓓'(E) → 𝓓'(F)`, through its density transpose
(`ContinuousLinearMap.extendBundleDistributionCLM`). This file compares this action with the
operator on smooth sections, and with the action on Banach spaces of distributional sections. No
regularity of the distributional sections is assumed.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `map_ker_extendBundleDistributionCLM`: every distributional solution of `P u = 0` is smooth.
* `comap_range_extendBundleDistributionCLM`: for a smooth section `f` of `F`, the equation `P u = f`
  has a distributional solution exactly when it has a smooth one.
* `range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top`: every distributional
  section of `F` is the sum of some `P u` and a smooth section.
* `index_extendBundleDistributionCLM`: the index of `P` on distributional sections is twice the
  index of `P` on smooth sections. The factor `2` is `dim_ℝ ℂ`: distributional sections are real
  functionals, while the index on smooth sections counts complex dimensions.
* `map_ker_of_extendBundleDistributionCLM_apply_eq`,
  `index_of_extendBundleDistributionCLM_apply_eq`: a linear map `T : X → Y` between spaces of
  distributional sections of `E` and `F` which is given by the action of `P` has the kernel of `P`
  on smooth sections, if `X` contains the smooth sections, and twice the index of `P` on smooth
  sections, if `Y` contains the smooth sections and `P u ∈ Y` implies `u ∈ X`.

If `M` is compact:

* `finiteDimensional_ker_extendBundleDistributionCLM`,
  `finiteDimensional_quotient_range_extendBundleDistributionCLM`: the kernel and the cokernel of `P`
  on distributional sections are finite-dimensional.
* `mem_range_extendBundleDistributionCLM_iff`: **solvability in distributional sections**. The
  equation `P u = S` has a solution `u ∈ 𝓓'(E)` exactly when `S` vanishes at every dual-density test
  `φ` of `F` with `Pᵗ φ = 0`.
* `finrank_quotient_range_extendBundleDistributionCLM`: the cokernel has the dimension of the
  kernel of `Pᵗ`.
* `isFredholm_of_extendBundleDistributionCLM_apply_eq`: a bounded operator `T : X → Y` between
  Banach spaces of distributional sections of `E` and `F` which is given by the action of `P` is
  Fredholm, if `Y` contains the smooth sections and `P u ∈ Y` implies `u ∈ X`.
* `mem_range_iff_of_extendBundleDistributionCLM_apply_eq`,
  `finrank_quotient_range_of_extendBundleDistributionCLM_apply_eq`: solvability and the dimension of
  the cokernel for such a `T`.

## The argument

A distributional solution of `P u = f` has the singular support of `f`, so it is smooth when `f` is.
For a parametrix `Q` with `P ∘ Q - 1` of order `-∞`, every `S ∈ 𝓓'(F)` is the sum of `P (Q S)` and
the smooth section `S - P (Q S)`. These are the hypotheses of the comparison of kernels, cokernels
and indices in `TauCeti.Algebra.Module.LinearMap.Index`. No density of smooth sections is needed, so
the comparison also applies to spaces in which they are not dense. For the solvability criterion, a
given `S` lies in some Sobolev space `H^{t,2}`, where the criterion is known
(`TauCeti.IsSectionClassicalElliptic.mem_range_besselPotentialSectionPseudodifferentialCLM_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §19.2
  (elliptic operators on a compact manifold without boundary).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the index of an elliptic operator on smooth sections and on Sobolev
  spaces).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest BundleDistribution

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

section SigmaCompact

variable [SigmaCompactSpace M] {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
  [Module ℝ Y] {T : X →ₗ[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}

/-- The action on distributional sections extends the operator on smooth sections. -/
private theorem extendBundleDistributionCLM_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E u) =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F (P.restrictScalars ℝ u) := by
  simpa using extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection hP u

/-- **Distributional solutions of elliptic equations with smooth right side are smooth.** On a
σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator. If `P u` is a smooth section for a distributional section `u` of `E`,
then `u` is a smooth section. -/
theorem exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F f) :
    ∃ v, ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E v = u := by
  rw [← LinearMap.mem_range, mem_range_ofContMDiffSection_iff,
    ← hPe.singularSupport_extendBundleDistributionCLM hP u, ← mem_range_ofContMDiffSection_iff, h]
  exact LinearMap.mem_range_self _ f

/-- **The kernel of an elliptic operator on distributional sections is smooth.** On a σ-compact
manifold of positive dimension, the distributional sections `u` of `E` with `P u = 0`, for an
elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)`, are the smooth solutions of
`P u = 0`. -/
theorem map_ker_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (LinearMap.ker (P.restrictScalars ℝ)).map (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E) =
      LinearMap.ker (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity (extendBundleDistributionCLM_ofContMDiffSection hP)
    ofContMDiffSection_injective
    fun _ _ ↦ hPe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_eq hP

/-- **Solvability with smooth data does not depend on the regularity of the solution.** On a
σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator. A smooth section `f` of `F` is `P u` for a distributional section `u`
of `E` exactly when it is `P u` for a smooth section `u` of `E`. -/
theorem comap_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (LinearMap.range
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap).comap
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) =
      LinearMap.range (P.restrictScalars ℝ) :=
  LinearMap.comap_range_eq_range_of_regularity (extendBundleDistributionCLM_ofContMDiffSection hP)
    ofContMDiffSection_injective
    fun _ _ ↦ hPe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_eq hP

/-- **Elliptic equations are solvable modulo smooth sections.** On a σ-compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. Every
distributional section of `F` is the sum of `P u`, for a distributional section `u` of `E`, and a
smooth section. -/
theorem range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) = ⊤ := by
  obtain ⟨Q, hQ, hPQ, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hPQ
  refine eq_top_iff.2 fun S _ ↦ ?_
  -- `S = P (Q S) - (P ∘ Q - 1) S`, where the second term is smooth.
  rw [← sub_sub_cancel ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
      ((sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM S)) S,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub hQ hP hR]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right (mem_range_ofContMDiffSection_iff.2
      (singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty hR hPQ S)))

/-- **Elliptic equations are solvable modulo any space containing the smooth sections.** On a
σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator, and let `j : Y → 𝓓'(F)` be a linear map whose range contains the smooth
sections of `F`. Every distributional section of `F` is the sum of `P u`, for a distributional
section `u` of `E`, and an element of the range of `j`. -/
theorem range_extendBundleDistributionCLM_sup_range_eq_top
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range j) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range j = ⊤ :=
  top_unique
    ((hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top hP).ge.trans
      (sup_le_sup_left hsmooth _))

/-- **The index of an elliptic operator on distributional sections.** On a σ-compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The
index of its action on distributional sections is twice the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth sections. The factor `2` is `dim_ℝ ℂ`:
distributional sections form a real vector space, while `P.index` counts complex dimensions. If `M`
is compact, these dimensions are finite. -/
theorem index_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap.index =
      2 * P.index := by
  rw [← Nat.cast_two (R := ℤ), ← Complex.finrank_real_complex,
    ← LinearMap.index_restrictScalars ℝ P]
  exact (LinearMap.index_eq_of_regularity (extendBundleDistributionCLM_ofContMDiffSection hP)
    ofContMDiffSection_injective ofContMDiffSection_injective
    (fun _ _ ↦ hPe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_eq hP)
    (hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top hP)).symm

/-- **The kernel of an elliptic operator on a space of distributional sections is smooth.** On a
σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator, and let `T : X → Y` be given by the action of `P`, for injective linear
maps `i : X → 𝓓'(E)` and `j : Y → 𝓓'(F)`. If `X` contains the smooth sections of `E`, through
`k : Γ(E) → X`, then the kernel of `T` consists of the smooth solutions of `P u = 0`. -/
theorem map_ker_of_extendBundleDistributionCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    {k : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℝ] X}
    (hk : ∀ u, i (k u) = ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E u) :
    (LinearMap.ker (P.restrictScalars ℝ)).map k = LinearMap.ker T := by
  ext x
  have hx : x ∈ LinearMap.ker T ↔ i x ∈ LinearMap.ker
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap := by
    simp [hT, map_eq_zero_iff j hj]
  rw [hx, ← hPe.map_ker_extendBundleDistributionCLM hP, Submodule.mem_map, Submodule.mem_map]
  simp only [← hk, hi.eq_iff]

/-- **The index of an elliptic operator on a space of distributional sections.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator, and let `T : X → Y` be given by the action of `P`, for injective linear maps
`i : X → 𝓓'(E)` and `j : Y → 𝓓'(F)`. If `Y` contains the smooth sections of `F`, and every
distributional section `u` with `P u ∈ Y` lies in `X`, then the index of `T` is twice the index of
`P` on smooth sections. The factor `2` is `dim_ℝ ℂ`. -/
theorem index_of_extendBundleDistributionCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range j) :
    T.index = 2 * P.index :=
  (LinearMap.index_eq_of_regularity hT hi hj hreg
    (hPe.range_extendBundleDistributionCLM_sup_range_eq_top hP hsmooth)).trans
    (hPe.index_extendBundleDistributionCLM hP)

end SigmaCompact

variable [CompactSpace M]

/-- **The distributional solutions of `P u = 0` form a finite-dimensional space**, for an elliptic
classical pseudodifferential operator `P` over a compact manifold of positive dimension. -/
theorem finiteDimensional_ker_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (LinearMap.ker
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) := by
  have : FiniteDimensional ℝ (LinearMap.ker (P.restrictScalars ℝ)) :=
    hPe.finiteDimensional_ker_restrictScalars hP
  rw [← hPe.map_ker_extendBundleDistributionCLM hP]
  infer_instance

/-- **Solvability of elliptic equations in distributional sections.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. A
distributional section `S` of `F` is `P u` for a distributional section `u` of `E` exactly when it
vanishes at every dual-density test `φ` of `F` with `Pᵗ φ = 0`, for the density transpose `Pᵗ` of
`P`. These `φ` form a finite-dimensional space
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_densityTranspose_sectionPseudodifferentialCLM`).
-/
theorem mem_range_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F} :
    S ∈ LinearMap.range
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 → S φ = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ φ hφ
    simp [ContinuousLinearMap.extendBundleDistributionCLM_apply, hφ]
  · intro hS
    obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V →L[ℝ] ℝ)
      (V := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
    obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W →L[ℝ] ℝ)
      (V := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
    -- `S` lies in `H^{t,2}` for some `t`, where the criterion is known.
    obtain ⟨t, ht⟩ := B.exists_memBesselPotential (p := 2) (by norm_num) ENNReal.ofNat_ne_top S
    obtain ⟨s, rfl⟩ : ∃ s, t = s - m := ⟨t + m, by ring⟩
    obtain ⟨u, hu⟩ := (mem_range_besselPotentialSectionPseudodifferentialCLM_iff A B hP hPe
      (by norm_num) ENNReal.ofNat_ne_top s (B.ofMemBesselPotential ht)).2 (by simpa using hS)
    refine ⟨A.besselPotentialToDistribution s 2 u, ?_⟩
    simpa using congrArg (B.besselPotentialToDistribution (s - m) 2) hu

/-- The cokernel of `P` on distributional sections is that of its action `L² → H^{-m}`. -/
private theorem finiteDimensional_quotient_range_and_finrank_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) ∧
    Module.finrank ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) =
        Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V →L[ℝ] ℝ)
    (V := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W →L[ℝ] ℝ)
    (V := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hT := hPe.isFredholm_besselPotentialSectionPseudodifferentialCLM A B hP h2 h2' 0
  -- The comparison of cokernels, for the representation of `L²` and `H^{-m}` by distributions.
  let e := LinearMap.cokerEquivOfRegularity (i := A.besselPotentialToDistribution 0 2)
    (j := B.besselPotentialToDistribution (0 - m) 2)
    (fun u ↦ (A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM B hP h2
      h2' u).symm)
    B.besselPotentialToDistribution_injective
    (fun u y h ↦ ⟨A.ofMemBesselPotential
      ((A.memBesselPotential_extendBundleDistributionCLM_iff B hP hPe h2 h2').1
        (h ▸ B.memBesselPotential_besselPotentialToDistribution y)), by simp⟩)
    (hPe.range_extendBundleDistributionCLM_sup_range_eq_top hP (by
      rintro _ ⟨f, rfl⟩
      exact ⟨B.besselPotentialOfContMDiffSection (0 - m) h2 h2' f, by simp⟩))
  have := hT.finite_coker
  exact ⟨e.finiteDimensional, e.finrank_eq.symm.trans
    (hPe.finrank_quotient_range_besselPotentialSectionPseudodifferentialCLM A B hP h2 h2' 0)⟩

/-- **The cokernel of an elliptic operator on distributional sections is finite-dimensional**, over
a compact manifold of positive dimension. -/
theorem finiteDimensional_quotient_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) :=
  (hPe.finiteDimensional_quotient_range_and_finrank_eq hP).1

/-- **The dimension of the cokernel on distributional sections.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The cokernel
of its action on distributional sections has the real dimension of the space of dual-density tests
`φ` of `F` with `Pᵗ φ = 0`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_extendBundleDistributionCLM_iff` are independent. -/
theorem finrank_quotient_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) =
        Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  (hPe.finiteDimensional_quotient_range_and_finrank_eq hP).2

section Comparison

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {T : X →ₗ[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}

/-- **Solvability of elliptic equations in a space of distributional sections.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator, and let `T : X → Y` be given by the action of `P`, for linear maps `i : X → 𝓓'(E)` and
`j : Y → 𝓓'(F)` with `j` injective. If every distributional section `u` with `P u ∈ Y` lies in `X`,
then `S ∈ Y` is in the range of `T` exactly when it vanishes at every dual-density test `φ` of `F`
with `Pᵗ φ = 0`, for the density transpose `Pᵗ` of `P`. -/
theorem mem_range_iff_of_extendBundleDistributionCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hj : Function.Injective j)
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u) {S : Y} :
    S ∈ LinearMap.range T ↔ ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
      (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 → j S φ = 0 := by
  rw [← hPe.mem_range_extendBundleDistributionCLM_iff hP, ← Submodule.mem_comap,
    LinearMap.comap_range_eq_range_of_regularity hT hj hreg]

/-- **The cokernel of an elliptic operator on a space of distributional sections.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator, and let `T : X → Y` be given by the action of `P`, for linear maps `i : X → 𝓓'(E)` and
`j : Y → 𝓓'(F)` with `j` injective. If `Y` contains the smooth sections of `F`, and every
distributional section `u` with `P u ∈ Y` lies in `X`, then the cokernel of `T` has the real
dimension of the space of dual-density tests `φ` of `F` with `Pᵗ φ = 0`. -/
theorem finrank_quotient_range_of_extendBundleDistributionCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hj : Function.Injective j)
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range j) :
    Module.finrank ℝ (Y ⧸ LinearMap.range T) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  (LinearMap.cokerEquivOfRegularity hT hj hreg
    (hPe.range_extendBundleDistributionCLM_sup_range_eq_top hP hsmooth)).finrank_eq.trans
    (hPe.finrank_quotient_range_extendBundleDistributionCLM hP)

end Comparison

/-- **Elliptic operators are Fredholm between spaces adapted to their regularity.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator, and let `i : X → 𝓓'(E)` and `j : Y → 𝓓'(F)` be injective linear maps from Banach spaces to
the distributional sections. Let `T : X → Y` be a bounded operator given by the action of `P`. If
`Y` contains the smooth sections of `F`, and every distributional section `u` with `P u ∈ Y` lies in
`X`, then `T` is Fredholm. Smooth sections need not be dense in `Y`. -/
theorem isFredholm_of_extendBundleDistributionCLM_apply_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {T : X →L[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range j) :
    T.IsFredholm := by
  have := hPe.finiteDimensional_ker_extendBundleDistributionCLM hP
  have := hPe.finiteDimensional_quotient_range_extendBundleDistributionCLM hP
  have hsup := hPe.range_extendBundleDistributionCLM_sup_range_eq_top hP hsmooth
  exact .of_finite_ker_coker T (LinearMap.kerEquivOfRegularity hT hi hj hreg).symm.finiteDimensional
    (LinearMap.cokerEquivOfRegularity hT hj hreg hsup).symm.finiteDimensional

end TauCeti.IsSectionClassicalElliptic
