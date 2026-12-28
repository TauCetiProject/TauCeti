/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth

/-!
# Elliptic operators on spaces of distributional sections

Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`. It acts on *all* distributional sections of `E`
(`TauCeti.BundleDistribution`), through its density transpose `Pᵗ`
(`ContinuousLinearMap.extendBundleDistributionCLM`). This file computes the kernel, the range and
the index of this action `P : 𝓓'(E) → 𝓓'(F)`, and deduces them, together with the Fredholm property,
for the action of `P` between any two spaces of distributional sections that contain the smooth
sections and satisfy elliptic regularity.

## The action on all distributional sections

* A distributional solution `u` of `P u = f` with `f` smooth is smooth
  (`TauCeti.IsSectionClassicalElliptic.exists_ofSection_eq_of_extendBundleDistributionCLM_eq`).
  So the kernel of `P` on distributional sections is its kernel on smooth sections
  (`map_ker_extendBundleDistributionCLM`), and a smooth `f` is `P u` for a distributional `u` only
  if it is `P w` for a smooth `w` (`comap_range_extendBundleDistributionCLM`).
* Every distributional section of `F` is the sum of some `P u` and a smooth section
  (`range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top`): for a parametrix `Q`,
  `f = P (Q f) - (P ∘ Q - 1) f`, and `P ∘ Q - 1` has order `-∞`, so it is smoothing.
* Hence the index of `P` on distributional sections is that on smooth sections, up to the factor
  `2 = dim_ℝ ℂ` as distributional sections form a real vector space
  (`index_extendBundleDistributionCLM`).
* **Solvability.** Over a compact manifold, `P u = f` has a distributional solution `u` exactly when
  `f` vanishes at every dual-density test `φ` of `F` with `Pᵗ φ = 0`
  (`TauCeti.IsSectionClassicalElliptic.mem_range_extendBundleDistributionCLM_iff`). These conditions
  are finitely many and independent, so the cokernel of `P` has the dimension of the kernel of `Pᵗ`
  (`finrank_quotient_range_extendBundleDistributionCLM`).

## Spaces of distributional sections

Let `X` and `Y` be topological vector spaces with injective linear maps `i : X → 𝓓'(E)` and
`j : Y → 𝓓'(F)`, and let `T : X → Y` be a continuous linear map given by `P`, that is,
`j (T x) = P (i x)`. Assume that `Y` contains the smooth sections of `F`, and that `X` and `Y`
satisfy *elliptic regularity*: if `P u` lies in `Y` then `u` lies in `X`. Then the kernel of `T` is
that of `P` on smooth sections and its index is `2 * P.index`. Over a compact manifold its range is
cut out by the kernel of `Pᵗ`, and `T` is a Fredholm operator if `X` and `Y` are Banach spaces
(`TauCeti.IsSectionClassicalElliptic.isFredholm_of_forall_eq_extendBundleDistributionCLM`). No
compactness of inclusions is needed, nor density of the smooth sections in `Y`, which fails for
instance for the Hölder–Zygmund spaces.

For the Bessel-potential spaces `H^{s,p}` this identifies the index with that on smooth sections
(`TauCeti.IsSectionClassicalElliptic.index_besselPotentialSectionPseudodifferentialCLM`).

## The argument

The inclusions `Γ(E) ⊆ X ⊆ 𝓓'(E)` and `Γ(F) ⊆ Y ⊆ 𝓓'(F)` intertwine the actions of `P`, and in the
squares ending in `𝓓'(E) → 𝓓'(F)` elliptic regularity holds. So both `P` on smooth sections and `T`
have the kernel and the cokernel of `P` on distributional sections
(`LinearMap.map_ker_eq_ker_of_regularity`, `LinearMap.cokerEquivOfRegularity`), which are thus
finite-dimensional. The solvability criterion is known on the spaces `H^{s,2}`
(`mem_range_besselPotentialSectionPseudodifferentialCLM_iff`), and over a compact manifold every
distributional section lies in one of them.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  and Theorem 19.2.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §§5–6.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest BundleDistribution

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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

/-! ### The action on all distributional sections -/

section SigmaCompact

variable [SigmaCompactSpace M]

/-- **Distributional solutions of elliptic equations with smooth data are smooth.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator. If the image `P u` of a distributional section `u` of `E` is a smooth section `f` of `F`,
then `u` is a smooth section `w` of `E`, and `P w = f`. -/
theorem exists_ofSection_eq_of_extendBundleDistributionCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ofSection 𝓘(ℝ, CoordinateSpace n) V w = u ∧ P w = f := by
  obtain ⟨w, rfl⟩ := singularSupport_eq_empty_iff_exists_contMDiffSection.1 <| by
    rw [← hPe.singularSupport_extendBundleDistributionCLM hP u, h,
      singularSupport_ofSection_eq_empty f.contMDiff]
  rw [extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection] at h
  exact ⟨w, rfl, ofContMDiffSection_injective (by simpa using h)⟩

/-- The inclusions of the smooth sections intertwine the actions of `P`. -/
private theorem extendBundleDistributionCLM_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E u) =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F (P.restrictScalars ℝ u) := by
  simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection]

/-- Elliptic regularity as the regularity property of the square of inclusions of the smooth
sections. -/
private theorem exists_ofContMDiffSection_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap u =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F f) :
    ∃ w, ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E w = u := by
  obtain ⟨w, hw, -⟩ :=
    hPe.exists_ofSection_eq_of_extendBundleDistributionCLM_eq hP (f := f) (by simpa using h)
  exact ⟨w, by simpa using hw⟩

/-- **The kernel of an elliptic operator on distributional sections is smooth**: it is the kernel of
`P` on smooth sections. -/
theorem map_ker_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (LinearMap.ker (P.restrictScalars ℝ)).map
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) V E) =
      LinearMap.ker (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (extendBundleDistributionCLM_ofContMDiffSection hP) ofContMDiffSection_injective
    (exists_ofContMDiffSection_eq hP hPe)

/-- **Smooth solvability is distributional solvability.** For an elliptic operator `P`, a smooth
section `f` of `F` is `P u` for a distributional section `u` of `E` exactly when it is `P w` for a
smooth section `w` of `E`. -/
theorem comap_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap
        ).comap (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) =
      LinearMap.range (P.restrictScalars ℝ) :=
  LinearMap.comap_range_eq_range_of_regularity
    (extendBundleDistributionCLM_ofContMDiffSection hP) ofContMDiffSection_injective
    (exists_ofContMDiffSection_eq hP hPe)

/-- **Elliptic equations are solvable modulo smooth sections.** For an elliptic operator `P`, every
distributional section of `F` is the sum of the image `P u` of a distributional section `u` of `E`
and a smooth section of `F`. -/
theorem range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) = ⊤ := by
  obtain ⟨Q, hQ, hRs, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hRs
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- `f = P (Q f) - (P ∘ Q - 1) f`, where the second term is smooth.
  obtain ⟨g, hg⟩ := singularSupport_eq_empty_iff_exists_contMDiffSection.1
    (singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty hR hRs f)
  rw [← sub_sub_cancel ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
      ((sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM f)) f,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub hQ hP hR f, hg]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) 
    (Submodule.mem_sup_right ⟨g, ofContMDiffSection_apply g⟩)

/-- **The index of an elliptic operator on distributional sections.** The index over `ℝ` of an
elliptic operator `P` acting on all distributional sections is twice the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` acting on smooth sections. The factor `2` is `dim_ℝ ℂ`:
the distributional sections form a real vector space, while `P.index` counts complex dimensions.
The kernels and cokernels are finite-dimensional when `M` is compact; in general an
infinite-dimensional one contributes `0` to both sides, by the convention of `LinearMap.index`. -/
theorem index_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.index = 2 * P.index := by
  rw [ContinuousLinearMap.index_def, ← Nat.cast_two (R := ℤ), ← Complex.finrank_real_complex,
    ← LinearMap.index_restrictScalars ℝ P]
  exact (LinearMap.index_eq_of_regularity
    (extendBundleDistributionCLM_ofContMDiffSection hP) ofContMDiffSection_injective
    ofContMDiffSection_injective (exists_ofContMDiffSection_eq hP hPe)
    (hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top hP)).symm

/-! ### Spaces of distributional sections: the kernel and the index -/

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [AddCommGroup Y]
  [Module ℝ Y] [TopologicalSpace Y] {T : X →L[ℝ] Y}
  {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}

/-- **The kernel on a space of distributional sections.** Let `T : X → Y` be given by an elliptic
operator `P` on spaces `X`, `Y` of distributional sections. Then `T x = 0` exactly when `x` is a
smooth solution of `P w = 0`. -/
theorem apply_eq_zero_iff_of_forall_eq_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hj : Function.Injective j)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    {x : X} :
    T x = 0 ↔ ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      P w = 0 ∧ ofSection 𝓘(ℝ, CoordinateSpace n) V w = i x := by
  rw [← map_eq_zero_iff j hj, ← hT, ← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker,
    ← hPe.map_ker_extendBundleDistributionCLM hP]
  simp

omit [TopologicalSpace Y] in
/-- The smooth sections and the range span the target, for a space `Y` of distributional sections
that contains the smooth ones. -/
private theorem range_sup_range_eq_top_of_forall_ofSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hsmooth : ∀ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ y, j y = ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range j = ⊤ := by
  refine top_unique ((hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top
    hP).ge.trans (sup_le_sup_left ?_ _))
  rintro _ ⟨f, rfl⟩
  simpa using hsmooth f

/-- **The index on a space of distributional sections.** Let `T : X → Y` be given by an elliptic
operator `P` on spaces `X`, `Y` of distributional sections satisfying elliptic regularity, with `Y`
containing the smooth sections. Then the index of `T` over `ℝ` is twice the index of `P` acting on
smooth sections; in particular it does not depend on `X` and `Y`. -/
theorem index_eq_of_forall_eq_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : ∀ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ y, j y = ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    T.index = 2 * P.index := by
  rw [← hPe.index_extendBundleDistributionCLM hP, ContinuousLinearMap.index_def,
    ContinuousLinearMap.index_def]
  exact LinearMap.index_eq_of_regularity hT hi hj hreg
    (range_sup_range_eq_top_of_forall_ofSection hP hPe hsmooth)

end SigmaCompact

variable [CompactSpace M]

/-- **The kernel of an elliptic operator on distributional sections is finite-dimensional** over a
compact manifold. -/
theorem finiteDimensional_ker_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (LinearMap.ker
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) := by
  have : FiniteDimensional ℝ (LinearMap.ker (P.restrictScalars ℝ)) :=
    hPe.finiteDimensional_ker_restrictScalars hP
  rw [← hPe.map_ker_extendBundleDistributionCLM hP]
  infer_instance

/-- **The cokernel of an elliptic operator on distributional sections is finite-dimensional** over
a compact manifold. -/
theorem finiteDimensional_quotient_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) := by
  have := hPe.finiteDimensional_coker hP
  have : FiniteDimensional ℝ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range (P.restrictScalars ℝ)) :=
    Module.Finite.trans (R := ℝ) ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P)
  exact (LinearMap.cokerEquivOfRegularity (f' := P.restrictScalars ℝ)
    (extendBundleDistributionCLM_ofContMDiffSection hP) ofContMDiffSection_injective
    (exists_ofContMDiffSection_eq hP hPe)
    (hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top hP)
    ).finiteDimensional

/-- **Solvability of elliptic equations in distributional sections.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator with
density transpose `Pᵗ`. A distributional section `f` of `F` is `P u` for some distributional
section `u` of `E` exactly when `f φ = 0` for every dual-density test `φ` of `F` with `Pᵗ φ = 0`.
-/
theorem mem_range_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (f : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F) :
    f ∈ LinearMap.range
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 → f φ = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ φ hφ
    simp [hφ]
  -- `f` lies in `H^{t,2}` for some `t`, where the criterion is known.
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V →L[ℝ] ℝ)
    (V := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W →L[ℝ] ℝ)
    (V := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨t, ht⟩ := B.exists_memSobolev f
  have ht' : B.MemBesselPotential (t + m - m) 2 f := by
    rwa [add_sub_cancel_right, B.memBesselPotential_two_iff_memSobolev]
  obtain ⟨u, hu⟩ := (hPe.mem_range_besselPotentialSectionPseudodifferentialCLM_iff A B hP
    (by norm_num) ENNReal.ofNat_ne_top (t + m) (B.ofMemBesselPotential ht')).2 (by simpa using hf)
  refine ⟨A.besselPotentialToDistribution (t + m) 2 u, ?_⟩
  simpa using congrArg (B.besselPotentialToDistribution (t + m - m) 2) hu

/-! ### The index on the Bessel-potential spaces -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **The index of an elliptic operator on the `H^{s,p}` spaces of distributional sections.** On a
compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, let `A` and `B` be square chart partitions of the
dual-density bundles of `E` and `F`, and let `1 < p < ∞`. For every real `s`, the index over `ℝ` of
`P : H^{s,p}(A) → H^{s - m,p}(B)` is twice the index of `P` acting on smooth sections. -/
theorem index_besselPotentialSectionPseudodifferentialCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index = 2 * P.index := by
  rw [index_besselPotentialSectionPseudodifferentialCLM_eq A B hP hPe (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top hp hp_top s s]
  refine hPe.index_eq_of_forall_eq_extendBundleDistributionCLM hP
    A.besselPotentialToDistribution_injective B.besselPotentialToDistribution_injective
    (fun u ↦ by simp) (fun u y h ↦ ?_) fun f ↦ ?_
  · have hu := (A.memBesselPotential_extendBundleDistributionCLM_iff B hP hPe (by norm_num)
      ENNReal.ofNat_ne_top).1 (h ▸ B.memBesselPotential_besselPotentialToDistribution y)
    exact ⟨A.ofMemBesselPotential hu, A.besselPotentialToDistribution_ofMemBesselPotential hu⟩
  · exact ⟨B.ofMemBesselPotential (B.memBesselPotential_two_iff_memSobolev.2
      (B.memSobolev_ofSection _ f)), B.besselPotentialToDistribution_ofMemBesselPotential _⟩

/-! ### The cokernel -/

/-- **The cokernel of an elliptic operator on distributional sections.** On a compact manifold of
positive dimension, the cokernel of an elliptic operator `P` acting on all distributional sections
has the real dimension of the space of dual-density tests `φ` of `F` with `Pᵗ φ = 0`, for the
density transpose `Pᵗ` of `P`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_extendBundleDistributionCLM_iff` are independent. -/
theorem finrank_quotient_range_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F ⧸ LinearMap.range
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V →L[ℝ] ℝ)
    (V := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W →L[ℝ] ℝ)
    (V := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  -- The index and the kernel are those on `H^{0,2}`, where the index is `dim ker P - dim ker Pᵗ`.
  have h₁ := index_besselPotentialSectionPseudodifferentialCLM_eq_finrank_sub_finrank A B hP hPe
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top 0
  rw [index_besselPotentialSectionPseudodifferentialCLM A B hP hPe,
    ← hPe.index_extendBundleDistributionCLM hP, ContinuousLinearMap.index_def,
    LinearMap.index_eq_finrank_sub] at h₁
  have h₂ : Module.finrank ℝ (LinearMap.ker
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap) =
      Module.finrank ℝ (LinearMap.ker P) := by
    rw [← hPe.map_ker_extendBundleDistributionCLM hP]
    exact (Submodule.equivMapOfInjective _ ofContMDiffSection_injective _).finrank_eq.symm
  omega

/-! ### Spaces of distributional sections: the range and the Fredholm property -/

/-- **Elliptic operators are Fredholm on Banach spaces of distributional sections.** Over a compact
manifold of positive dimension, let the bounded operator `T : X → Y` be given by an elliptic
operator `P` on Banach spaces `X`, `Y` of distributional sections of `E` and `F`. If `Y` contains
the smooth sections of `F`, and every distributional section `u` of `E` with `P u` in `Y` lies in
`X`, then `T` is a Fredholm operator. -/
theorem isFredholm_of_forall_eq_extendBundleDistributionCLM {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : X →L[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : ∀ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ y, j y = ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    T.IsFredholm := by
  have := hPe.finiteDimensional_ker_extendBundleDistributionCLM hP
  have := hPe.finiteDimensional_quotient_range_extendBundleDistributionCLM hP
  exact .of_finite_ker_coker T
    (LinearMap.kerEquivOfRegularity hT hi hj hreg).symm.finiteDimensional
    (LinearMap.cokerEquivOfRegularity hT hj hreg
      (range_sup_range_eq_top_of_forall_ofSection hP hPe hsmooth)).symm.finiteDimensional

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [AddCommGroup Y]
  [Module ℝ Y] [TopologicalSpace Y] {T : X →L[ℝ] Y}
  {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F}

/-- **The range on a space of distributional sections.** Let `T : X → Y` be given by an elliptic
operator `P` over a compact manifold, on spaces `X`, `Y` of distributional sections satisfying
elliptic regularity. Then `y` is in the range of `T` exactly when `y` vanishes at every dual-density
test `φ` of `F` with `Pᵗ φ = 0`. -/
theorem mem_range_iff_of_forall_eq_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hj : Function.Injective j)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u) (y : Y) :
    y ∈ LinearMap.range T.toLinearMap ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 → j y φ = 0 := by
  rw [← LinearMap.comap_range_eq_range_of_regularity hT hj hreg, Submodule.mem_comap,
    hPe.mem_range_extendBundleDistributionCLM_iff hP]

/-- **The cokernel on a space of distributional sections.** Let `T : X → Y` be given by an elliptic
operator `P` over a compact manifold, on spaces `X`, `Y` of distributional sections satisfying
elliptic regularity, with `Y` containing the smooth sections. Then the cokernel of `T` has the real
dimension of the space of dual-density tests `φ` of `F` with `Pᵗ φ = 0`. -/
theorem finrank_quotient_range_of_forall_eq_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hj : Function.Injective j)
    (hT : ∀ x, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM (i x) = j (T x))
    (hreg : ∀ u y, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : ∀ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ y, j y = ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    Module.finrank ℝ (Y ⧸ LinearMap.range T.toLinearMap) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  rw [← hPe.finrank_quotient_range_extendBundleDistributionCLM hP]
  exact (LinearMap.cokerEquivOfRegularity hT hj hreg
    (range_sup_range_eq_top_of_forall_ofSection hP hPe hsmooth)).finrank_eq

end TauCeti.IsSectionClassicalElliptic
