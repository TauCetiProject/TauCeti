/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Wkp
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Solvability of elliptic equations between bundles on `W^{k,p}`

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `E`, `F` smooth
complex vector bundles with finite-dimensional model fibres and finite bundle atlases `A` and `B`,
whose fibres carry real inner products forming smooth Riemannian metrics, preserved by
multiplication by `i`. Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of order `m` (`TauCeti.IsSectionClassicalElliptic`), `Q : Γ(F) → Γ(E)` a formal adjoint of `P` for
`μ` and these inner products (`LinearMap.IsFormalAdjoint`), and `1 < p < ∞`. For natural numbers
`k`, `l` with `l + m = k`, `P` extends to a bounded operator
`P_k = TauCeti.sectionWkpExtension A B P k l : W^{k,p}(E) → W^{l,p}(F)` between the Sobolev spaces
of sections of `TauCeti.SobolevSection`.

This file identifies the range of `P_k`. An element `f` of `W^{l,p}(F)` is `P_k u` for some
`u ∈ W^{k,p}(E)` exactly when its `L²` pairing `⟨v, f⟩ = ∫ ⟪v x, s x⟫ dμ` with every smooth
solution `v` of `Q v = 0` vanishes, `s` a section representing `f`
(`mem_range_sectionWkpExtension_iff_of_isFormalAdjoint`, in the namespace
`TauCeti.IsSectionClassicalElliptic`): the equation `P_k u = f` is solvable exactly when its right
side satisfies the finitely many compatibility conditions given by the kernel of the formal
adjoint. So the range of `P_k` and the image of `ker Q` are **topological complements** in
`W^{l,p}(F)` (`isTopCompl_range_sectionWkpExtension_of_isFormalAdjoint`, in the same namespace),
and the projection of `W^{l,p}(F)` onto `ker Q` along the range of `P_k` (`Submodule.projectionL`)
represents the cokernel of `P_k` by `ker Q`. This is the `W^{k,p}` form of
`mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint` and
`isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint`, in the namespace
`TauCeti.IsSectionClassicalElliptic`, which treat the `L²` Sobolev scale.

## The argument

That the conditions are necessary is integration by parts: on smooth sections
`⟨v, P u⟩ = ⟨Q v, u⟩ = 0`, and both sides are continuous in `u ∈ W^{k,p}(E)`
(`integralInnerL_sectionWkpExtension_eq_zero_of_isFormalAdjoint`, in the namespace
`TauCeti.IsSectionClassicalElliptic`).

For the converse, two facts combine.

* **The range is closed.** On the elements of `W^{k,p}(E)` orthogonal to the smooth kernel of `P`
  the elliptic estimate `‖u‖_{W^{k,p}} ≤ C ‖P_k u‖_{W^{l,p}}` holds without lower-order term
  (`exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`), so `P_k` is antilipschitz on this closed subspace, whose
  image is therefore closed. It is the whole range of `P_k`, since the projection onto the smooth
  kernel along this subspace takes values in the kernel of `P_k`
  (`TauCeti.IsSectionClassicalElliptic.ker_sectionWkpExtension`). This needs no formal adjoint,
  measure or metric (`isClosed_range_sectionWkpExtension`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
* **The orthogonal part of a smooth section is in the range.** Let `π` be the projection of
  `W^{l,p}(F)` onto the smooth kernel of `Q` along its `L²`-orthogonal complement
  (`TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`, applied to
  `Q`, which is elliptic). For a smooth section `g` of `F`, `π g = w` is a smooth solution of
  `Q w = 0` with `g - w` Hermitian-orthogonal to `ker Q`
  (`TauCeti.IsSectionClassicalElliptic.exists_projectionL_ofContMDiffSection_ofLE_eq`), so by
  solvability in smooth sections `g - w = P u` for a smooth `u`
  (`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero`).

The smooth sections are dense in `W^{l,p}(F)` and the range of `P_k` is closed, so `g - π g` lies in
the range of `P_k` for every `g ∈ W^{l,p}(F)`. An `f` satisfying the compatibility conditions is
orthogonal to `ker Q`, so `π f = 0` and `f` lies in the range.

## Main results

* `isClosed_range_sectionWkpExtension`, in the namespace `TauCeti.IsSectionClassicalElliptic`: the
  range of `P_k` is closed, for every elliptic `P`, with no measure or metric assumed.
* `integralInnerL_sectionWkpExtension_eq_zero_of_isFormalAdjoint`, in the same namespace: the
  range of `P_k` is orthogonal to the smooth kernel of the formal adjoint.
* `mem_range_sectionWkpExtension_iff_of_isFormalAdjoint`, in the same namespace: solvability of
  `P_k u = f` on `W^{k,p}`.
* `isTopCompl_range_sectionWkpExtension_of_isFormalAdjoint`, in the same namespace: the range of
  `P_k` and the smooth kernel of the formal adjoint are topological complements in `W^{l,p}(F)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the range of an elliptic operator on a compact manifold and the kernel of its adjoint).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` estimates for elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

/-! ### The closed range -/

section Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContinuousRiemannianBundle V E] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

include hμ hE

/-- The range of `P_k` is closed, given a measure and a fibre metric on `E`: it is the image of
the elements orthogonal to the smooth kernel of `P`, on which the elliptic estimate holds without
lower-order term. -/
private theorem isClosed_range_sectionWkpExtension_of_metric
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    IsClosed ((sectionWkpExtension (p := p) A B P k l).range :
      Set (SobolevSection B volume p l)) := by
  have hT := isTopCompl_map_ker_ofContMDiffSection_comp_ofLE (A := A) (μ := volume) (p := p)
    (k := k) hμ.isPositiveDensityMeasure hP hPe
  obtain ⟨C, hC⟩ :=
    exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero A B hμ hE hP hPe hp hp_top
      hkl
  -- The elements `N` of `W^{k,p}(E)` orthogonal to the smooth kernel form a closed subspace.
  set N := ⨅ v : (LinearMap.ker P).restrictScalars ℝ,
    (SobolevSection.integralInnerL A volume p k hμ.isPositiveDensityMeasure
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)).ker
  have : CompleteSpace N := hT.isClosed'.completeSpace_coe
  -- `P_k` is antilipschitz on `N`.
  set L : N → SobolevSection B volume p l := fun u ↦ sectionWkpExtension A B P k l u
  have hL : AntilipschitzWith C.toNNReal L := by
    refine AntilipschitzWith.of_le_mul_dist fun u w ↦ ?_
    have hmem := N.sub_mem u.property w.property
    have hu := hC ((u : SobolevSection A volume p k) - w) fun v hv ↦
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hmem ⟨v, hv⟩)
    rw [map_sub] at hu
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hu.trans (by gcongr; exact Real.le_coe_toNNReal C)
  -- Its image is the range of `P_k`, since the projection onto the kernel along `N` takes values
  -- in the kernel of `P_k`.
  have hrange : Set.range L =
      ((sectionWkpExtension (p := p) A B P k l).range : Set (SobolevSection B volume p l)) := by
    refine subset_antisymm (Set.range_subset_iff.2 fun u ↦ ⟨u, rfl⟩) ?_
    rintro _ ⟨u, rfl⟩
    have hker : sectionWkpExtension A B P k l (Submodule.projectionL _ _ hT u) = 0 := by
      simpa using
        (ker_sectionWkpExtension A B hP hPe hp hp_top hkl).ge (Submodule.projectionL_apply_mem hT u)
    -- `u - π u` is the projection of `u` onto `N`.
    have hN : u - Submodule.projectionL _ _ hT u ∈ N := by
      have h := Submodule.projectionL_apply_mem hT.symm u
      rwa [eq_sub_iff_add_eq'.2 (Submodule.projectionL_add_projectionL_eq_self hT u)] at h
    exact ⟨⟨_, hN⟩, by simp only [L, map_sub, hker, sub_zero, ContinuousLinearMap.coe_coe]⟩
  rw [← hrange]
  exact hL.isClosed_range
    ((sectionWkpExtension A B P k l).uniformContinuous.comp uniformContinuous_subtypeVal)

end Metric

section NoMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The range of `P_k` is closed.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`, and let `1 < p < ∞`. For natural numbers `k`,
`l` with `l + m = k`, the range of the extension `P_k : W^{k,p}(E) → W^{l,p}(F)` of `P`
(`TauCeti.sectionWkpExtension`) is closed: it is the image of the elements orthogonal to the smooth
kernel of `P`, on which the elliptic estimate holds without lower-order term. No measure on `M` or
metric on `E` is assumed: the proof chooses a finite measure with a smooth positive density and a
smooth Hermitian metric on `E`. -/
theorem isClosed_range_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    IsClosed ((sectionWkpExtension (p := p) A B P k l).range :
      Set (SobolevSection B volume p l)) := by
  have := A.compactSpace
  -- A finite measure with a smooth positive density.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  -- A smooth real fibre metric on `E` invariant under multiplication by `i`, the real part of a
  -- smooth Hermitian metric.
  let : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E
  let : ∀ x, ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ V E
  obtain ⟨g, hE⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  exact isClosed_range_sectionWkpExtension_of_metric A B hμ hE hP hPe hp hp_top hkl

end NoMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContinuousRiemannianBundle W F] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- **The range of `P_k` is orthogonal to the kernel of the formal adjoint.** On a compact manifold
with a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` with a formal adjoint `Q` for `μ`, and let `1 < p < ∞`.
For natural numbers `k`, `l` with `l + m ≤ k` and every smooth solution `v` of `Q v = 0`, the `L²`
pairing of `v` with `P_k u` vanishes for every `u ∈ W^{k,p}(E)`, where
`P_k : W^{k,p}(E) → W^{l,p}(F)` is the extension of `P` (`TauCeti.sectionWkpExtension`). -/
theorem integralInnerL_sectionWkpExtension_eq_zero_of_isFormalAdjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m ≤ k)
    {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hv : Q v = 0) (u : SobolevSection A volume p k) :
    SobolevSection.integralInnerL B volume p l hμ.isPositiveDensityMeasure v
      (sectionWkpExtension A B P k l u) = 0 := by
  have := A.compactSpace
  refine (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top).induction_on
    u (isClosed_eq (by fun_prop) continuous_const) fun u ↦ ?_
  -- On a smooth section `u`, `⟨v, P u⟩ = ⟨Q v, u⟩ = 0`.
  have h := hPQ.integral_inner_eq (s := u) (t := v) (.inl u.isClosed_tsupport.isCompact)
  simp only [LinearMap.coe_restrictScalars, hv, ContMDiffSection.coe_zero, Pi.zero_apply,
    inner_zero_right, integral_zero] at h
  rw [LinearMap.comp_apply, sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl,
    SobolevSection.integralInnerL_ofContMDiffSection, ContMDiffSection.coe_ofLE]
  simpa [real_inner_comm] using h

include hμ

omit [IsContinuousRiemannianBundle W F] in
/-- The formal adjoint `Q` of an elliptic classical pseudodifferential operator `P` of order `m` is
an elliptic classical pseudodifferential operator of order `m`. -/
private theorem mem_and_isSectionClassicalElliptic_of_isFormalAdjoint [CompactSpace M]
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q :=
  ⟨mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ,
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe⟩

/-- **Solvability on `W^{k,p}`.** On a compact manifold with a finite measure `μ` having a smooth
positive density, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m` with a formal adjoint `Q` for `μ` and fibre inner products invariant under multiplication
by `i`, and let `1 < p < ∞`. For natural numbers `k`, `l` with `l + m = k`, an element `f` of
`W^{l,p}(F)` is `P_k u` for some `u ∈ W^{k,p}(E)`, where `P_k` is the extension of `P`
(`TauCeti.sectionWkpExtension`), exactly when `∫ ⟪v x, s x⟫ dμ = 0` for every smooth solution `v`
of `Q v = 0`, where `s` represents `f`. -/
theorem mem_range_sectionWkpExtension_iff_of_isFormalAdjoint
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) (f : SobolevSection B volume p l) :
    f ∈ (sectionWkpExtension A B P k l).range ↔
      ∀ v, Q v = 0 →
        SobolevSection.integralInnerL B volume p l hμ.isPositiveDensityMeasure v f = 0 := by
  refine ⟨fun ⟨u, hu⟩ v hv ↦ hu ▸
    integralInnerL_sectionWkpExtension_eq_zero_of_isFormalAdjoint A B hμ hP hPQ hp hp_top hkl.le hv
      u, fun hf ↦ ?_⟩
  have := A.compactSpace
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  -- The projection `π` of `W^{l,p}(F)` onto the smooth kernel of `Q` along its orthogonal
  -- complement.
  have hT := isTopCompl_map_ker_ofContMDiffSection_comp_ofLE (A := B) (μ := volume) (p := p)
    (k := l) hμ.isPositiveDensityMeasure hQ hQe
  -- `g - π g` lies in the range of `P_k` for every `g`: by density and closedness of the range, it
  -- suffices to take `g` smooth, and then `g - π g` is the class of a smooth section orthogonal to
  -- `ker Q`, which lies in the range of `P` by solvability in smooth sections.
  have hsub (g : SobolevSection B volume p l) :
      g - Submodule.projectionL _ _ hT g ∈ (sectionWkpExtension A B P k l).range := by
    refine (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE B volume p l hp_top).induction_on
      g ((isClosed_range_sectionWkpExtension A B hP hPe hp hp_top hkl).preimage
        (by fun_prop)) fun g ↦ ?_
    obtain ⟨w, -, horth, hproj⟩ :=
      exists_projectionL_ofContMDiffSection_ofLE_eq hμ.isPositiveDensityMeasure hQ hQe hF g
        (A := B) (μ := volume) (p := p) (k := l)
    obtain ⟨u, hu⟩ :=
      (exists_eq_iff_forall_integral_complexInnerSection_eq_zero hμ hE hF hP hPe hPQ (g - w)).2
        fun v hv ↦ horth v hv
    refine ⟨SobolevSection.ofContMDiffSection A volume p k
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u), ?_⟩
    rw [ContinuousLinearMap.coe_coe, sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl.le,
      hu, LinearMap.comp_apply, hproj, map_sub, map_sub]
  -- `f` is orthogonal to `ker Q`, so `π f = 0`.
  have hπ : Submodule.projectionL _ _ hT f = 0 :=
    (Submodule.projectionL_apply_eq_zero_iff hT).2
      (Submodule.mem_iInf _ |>.2 fun v ↦ hf v v.property)
  simpa [hπ] using hsub f

/-- **The range of `P_k` and the kernel of the formal adjoint.** On a compact manifold with a
finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` with a formal adjoint `Q` for `μ` and fibre
inner products invariant under multiplication by `i`, and let `1 < p < ∞`. For natural numbers
`k`, `l` with `l + m = k`, the range of the extension `P_k : W^{k,p}(E) → W^{l,p}(F)` of `P`
(`TauCeti.sectionWkpExtension`) and the image of the space of smooth solutions of `Q v = 0` are
topological complements in `W^{l,p}(F)`. So the cokernel of `P_k` is represented by `ker Q`, and
there is a continuous projection of `W^{l,p}(F)` onto `ker Q` along the range of `P_k`
(`Submodule.projectionL`). -/
theorem isTopCompl_range_sectionWkpExtension_of_isFormalAdjoint
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    ((sectionWkpExtension A B P k l).range).IsTopCompl
      (((LinearMap.ker Q).restrictScalars ℝ).map
        ((SobolevSection.ofContMDiffSection B volume p l).comp
          (ContMDiffSection.ofLE ENat.LEInfty.out))) := by
  have := A.compactSpace
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  -- The range is the `L²`-orthogonal complement of `ker Q`.
  have hrange : (sectionWkpExtension A B P k l).range =
      ⨅ v : (LinearMap.ker Q).restrictScalars ℝ,
        (SobolevSection.integralInnerL B volume p l hμ.isPositiveDensityMeasure
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)).ker := by
    ext f
    rw [mem_range_sectionWkpExtension_iff_of_isFormalAdjoint A B hμ hE hF hP hPe hPQ hp hp_top hkl]
    simp [Submodule.mem_iInf]
  rw [hrange]
  exact (isTopCompl_map_ker_ofContMDiffSection_comp_ofLE hμ.isPositiveDensityMeasure hQ hQe).symm

end TauCeti.IsSectionClassicalElliptic
