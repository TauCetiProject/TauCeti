/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection.Holder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization

/-!
# Solvability of elliptic equations between bundles on the Hölder spaces

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, `μ` a finite measure on `M` with a smooth
positive density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `E`, `F`
smooth complex vector bundles with finite-dimensional model fibres and finite bundle atlases `A` and
`B`, whose fibres carry real inner products forming smooth Riemannian metrics, preserved by
multiplication by `i`. Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of real order `m` (`TauCeti.IsSectionClassicalElliptic`) and `Q : Γ(F) → Γ(E)` a formal adjoint of
`P` for `μ` and these inner products (`LinearMap.IsFormalAdjoint`). For exponents `0 < α, α' < 1`
and natural numbers `a`, `b` with `b + α' + m = a + α`, `P` acts as a bounded operator
`P : C^{a,α}(E) → C^{b,α'}(F)` (`TauCeti.holderSectionPseudodifferentialCLM`).

This file solves `P u = f` in these spaces. For `f ∈ C^{b,α'}(F)` there is a solution
`u ∈ C^{a,α}(E)` exactly when `∫ ⟪v, f⟫ dμ = 0` for every smooth solution `v` of `Q v = 0`, finitely
many linear conditions on `f`. There is then exactly one solution `L²`-orthogonal to the kernel of
`P`, and it satisfies `‖u‖_{C^{a,α}} ≤ C ‖f‖_{C^{b,α'}}` for a constant `C` that does not depend on
`f`, by the estimate of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection.Holder`. The
range of `P` and the smooth kernel of `Q` are topological complements in `C^{b,α'}(F)`, so `ker Q`
represents the cokernel of `P`. This is the Hölder form of the results of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel.SobolevSection` on
`W^{k,p}`.

## The argument

The conditions are necessary by integration by parts, `⟨v, P w⟩ = ⟨Q v, w⟩` for `w ∈ C^{a,α}(E)`
(`TauCeti.integralInnerL_holderSectionPseudodifferentialCLM_of_isFormalAdjoint`). The smooth
sections, for which this is the definition of a formal adjoint, are not dense in `C^{a,α}(E)`. But
`w` is a limit of smooth sections in `C^{a,β}(E)` for every `β < α`
(`TauCeti.HolderSection.inclusionL_mem_littleHolder`), and lowering `α` and `α'` by the same amount
keeps `P` bounded, so the identity follows by continuity at the smaller exponents.

Conversely, every `f ∈ C^{b,α'}(F)` is `P w + g` for some `w ∈ C^{a,α}(E)` and some smooth section
`g` (`range_holderSectionPseudodifferentialCLM_sup_smoothSections_eq_top`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). If `f` is orthogonal to `ker Q` then so is `g`, and `g = P u`
for a smooth `u` by solvability in smooth sections
(`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero`).

## Main results

* `TauCeti.integralInnerL_holderSectionPseudodifferentialCLM_of_isFormalAdjoint`: integration by
  parts on the Hölder spaces.
* `mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: solvability of `P u = f` on the Hölder spaces.
* `isTopCompl_range_holderSectionPseudodifferentialCLM_of_isFormalAdjoint`, in the same namespace:
  the range of `P` and the smooth kernel of the formal adjoint are topological complements.
* `existsUnique_holderSectionPseudodifferentialCLM_eq_of_isFormalAdjoint`, in the same namespace:
  existence and uniqueness of the solution orthogonal to the kernel.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the range of an elliptic operator on a compact manifold and the kernel of its adjoint).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) (the Hölder estimates from the parametrix).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace TauCeti

open HolderSection

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {a b : ℕ} {α α' : ℝ≥0}

/-- **Integration by parts on the Hölder spaces.** On a compact manifold with a positive continuous
density measure `μ`, let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`
with a formal adjoint `Q` for `μ` and continuous fibre metrics, and let `b + α' + m ≤ a + α` for
exponents `0 < α, α' < 1`. Then `∫ ⟪v, P w⟫ dμ = ∫ ⟪Q v, w⟫ dμ` for every smooth section `v` of `F`
and every `w ∈ C^{a,α}(E)`. -/
theorem integralInnerL_holderSectionPseudodifferentialCLM_of_isFormalAdjoint
    [IsContinuousRiemannianBundle V E] [IsContinuousRiemannianBundle W F]
    (hμ : IsPositiveDensityMeasure 𝓘(ℝ, CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (w : HolderSection A a α) :
    integralInnerL B b α' hμ v (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm
      w) = integralInnerL A a α hμ (Q v) w := by
  have := A.compactSpace
  -- Lower both exponents by the same `ε > 0`.
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hα0 hα0')
  obtain ⟨hεα, hεα'⟩ := lt_min_iff.1 hε
  have hβ0 : 0 < α - ε := tsub_pos_of_lt hεα
  have hβ0' : 0 < α' - ε := tsub_pos_of_lt hεα'
  have hβα : α - ε < α := tsub_lt_self hα0 hε0
  have hβ1 := hβα.trans hα1
  have hβ1' := tsub_le_self.trans_lt hα1' (a := α' - ε)
  have hm' : (b : ℝ) + (α' - ε : ℝ≥0) + m ≤ a + (α - ε : ℝ≥0) := by
    rw [NNReal.coe_sub hεα.le, NNReal.coe_sub hεα'.le]
    linarith
  -- At the smaller exponents the identity holds on smooth sections, hence on their closure.
  have key : Set.EqOn (integralInnerL B b (α' - ε) hμ v ∘L
      holderSectionPseudodifferentialCLM hP A B a b hβ0 hβ1 hβ0' hβ1' hm')
        (integralInnerL A a (α - ε) hμ (Q v)) (littleHolder A a (α - ε)) := by
    rw [coe_littleHolder]
    refine Set.EqOn.closure (fun u hu ↦ ?_) (map_continuous _) (map_continuous _)
    obtain ⟨u, rfl⟩ := (range_ofContMDiffSection hβ1.le).ge hu
    have h := hPQ.integral_inner_eq (s := u) (t := v) (.inl u.isClosed_tsupport.isCompact)
    simp only [LinearMap.coe_restrictScalars] at h
    simpa [holderSectionPseudodifferentialCLM_ofContMDiffSection, real_inner_comm] using h
  -- The section of `P w` is the same at both pairs of exponents.
  have h := key (inclusionL_mem_littleHolder hβα hβ1 w)
  rwa [ContinuousLinearMap.comp_apply, integralInnerL_apply, integralInnerL_apply,
    toSection_inclusionL, toSection_holderSectionPseudodifferentialCLM_congr hP hP A A B B hβ0 hβ1
      hβ0' hβ1' hm' hα0 hα1 hα0' hα1' hm (toSection_inclusionL _ w), ← integralInnerL_apply hμ,
    ← integralInnerL_apply hμ] at h

namespace IsSectionClassicalElliptic

variable [IsFiniteMeasure μ] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContinuousRiemannianBundle W F] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
  (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α)

include hE hF hPe hPQ

/-- **Solvability on the Hölder spaces.** On a compact manifold with a finite measure `μ` having a
smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of order `m` with a formal adjoint `Q` for `μ` and fibre inner products invariant under
multiplication by `i`, and let `b + α' + m = a + α` for exponents `0 < α, α' < 1`. An element `f` of
`C^{b,α'}(F)` is `P u` for some `u ∈ C^{a,α}(E)` exactly when `∫ ⟪v, f⟫ dμ = 0` for every smooth
solution `v` of `Q v = 0`. -/
theorem mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint
    (f : HolderSection B b α') :
    f ∈ (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).range ↔
      ∀ v, Q v = 0 → integralInnerL B b α' hμ.isPositiveDensityMeasure v f = 0 := by
  have := A.compactSpace
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  -- The range is orthogonal to `ker Q`.
  have hrange (w : HolderSection A a α) (v) (hv : Q v = 0) :
      integralInnerL B b α' hμ.isPositiveDensityMeasure v
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le w) = 0 := by
    rw [integralInnerL_holderSectionPseudodifferentialCLM_of_isFormalAdjoint A B
      hμ.isPositiveDensityMeasure hP hPQ, hv, map_zero, zero_apply]
  refine ⟨fun ⟨w, hw⟩ v hv ↦ hw ▸ hrange w v hv, fun hf ↦ ?_⟩
  -- Write `f = P w + g` with `g` smooth; then `g` is orthogonal to `ker Q`.
  obtain ⟨_, ⟨w, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.1
    ((hPe.range_holderSectionPseudodifferentialCLM_sup_smoothSections_eq_top A B hP hα0 hα1 hα0'
      hα1' hm).ge (Submodule.mem_top (x := f)))
  obtain ⟨g, rfl⟩ := (range_ofContMDiffSection hα1'.le).ge hg
  have hg0 : ∀ v ∈ LinearMap.ker Q, ∫ x, ⟪v x, g x⟫ ∂μ = 0 := fun v hv ↦ by
    simpa [hrange w v hv, -integralInnerL_apply, integralInnerL_apply _ v (ofContMDiffSection B _ _
      g)] using hf v hv
  -- So `g = P u` for a smooth section `u`.
  obtain ⟨u, rfl⟩ :=
    (hPe.exists_eq_iff_forall_integral_complexInnerSection_eq_zero hμ hE hF hP hPQ g).2
      ((ContMDiffSection.forall_integral_complexInnerSection_eq_zero_iff hF _
        g.isClosed_tsupport.isCompact).2 hg0)
  rw [← holderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm.le]
  exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

include hμ in
/-- **The range of an elliptic operator on the Hölder spaces and the kernel of the formal adjoint.**
In the setting of `mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, the range
of `P : C^{a,α}(E) → C^{b,α'}(F)` and the image of the space of smooth solutions of `Q v = 0` are
topological complements in `C^{b,α'}(F)`. So `ker Q` represents the cokernel of `P`, and there is a
continuous projection of `C^{b,α'}(F)` onto `ker Q` along the range of `P`
(`Submodule.projectionL`). -/
theorem isTopCompl_range_holderSectionPseudodifferentialCLM_of_isFormalAdjoint :
    (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).range.IsTopCompl
      (((LinearMap.ker Q).restrictScalars ℝ).map
        (ofContMDiffSection B (k := b) (by simp) hα1'.le)) := by
  have := A.compactSpace
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  have := hQe.finiteDimensional_ker_restrictScalars hQ
  -- The range is the `L²`-orthogonal complement of `ker Q`.
  have hrange : (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).range =
      ⨅ v : (LinearMap.ker Q).restrictScalars ℝ,
        (integralInnerL B b α' hμ.isPositiveDensityMeasure
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)).ker := by
    ext f
    rw [mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint A B hμ hE hF hP hPe hPQ
      hα0 hα1 hα0' hα1' hm]
    simp [Submodule.mem_iInf, -integralInnerL_apply]
  rw [hrange]
  exact (isTopCompl_map_ofContMDiffSection hμ.isPositiveDensityMeasure (by simp) hα1'.le
    ((LinearMap.ker Q).restrictScalars ℝ)).symm

/-- **The solution orthogonal to the kernel.** In the setting of
`mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, let `f ∈ C^{b,α'}(F)` satisfy
`∫ ⟪v, f⟫ dμ = 0` for every smooth solution `v` of `Q v = 0`. The equation `P u = f` has exactly one
solution `u ∈ C^{a,α}(E)` with `∫ ⟪v, u⟫ dμ = 0` for every smooth solution `v` of `P v = 0`. Its
norm is at most `C ‖f‖`, with `C` independent of `f`, by
`exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_of_integralInnerL_eq_zero`. -/
theorem existsUnique_holderSectionPseudodifferentialCLM_eq_of_isFormalAdjoint
    [IsContinuousRiemannianBundle V E] {f : HolderSection B b α'}
    (hf : ∀ v, Q v = 0 → integralInnerL B b α' hμ.isPositiveDensityMeasure v f = 0) :
    ∃! u : HolderSection A a α,
      holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le u = f ∧
        ∀ v, P v = 0 → integralInnerL A a α hμ.isPositiveDensityMeasure v u = 0 := by
  have hc := (hPe.isTopCompl_ker_holderSectionPseudodifferentialCLM A B hμ.isPositiveDensityMeasure
    hP hα0 hα1 hα0' hα1' hm.le).isCompl
  obtain ⟨u₀, hu₀⟩ := (mem_range_holderSectionPseudodifferentialCLM_iff_of_isFormalAdjoint A B hμ
    hE hF hP hPe hPQ hα0 hα1 hα0' hα1' hm f).2 hf
  -- Remove from a solution `u₀` its component `k` in the kernel.
  obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := u₀)))
  rw [ContinuousLinearMap.coe_coe, map_add, ← ContinuousLinearMap.coe_coe, LinearMap.mem_ker.1 hk,
    zero_add, ContinuousLinearMap.coe_coe] at hu₀
  refine ⟨u, ⟨hu₀, fun v hv ↦ (Submodule.mem_iInf _).1 hu ⟨v, hv⟩⟩, fun u' ⟨hu'f, hu'⟩ ↦ ?_⟩
  -- The difference of two such solutions lies in the kernel and in its complement.
  refine sub_eq_zero.1 (Submodule.disjoint_def.1 hc.disjoint (u' - u) ?_
    (Submodule.sub_mem _ ((Submodule.mem_iInf _).2 fun v ↦ hu' v v.property) hu))
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hu'f, hu₀, sub_self]

end IsSectionClassicalElliptic

end TauCeti
