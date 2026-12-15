/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.KernelProjection
import TauCeti.Algebra.Module.LinearMap.ArrowCongr
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Transpose
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.IntegralInner

/-!
# Solvability of elliptic equations on the `H^{s,p}` scale

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with finite-dimensional model fibres whose
fibres carry real inner products forming smooth Riemannian metrics, preserved by multiplication
by `i`. Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`) with a formal adjoint `Q : Γ(F) → Γ(E)` for `μ` and these
metrics (`LinearMap.IsFormalAdjoint`). For square chart partitions `A` of `F` and `B` of `E` and
`1 < p < ∞`, the transpose `T ↦ T ∘ P` is a Fredholm operator from the Bessel-potential space
`H^{s,p}(A)` to `H^{s - m,p}(B)`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialDualCLM`),
and it extends `Q`: it sends the `L²` pairing with a smooth section `h` of `F` to the `L²` pairing
with `Q h` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_integralInnerL`).

This file identifies its range. An element `S` of `H^{s - m,p}(B)` is `T ∘ P` for some
`T ∈ H^{s,p}(A)` exactly when `S(v) = 0` for every smooth solution `v` of `P v = 0`
(`mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff` in the namespace
`TauCeti.IsSectionClassicalElliptic`):
the equation `T ∘ P = S` is solvable exactly when its right side satisfies the finitely many
compatibility conditions given by the kernel of `P`, the formal adjoint of `Q`. The range is the
common kernel of these conditions
(`range_besselPotentialSectionPseudodifferentialDualCLM_eq_iInf_ker` in the same namespace), so the
cokernel has the real dimension of the kernel of `P`
(`finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM`), and the index is
`dim ker Q - dim ker P`
(`index_besselPotentialSectionPseudodifferentialDualCLM_eq_finrank_sub_finrank`). This is the `Lᵖ`
form of
`TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint`,
which treats the extension of an elliptic operator to the `L²` Sobolev scale.

The same holds for the action of `P` itself on distributional sections, with no metric and no
measure. For square chart partitions `A` and `B` of the dual-density bundles of `E` and `F`, an
elliptic `P` acts as a Fredholm operator from `H^{s,p}(A)` to `H^{s - m,p}(B)`
(`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialCLM`). An element `S` of
`H^{s - m,p}(B)` is `P u` for some `u ∈ H^{s,p}(A)` exactly when the distributional section it
represents vanishes at every dual-density test `φ` of `F` with `Pᵗ φ = 0`, for the density
transpose `Pᵗ` of `P` (`mem_range_besselPotentialSectionPseudodifferentialCLM_iff` in the
namespace `TauCeti.IsSectionClassicalElliptic`). These conditions are finitely many
(`finiteDimensional_ker_densityTranspose_sectionPseudodifferentialCLM` in the same namespace), the
cokernel has the dimension of the kernel of `Pᵗ`
(`finrank_quotient_range_besselPotentialSectionPseudodifferentialCLM`), and the index is
`dim ker P - dim ker Pᵗ`
(`index_besselPotentialSectionPseudodifferentialCLM_eq_finrank_sub_finrank`), so it is determined
by smooth sections and tests alone.

## The argument

That the conditions are necessary is the definition of the transpose: `(T ∘ P)(v) = T(P v) = 0`.
For the converse, apply the kernel projection to the transpose of `Q`, an elliptic operator of
order `m` with formal adjoint `P`
(`isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM` in the namespace
`TauCeti.IsSectionClassicalElliptic`):
the elements of `H^{s - m,p}(B)` satisfying the conditions are a topological complement `N` of the
`L²` pairings with the smooth solutions of `P v = 0`. The `L²` pairings with smooth sections are
dense in `H^{s - m,p}(B)`
(`TauCeti.SquareChartPartition.dense_setOf_besselPotentialToDistribution_eq_integralInnerL`), and
the continuous projection onto `N` along those pairings keeps them `L²` pairings with smooth
sections. Such a pairing with `g`, satisfying the conditions, is in the range: on smooth sections
`Γ(E) = Q Γ(F) ⊕ ker P`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`), and the conditions
make the component of `g` in `ker P` vanish, so `g = Q h`; the `L²` pairing with `h` lies in
`H^{s,p}(A)` by elliptic regularity
(`TauCeti.SquareChartPartition.memBesselPotential_sectionPseudodifferentialDualCLM_iff`), since its
transpose by `P`, the pairing with `g`, lies in `H^{s - m,p}(B)`. So the projection maps a dense
set into the range, which is closed, and it fixes every element of `N`.

For the action on distributional sections, choose smooth fibre metrics on `E` and `F` invariant
under multiplication by `i` and a Riemannian metric on `M`, with Riemannian density `ρ` and volume
`dV`, and let `Q` be the formal adjoint of `P` for these choices. Reading a distributional section
`u` as the functional `t ↦ u (⟪t, ·⟫ ρ)` on tests (`TauCeti.dualDensityEquiv`,
`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`) identifies the `H^{s,p}` spaces of
distributional sections with those of functionals on tests, and turns the action of `P` into the
transpose `T ↦ T ∘ Q`
(`extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint` in the
namespace `TauCeti.BundleTest`). Its range, cokernel and index are given above for `Q`, whose
formal adjoint is `P`. Finally `w ↦ ⟪w, ·⟫ ρ` maps the smooth solutions of `Q w = 0` onto the
dual-density tests killed by `Pᵗ`, because `Pᵗ (⟪w, ·⟫ ρ) = ⟪Q w, ·⟫ ρ`
(`TauCeti.BundleTest.densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint`).

## Main results

* `mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: solvability of `T ∘ P = S` on the `H^{s,p}` scale.
* `range_besselPotentialSectionPseudodifferentialDualCLM_eq_iInf_ker`, in the same namespace: the
  range is the common kernel of the pairings with the smooth kernel of `P`.
* `finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM`,
  `index_besselPotentialSectionPseudodifferentialDualCLM_eq_finrank_sub_finrank`, in the same
  namespace: the cokernel has the dimension of `ker P`, and the index is `dim ker Q - dim ker P`.
* `mem_range_besselPotentialSectionPseudodifferentialCLM_iff`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: solvability of `P u = S` for distributional sections.
* `finiteDimensional_ker_densityTranspose_sectionPseudodifferentialCLM`,
  `finrank_quotient_range_besselPotentialSectionPseudodifferentialCLM`,
  `index_besselPotentialSectionPseudodifferentialCLM_eq_finrank_sub_finrank`, in the same
  namespace: the kernel of `Pᵗ` is finite-dimensional, the cokernel has its dimension, and the
  index is `dim ker P - dim ker Pᵗ`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the range of an elliptic operator on a compact manifold and the kernel of its adjoint).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` estimates for elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

namespace IsSectionClassicalElliptic

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {κ : Type*} [Fintype κ] (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (hp : 1 < p)
  (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ)

include hμ hE hF hP hPe hPQ in
/-- The formal adjoint `Q` of `P` is an elliptic classical pseudodifferential operator of order
`m`. -/
private theorem mem_and_isSectionClassicalElliptic_of_isFormalAdjoint :
    Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q :=
  ⟨mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ,
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe⟩

include hμ hE hF hPe hPQ in
/-- An element of `H^{s - m,p}(B)` representing the `L²` pairing with a smooth section `g` and
annihilating the smooth kernel of `P` is the transpose by `P` of an element of `H^{s,p}(A)`. -/
private theorem mem_range_of_eq_integralInnerL {u : B.besselPotentialSpace (s - m) p}
    {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : B.besselPotentialToDistribution (s - m) p u = BundleTest.integralInnerL μ g)
    (hcond : ∀ v, P v = 0 → B.besselPotentialPairing (s - m) p v u = 0) :
    u ∈ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  -- `g = Q h + v` with `P v = 0`, and the conditions force `v = 0`.
  obtain ⟨_, ⟨h, rfl⟩, v, hv, hgv⟩ := Submodule.mem_sup.1
    ((isCompl_range_ker_of_isFormalAdjoint hμ hF hE hQ hQe hPQ.symm).sup_eq_top ▸
      Submodule.mem_top (x := g))
  have hv0 : v = 0 := by
    have hvc : IsCompact v.tsupport := (ContMDiffSection.isClosed_tsupport v).isCompact
    have hint := hcond v (LinearMap.mem_ker.1 hv)
    rw [SquareChartPartition.besselPotentialPairing_of_eq_integralInnerL B hu, ← hgv] at hint
    have hQhv : ∫ x, ⟪Q h x, v x⟫ ∂μ = 0 := by
      have h' := hPQ.symm.integral_inner_eq (s := h) (t := v) (.inr hvc)
      simp only [LinearMap.coe_restrictScalars, LinearMap.mem_ker.1 hv,
        ContMDiffSection.coe_zero, Pi.zero_apply, inner_zero_right, integral_zero] at h'
      exact h'
    refine ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ) hvc ?_
    simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left] at hint
    rwa [integral_add (ContMDiffSection.integrable_inner (.inr hvc))
      (ContMDiffSection.integrable_inner (.inr hvc)), hQhv, zero_add] at hint
  rw [hv0, add_zero] at hgv
  -- The `L²` pairing with `h` is `H^{s,p}`, since its transpose is the pairing with `g`.
  have hT : A.MemBesselPotential s p (BundleTest.integralInnerL μ h) := by
    refine (SquareChartPartition.memBesselPotential_sectionPseudodifferentialDualCLM_iff A B hP hPe
      hp hp_top).1 ?_
    rw [BundleTest.sectionPseudodifferentialDualCLM_integralInnerL hP hPQ, hgv, ← hu]
    exact B.memBesselPotential_besselPotentialToDistribution u
  refine ⟨A.ofMemBesselPotential hT, B.besselPotentialToDistribution_injective ?_⟩
  simp [BundleTest.sectionPseudodifferentialDualCLM_integralInnerL hP hPQ, hgv, hu]

include hμ hE hF hPe hPQ in
/-- **Solvability on the `H^{s,p}` scale.** On a compact manifold with a finite measure `μ` having a
smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of order `m` and `Q` a formal adjoint of `P` for `μ` and fibre inner products invariant under
multiplication by `i`. For `1 < p < ∞` and real `s`, an element `S` of `H^{s - m,p}(B)` is `T ∘ P`
for some `T ∈ H^{s,p}(A)` exactly when its pairing `S(v)` with every smooth solution `v` of
`P v = 0` vanishes. -/
theorem mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff
    (S : B.besselPotentialSpace (s - m) p) :
    S ∈ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap ↔
      ∀ v, P v = 0 → B.besselPotentialPairing (s - m) p v S = 0 := by
  refine ⟨fun ⟨T, hT⟩ v hv ↦ hT ▸
    (A.besselPotentialPairing_besselPotentialSectionPseudodifferentialDualCLM B hP hp hp_top v T
      ).trans (by simp [hv]), fun hS ↦ ?_⟩
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  -- `H^{s - m,p}(B)` is the kernel of the transpose of `Q` plus the elements satisfying the
  -- conditions; the projection `pr` onto the latter along the former.
  set K := (B.besselPotentialSectionPseudodifferentialDualCLM A (s - m) p hQ hp hp_top).ker
  set N := ⨅ v : LinearMap.ker P, (B.besselPotentialPairing (s - m) p v).ker
  have hc : K.IsTopCompl N :=
    isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM B A hμ hF hE hQ hQe hPQ.symm hp
      hp_top (s - m)
  set pr := N.projectionL K hc.symm
  set R := LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap
  have hR : IsClosed (R : Set (B.besselPotentialSpace (s - m) p)) := by
    have h := isFredholm_besselPotentialSectionPseudodifferentialDualCLM A B hP hPe hp hp_top s
    simpa [R] using h.isClosed_range
  -- `pr` maps the `L²` pairings with smooth sections into the range.
  have hD : ∀ u ∈ {u : B.besselPotentialSpace (s - m) p | ∃ g, B.besselPotentialToDistribution
      (s - m) p u = BundleTest.integralInnerL μ g}, pr u ∈ R := by
    rintro u ⟨g, hg⟩
    obtain ⟨w, -, hkw⟩ := (besselPotentialSectionPseudodifferentialDualCLM_eq_zero_iff B A hμ hF hE
      hQ hQe hPQ.symm hp hp_top (s - m)).1 (Submodule.projectionL_apply_mem hc u)
    have hpr : pr u = u - K.projectionL N hc u := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact Submodule.projectionL_add_projectionL_eq_self hc u
    refine mem_range_of_eq_integralInnerL A B hμ hE hF hP hPe hPQ hp hp_top s
      (g := g - w) ?_ fun v hv ↦ ?_
    · rw [hpr, map_sub, hg, hkw, map_sub]
    · exact (Submodule.mem_iInf _).1 (Submodule.projectionL_apply_mem hc.symm u) ⟨v, hv⟩
  -- By density and continuity, `pr` maps everything into the closed range, and `pr S = S`.
  have hSN : S ∈ N := (Submodule.mem_iInf _).2 fun v ↦ hS v v.property
  have hprS : pr S = S := Submodule.projectionL_apply_left hc.symm ⟨S, hSN⟩
  rw [← hprS]
  exact hR.closure_subset (map_mem_closure pr.continuous
    (B.dense_setOf_besselPotentialToDistribution_eq_integralInnerL hμ (s - m) hp hp_top S) hD)

include hμ hE hF hPe hPQ in
/-- **The range of the transpose on the `H^{s,p}` scale.** In the setting of
`TauCeti.IsSectionClassicalElliptic.mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff`,
the range of the transpose `T ↦ T ∘ P` from `H^{s,p}(A)` to `H^{s - m,p}(B)` is the common kernel of
the pairings with the smooth solutions of `P v = 0`. -/
theorem range_besselPotentialSectionPseudodifferentialDualCLM_eq_iInf_ker :
    LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap =
      ⨅ v : LinearMap.ker P, (B.besselPotentialPairing (s - m) p v).ker := by
  ext S
  rw [mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff A B hμ hE hF hP hPe hPQ hp
    hp_top s, Submodule.mem_iInf]
  exact ⟨fun h v ↦ h v v.property, fun h v hv ↦ h ⟨v, hv⟩⟩

include hμ hE hF hPe hPQ in
/-- **The cokernel of the transpose on the `H^{s,p}` scale is the kernel of `P`.** In the setting of
`TauCeti.IsSectionClassicalElliptic.mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff`,
the cokernel of the transpose `T ↦ T ∘ P` from `H^{s,p}(A)` to `H^{s - m,p}(B)` has the real
dimension of the space of smooth solutions of `P v = 0`: the pairings with a basis of that space are
independent compatibility conditions cutting out the range. -/
theorem finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM :
    Module.finrank ℝ (B.besselPotentialSpace (s - m) p ⧸ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker P) := by
  obtain ⟨hQ, hQe⟩ := mem_and_isSectionClassicalElliptic_of_isFormalAdjoint hμ hE hF hP hPe hPQ
  have := hQe.finiteDimensional_ker_of_isFormalAdjoint hμ hF hE hQ hPQ.symm
  have : FiniteDimensional ℝ (LinearMap.ker P) := Module.Finite.trans ℂ _
  -- The pairings with a basis of the smooth kernel of `P` cut out the range.
  refine (finrank_quotient_eq_finrank_of_forall_mem_iff
    (D := kerPairing B hQ hQe hPQ.symm hp hp_top (s - m)) (B := kerPairingFunctional B (s - m))
    (K := ⊤) (fun _ _ hv ↦ eq_zero_of_kerPairingFunctional_kerPairing_eq_zero B hμ hQ hQe
      hPQ.symm hp hp_top (s - m) hv) fun S ↦ ?_).trans (finrank_top ℝ _)
  simp only [kerPairingFunctional_apply]
  rw [mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff A B hμ hE hF hP hPe hPQ hp
    hp_top s]
  exact ⟨fun h v _ ↦ h v v.property, fun h v hv ↦ h ⟨v, hv⟩ trivial⟩

include hμ hE hF hPe hPQ in
/-- **The index of the transpose on the `H^{s,p}` scale is `dim ker Q - dim ker P`.** In the setting
of `mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff` in this namespace, the index over
`ℝ` of the transpose `T ↦ T ∘ P` from `H^{s,p}(A)` to `H^{s - m,p}(B)` is the real dimension of the
space of smooth solutions of `Q v = 0` minus that of the smooth solutions of `P v = 0`. -/
theorem index_besselPotentialSectionPseudodifferentialDualCLM_eq_finrank_sub_finrank :
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).index =
      Module.finrank ℝ (LinearMap.ker Q) - Module.finrank ℝ (LinearMap.ker P) := by
  -- The kernel is the image of the injective map `kerPairing` from the smooth kernel of `Q`.
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
      hp hp_top s,
    ← LinearMap.finrank_range_of_inj (kerPairing_injective A hμ hP hPe hPQ hp hp_top s),
    ← ker_eq_range_kerPairing A B hμ hE hF hP hPe hPQ hp hp_top s]

end IsSectionClassicalElliptic

end TauCeti

/-! ### Solvability of `P u = f` for distributional sections -/

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest SquareChartPartition

section Metric

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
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
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) V E)
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) W F)
  (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (gF : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

-- A smooth Riemannian metric on `M` is continuous.
local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

omit [NeZero n] [MeasurableSpace M] [BorelSpace M] [∀ x, Module ℂ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℂ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- Reading distributional sections of `E` as functionals on the tests of `E` through
`v ↦ ⟪v, ·⟫ ρ`, for the fibre metric `gE` and the Riemannian density `ρ`, is an isomorphism of the
`H^{s,p}` spaces. -/
private theorem exists_continuousLinearEquiv_forall_eq_besselPotentialMapDual (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    ∃ e : A.besselPotentialSpace s p ≃L[ℝ] A'.besselPotentialSpace s p,
      ∀ u, e u = A.besselPotentialMapDual A'
        (ϕ := fun x ↦ (dualDensityEquiv gE riemannianDensitySection_ne_zero x).toLinearMap)
        (contMDiff_dualDensityEquiv gE riemannianDensitySection_ne_zero) s hp hp_top u :=
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  ⟨A.besselPotentialMapDualEquiv A' (ψ := fun x ↦ (dualDensityEquiv gE hρ x).symm.toLinearMap)
      (contMDiff_dualDensityEquiv gE hρ)
      (contMDiff_bundle_symm (dualDensityEquiv gE hρ) (contMDiff_dualDensityEquiv gE hρ))
      (fun x v ↦ (dualDensityEquiv gE hρ x).apply_symm_apply v)
      (fun x v ↦ (dualDensityEquiv gE hρ x).symm_apply_apply v) s hp hp_top,
    besselPotentialMapDualEquiv_apply _ _ _ _ _ _ hp hp_top⟩

omit [NeZero n] [MeasurableSpace M] [BorelSpace M] [∀ x, Module ℂ (F x)]
  [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- Read through the fibre metric `gF` and the Riemannian density `ρ`, a distributional section of
`F` pairs with a smooth section `w` of `F` as it pairs with the dual-density test `⟪w, ·⟫ ρ`. -/
private theorem besselPotentialPairing_besselPotentialMapDual (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {r : ℝ} (S : B.besselPotentialSpace r p)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    B'.besselPotentialPairing r p w (B.besselPotentialMapDual B'
        (ϕ := fun x ↦ (dualDensityEquiv gF riemannianDensitySection_ne_zero x).toLinearMap)
        (contMDiff_dualDensityEquiv gF riemannianDensitySection_ne_zero) r hp hp_top S) =
      B.besselPotentialToDistribution r p S (dualDensityCLE gF riemannianDensitySection_ne_zero
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F w)) := by
  rw [besselPotentialPairing_apply, besselPotentialToDistribution_besselPotentialMapDual,
    localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
  refine congrArg (B.besselPotentialToDistribution r p S) (BundleTest.ext fun x ↦ ?_)
  simp only [BundleTest.mapCLM_apply, dualDensityCLE_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

/-- Read distributional sections as functionals on tests through the isomorphisms `v ↦ ⟪v, ·⟫ ρ`
of `E` and `F` with their dual-density bundles, for the fibre metrics `gE`, `gF` and the
Riemannian density `ρ`: the action of `P` on distributional sections becomes the transpose by a
formal adjoint `Q` of `P`. -/
private theorem besselPotentialMapDual_besselPotentialSectionPseudodifferentialCLM
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) (u : A.besselPotentialSpace s p) :
    B.besselPotentialMapDual B'
        (ϕ := fun x ↦ (dualDensityEquiv gF riemannianDensitySection_ne_zero x).toLinearMap)
        (contMDiff_dualDensityEquiv gF riemannianDensitySection_ne_zero) (s - m) hp hp_top
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u) =
      A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hQ hp hp_top
        (A.besselPotentialMapDual A'
          (ϕ := fun x ↦ (dualDensityEquiv gE riemannianDensitySection_ne_zero x).toLinearMap)
          (contMDiff_dualDensityEquiv gE riemannianDensitySection_ne_zero) s hp hp_top u) := by
  refine B'.besselPotentialToDistribution_injective ?_
  rw [besselPotentialToDistribution_besselPotentialMapDual,
    besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM,
    besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM,
    besselPotentialToDistribution_besselPotentialMapDual,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gF hgE hgF hP
      hQ hPQ]
  exact localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap _ _
    (fun x v ↦ by simp) _

omit [NeZero n] in
/-- The density transpose of `P` kills the dual-density test `⟪w, ·⟫ ρ` of a smooth section `w` of
`F` exactly when the formal adjoint `Q` of `P` kills `w`. -/
private theorem densityTranspose_dualDensityCLE_eq_zero_iff
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (sectionPseudodifferentialCLM P hP).densityTranspose (dualDensityCLE gF
        riemannianDensitySection_ne_zero (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F w)) = 0 ↔
      Q w = 0 := by
  rw [densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gF hgE hgF hP hQ hPQ]
  simp

/-- Read through the isomorphisms `v ↦ ⟪v, ·⟫ ρ`, the action of `P` on distributional sections is
the transpose by its formal adjoint `Q`, conjugated by isomorphisms of `H^{s,p}` spaces under
which a distributional section of `F` pairs with a smooth section `w` as with the test
`⟪w, ·⟫ ρ`. -/
private theorem exists_toLinearMap_eq_arrowCongr
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    ∃ (eE : A.besselPotentialSpace s p ≃L[ℝ] A'.besselPotentialSpace s p)
      (eF : B.besselPotentialSpace (s - m) p ≃L[ℝ] B'.besselPotentialSpace (s - m) p),
      (A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hQ hp hp_top).toLinearMap =
        eE.toLinearEquiv.arrowCongr eF.toLinearEquiv
          (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap ∧
      ∀ S w, B'.besselPotentialPairing (s - m) p w (eF S) =
        B.besselPotentialToDistribution (s - m) p S (dualDensityCLE gF
          riemannianDensitySection_ne_zero (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F w)) := by
  obtain ⟨eE, heE⟩ :=
    exists_continuousLinearEquiv_forall_eq_besselPotentialMapDual A A' gE hp hp_top s
  obtain ⟨eF, heF⟩ :=
    exists_continuousLinearEquiv_forall_eq_besselPotentialMapDual B B' gF hp hp_top (s - m)
  refine ⟨eE, eF, LinearMap.ext fun u ↦ ?_, fun S w ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := eE.surjective u
    have h := besselPotentialMapDual_besselPotentialSectionPseudodifferentialCLM A B A' B' gE gF hgE
      hgF hP hQ hPQ hp hp_top s u
    rw [← heE, ← heF] at h
    simpa using h.symm
  · rw [heF]
    exact besselPotentialPairing_besselPotentialMapDual B B' gF hp hp_top S w

omit [NeZero n] in
/-- `w ↦ ⟪w, ·⟫ ρ` identifies the smooth solutions of `Q w = 0` with the dual-density tests killed
by the density transpose of `P`. -/
private theorem nonempty_linearEquiv_ker_densityTranspose
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) :
    Nonempty ((LinearMap.ker Q).restrictScalars ℝ ≃ₗ[ℝ]
      (sectionPseudodifferentialCLM P hP).densityTranspose.ker) := by
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  set Λ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F).trans (dualDensityCLE gF hρ).toLinearEquiv
  refine ⟨LinearEquiv.ofSubmodules Λ _ _ (le_antisymm ?_ fun φ hφ ↦ ?_)⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (densityTranspose_dualDensityCLE_eq_zero_iff gE gF hgE hgF hP hQ hPQ w).2 hw
  · obtain ⟨w, rfl⟩ := Λ.surjective φ
    exact ⟨w, (densityTranspose_dualDensityCLE_eq_zero_iff gE gF hgE hgF hP hQ hPQ w).1 hφ, rfl⟩

/-- The solvability criterion, the cokernel and the index of `P` on distributional sections, for
bundles with fibre metrics. Through the isomorphisms `v ↦ ⟪v, ·⟫ ρ` of `E` and `F` with their
dual-density bundles, the action of `P` is the transpose by a formal adjoint `Q` of `P`, whose
range, cokernel and index are known
(`mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff` in this namespace); and
`w ↦ ⟪w, ·⟫ ρ` maps the smooth solutions of `Q w = 0` onto the dual-density tests killed by the
density transpose of `P`. -/
private theorem mem_range_iff_and_index_of_metric
    (hgE : ∀ x (v w : E x), gE.inner x v w = ⟪v, w⟫)
    (hgF : ∀ x (v w : F x), gF.inner x v w = ⟪v, w⟫)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (∀ S : B.besselPotentialSpace (s - m) p, S ∈ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap ↔
        ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
          (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 →
          B.besselPotentialToDistribution (s - m) p S φ = 0) ∧
      FiniteDimensional ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker ∧
      Module.finrank ℝ (B.besselPotentialSpace (s - m) p ⧸ LinearMap.range
          (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap) =
        Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker ∧
      (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index =
        Module.finrank ℝ (LinearMap.ker P) -
          Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  have hρ := riemannianDensitySection_ne_zero (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
  have hμ := hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)
  -- A formal adjoint `Q` of `P`, elliptic of order `m`, and square chart partitions of `E` and `F`.
  obtain ⟨Q, hQ, hPQ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint hμ hE hF hP
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  obtain ⟨_, ⟨A'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (V := E)
  obtain ⟨_, ⟨B'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (V := F)
  -- The action of `P` is conjugate to the transpose by `Q`.
  obtain ⟨eE, eF, hD, hpair⟩ :=
    exists_toLinearMap_eq_arrowCongr A B A' B' gE gF hgE hgF hP hQ hPQ hp hp_top s
  obtain ⟨eK⟩ := nonempty_linearEquiv_ker_densityTranspose gE gF hgE hgF hP hQ hPQ
  have hfin : Module.finrank ℝ (LinearMap.ker Q) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
    (((Submodule.restrictScalarsEquiv ℝ ℂ _ (LinearMap.ker Q)).restrictScalars ℝ).symm.trans
      eK).finrank_eq
  have := hQe.finiteDimensional_ker_restrictScalars hQ
  refine ⟨fun S ↦ ?_, eK.finiteDimensional, ?_, ?_⟩
  · have hS : S ∈ LinearMap.range
          (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap ↔
        eF S ∈ LinearMap.range
          (A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hQ hp hp_top).toLinearMap := by
      rw [hD, LinearMap.range_arrowCongr, Submodule.mem_map_equiv]
      simp
    rw [hS, mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff A' B' hμ hF hE hQ hQe
      hPQ.symm hp hp_top s]
    simp only [hpair]
    refine ⟨fun h φ hφ ↦ ?_, fun h w hw ↦
      h _ ((densityTranspose_dualDensityCLE_eq_zero_iff gE gF hgE hgF hP hQ hPQ w).2 hw)⟩
    obtain ⟨t, rfl⟩ := (dualDensityCLE gF hρ).surjective φ
    obtain ⟨w, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F).surjective t
    exact h w ((densityTranspose_dualDensityCLE_eq_zero_iff gE gF hgE hgF hP hQ hPQ w).1 hφ)
  · rw [← LinearMap.finrank_quotient_range_arrowCongr eE.toLinearEquiv eF.toLinearEquiv, ← hD,
      finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM A' B' hμ hF hE hQ hQe
        hPQ.symm hp hp_top s, hfin]
  · rw [ContinuousLinearMap.index_def,
      ← LinearMap.index_arrowCongr eE.toLinearEquiv eF.toLinearEquiv, ← hD,
      ← ContinuousLinearMap.index_def,
      index_besselPotentialSectionPseudodifferentialDualCLM_eq_finrank_sub_finrank A' B' hμ hF hE hQ
        hQe hPQ.symm hp hp_top s, hfin]

end Metric

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [CompactSpace M]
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
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The solvability criterion, the cokernel and the index of `P` on distributional sections: the
form of `mem_range_iff_and_index_of_metric` without metrics, which the proof installs. -/
private theorem mem_range_iff_and_index
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (∀ S : B.besselPotentialSpace (s - m) p, S ∈ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap ↔
        ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
          (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 →
          B.besselPotentialToDistribution (s - m) p S φ = 0) ∧
      FiniteDimensional ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker ∧
      Module.finrank ℝ (B.besselPotentialSpace (s - m) p ⧸ LinearMap.range
          (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap) =
        Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker ∧
      (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index =
        Module.finrank ℝ (LinearMap.ker P) -
          Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : ∀ x, ContinuousConstSMul ℂ (F x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ W F x
    inferInstance
  -- Choose fibre metrics invariant under `i` and a Riemannian metric on `M`.
  obtain ⟨gE, hgE⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  obtain ⟨gF, hgF⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := W) (V := F)
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : RiemannianBundle F := ⟨gF.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle gE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F :=
    Bundle.instIsContMDiffRiemannianBundle gF
  refine of_forall_riemannianBundle (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) fun {_ _} ↦ ?_
  borelize M
  -- The fibre inner products are those of the `RiemannianBundle` instances just installed from
  -- `gE` and `gF`, so `gE.inner x v w = ⟪v, w⟫` holds by definition.
  exact mem_range_iff_and_index_of_metric A B gE gF (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hgE hgF hP
    hPe hp hp_top s

/-- **Solvability of elliptic equations on distributional sections.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`, let `A` and `B` be square chart partitions of the dual-density bundles of `E` and `F`,
and let `1 < p < ∞`. For real `s`, an element `S` of `H^{s - m,p}(B)` is `P u` for some `u` in
`H^{s,p}(A)` exactly when the distributional section it represents vanishes at every dual-density
test `φ` of `F` with `Pᵗ φ = 0`, for the density transpose `Pᵗ` of `P`. -/
theorem mem_range_besselPotentialSectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) (S : B.besselPotentialSpace (s - m) p) :
    S ∈ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose φ = 0 →
          B.besselPotentialToDistribution (s - m) p S φ = 0 :=
  (mem_range_iff_and_index A B hP hPe hp hp_top s).1 S

/-- **The compatibility conditions are finitely many.** On a compact manifold of positive
dimension, the dual-density tests of `F` killed by the density transpose of an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` form a finite-dimensional real vector space. -/
theorem finiteDimensional_ker_densityTranspose_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := V →L[ℝ] ℝ)
    (V := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (F := W →L[ℝ] ℝ)
    (V := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  exact (mem_range_iff_and_index A B hP hPe (p := 2) (by norm_num) ENNReal.ofNat_ne_top 0).2.1

/-- **The cokernel of an elliptic operator on distributional sections.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`, let `A` and `B` be square chart partitions of the dual-density bundles of `E` and `F`,
and let `1 < p < ∞`. For real `s`, the cokernel of `P : H^{s,p}(A) → H^{s - m,p}(B)` has the real
dimension of the space of dual-density tests `φ` of `F` with `Pᵗ φ = 0`: by
`TauCeti.IsSectionClassicalElliptic.mem_range_besselPotentialSectionPseudodifferentialCLM_iff`,
these are independent compatibility conditions cutting out the range. -/
theorem finrank_quotient_range_besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    Module.finrank ℝ (B.besselPotentialSpace (s - m) p ⧸ LinearMap.range
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  (mem_range_iff_and_index A B hP hPe hp hp_top s).2.2.1

/-- **The index of an elliptic operator on distributional sections is `dim ker P - dim ker Pᵗ`.**
On a compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, let `A` and `B` be square chart partitions of the
dual-density bundles of `E` and `F`, and let `1 < p < ∞`. For real `s`, the index over `ℝ` of
`P : H^{s,p}(A) → H^{s - m,p}(B)` is the real dimension of the space of smooth solutions of
`P u = 0` minus that of the space of dual-density tests `φ` of `F` with `Pᵗ φ = 0`, for the density
transpose `Pᵗ` of `P`. -/
theorem index_besselPotentialSectionPseudodifferentialCLM_eq_finrank_sub_finrank
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index =
      Module.finrank ℝ (LinearMap.ker P) -
        Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  (mem_range_iff_and_index A B hP hPe hp hp_top s).2.2.2

end TauCeti.IsSectionClassicalElliptic
