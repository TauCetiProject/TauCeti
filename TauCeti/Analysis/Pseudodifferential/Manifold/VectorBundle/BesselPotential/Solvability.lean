/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.KernelProjection
import TauCeti.Analysis.Fredholm.Compatibility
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

## Main results

* `mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: solvability of `T ∘ P = S` on the `H^{s,p}` scale.
* `range_besselPotentialSectionPseudodifferentialDualCLM_eq_iInf_ker`, in the same namespace: the
  range is the common kernel of the pairings with the smooth kernel of `P`.
* `finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM`,
  `index_besselPotentialSectionPseudodifferentialDualCLM_eq_finrank_sub_finrank`, in the same
  namespace: the cokernel has the dimension of `ker P`, and the index is `dim ker Q - dim ker P`.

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

omit [MeasurableSpace M] [BorelSpace M] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- The transpose by `P` annihilates the smooth solutions of `P v = 0`: `(T ∘ P)(v) = T(P v)`. -/
private theorem besselPotentialPairing_besselPotentialSectionPseudodifferentialDualCLM
    (T : A.besselPotentialSpace s p) {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hv : P v = 0) :
    B.besselPotentialPairing (s - m) p v
      (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top T) = 0 := by
  have hPv : BundleTest.sectionPseudodifferentialCLM P hP
      (BundleTest.ofCompactSpace _ V E v) = BundleTest.ofCompactSpace _ W F (P v) :=
    BundleTest.ext fun x ↦ by simp
  rw [SquareChartPartition.besselPotentialPairing_apply,
    A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM,
    BundleTest.sectionPseudodifferentialDualCLM_apply, hPv, hv, map_zero, map_zero]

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
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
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
  rw [ContinuousLinearMap.coe_coe,
    A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM,
    SquareChartPartition.besselPotentialToDistribution_ofMemBesselPotential,
    BundleTest.sectionPseudodifferentialDualCLM_integralInnerL hP hPQ, hgv, hu]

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
    besselPotentialPairing_besselPotentialSectionPseudodifferentialDualCLM A B hP hp hp_top s T hv,
    fun hS ↦ ?_⟩
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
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
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  have := hQe.finiteDimensional_ker_of_isFormalAdjoint hμ hF hE hQ hPQ.symm
  have : FiniteDimensional ℝ (LinearMap.ker P) := Module.Finite.trans ℂ _
  -- The `L²` pairings with the smooth solutions of `P v = 0`, as elements of `H^{s - m,p}(B)`, and
  -- the pairings of `H^{s - m,p}(B)` with them.
  let D : LinearMap.ker P →ₗ[ℝ] B.besselPotentialSpace (s - m) p :=
    { toFun v := B.ofMemBesselPotential (memBesselPotential_integralInnerL B hQ hQe hPQ.symm hp
        hp_top (s - m) (LinearMap.mem_ker.1 v.property))
      map_add' v w := B.besselPotentialToDistribution_injective (by simp)
      map_smul' c v := B.besselPotentialToDistribution_injective (by simp) }
  let C : LinearMap.ker P →ₗ[ℝ] B.besselPotentialSpace (s - m) p →L[ℝ] ℝ :=
    { toFun v := B.besselPotentialPairing (s - m) p v
      map_add' v w := by ext u; simp
      map_smul' c v := by ext u; simp }
  refine (finrank_quotient_eq_finrank_of_forall_mem_iff (D := D) (B := C) (K := ⊤)
    (fun v _ hv ↦ Subtype.ext (ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
      (ContMDiffSection.isClosed_tsupport _).isCompact ?_)) fun S ↦ ?_).trans (finrank_top ℝ _)
  · simpa [C, D, SquareChartPartition.besselPotentialPairing_of_eq_integralInnerL] using hv
  · rw [mem_range_besselPotentialSectionPseudodifferentialDualCLM_iff A B hμ hE hF hP hPe hPQ hp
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
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  set L := A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top
  have hker (u : A.besselPotentialSpace s p) :=
    besselPotentialSectionPseudodifferentialDualCLM_eq_zero_iff A B hμ hE hF hP hPe hPQ hp hp_top s
      (u := u)
  -- The `L²` pairings with the smooth solutions of `Q v = 0` are the kernel of the transpose.
  let D : LinearMap.ker Q →ₗ[ℝ] LinearMap.ker L.toLinearMap :=
    { toFun v := ⟨A.ofMemBesselPotential (memBesselPotential_integralInnerL A hP hPe hPQ hp hp_top s
          (LinearMap.mem_ker.1 v.property)),
        by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
           exact (hker _).2 ⟨v, v.property, A.besselPotentialToDistribution_ofMemBesselPotential _⟩⟩
      map_add' v w := Subtype.ext (A.besselPotentialToDistribution_injective (by simp))
      map_smul' c v := Subtype.ext (A.besselPotentialToDistribution_injective (by simp)) }
  have hD : Function.Bijective D := by
    refine ⟨(injective_iff_map_eq_zero D).2 fun v hv ↦ Subtype.ext ?_, fun u ↦ ?_⟩
    · -- The pairing of `v` with itself is `∫ ‖v‖² dμ`.
      have h := congrArg (fun u : LinearMap.ker L.toLinearMap ↦
        A.besselPotentialPairing s p v (u : A.besselPotentialSpace s p)) hv
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, map_zero] at h
      rw [SquareChartPartition.besselPotentialPairing_of_eq_integralInnerL (μ := μ) A
        (A.besselPotentialToDistribution_ofMemBesselPotential _)] at h
      exact ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
        (ContMDiffSection.isClosed_tsupport _).isCompact h
    · have hu := u.property
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
      obtain ⟨v, hv, huv⟩ := (hker _).1 hu
      exact ⟨⟨v, hv⟩, Subtype.ext (A.besselPotentialToDistribution_injective (by simpa [D] using
        huv.symm))⟩
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    finrank_quotient_range_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
      hp hp_top s, (LinearEquiv.ofBijective D hD).finrank_eq]

end IsSectionClassicalElliptic

end TauCeti
