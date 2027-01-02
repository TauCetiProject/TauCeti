/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.Real
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.BundleDistribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel

/-!
# Real elliptic operators on the Besov and Hölder–Zygmund spaces

Let `V` and `W` be smooth real vector bundles of finite rank over a compact manifold `M` of positive
dimension modelled on `ℝⁿ`, and let `D : Γ(V) → Γ(W)` be a real operator whose complexification is
an elliptic classical pseudodifferential operator of real order `m`, for instance a real elliptic
differential operator or a parametrix of one. Let `s` and `t` be real with `t + m = s`. This file
develops the elliptic theory of the bounded operators `D : B^s_{p,q}(V) → B^t_{p,q}(W)`, for
`1 ≤ p, q ≤ ∞`, and `D : b^s_{p,∞}(V) → b^t_{p,∞}(W)`
(`TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM`,
`TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM`). The case `p = q = ∞` is
that of the Hölder–Zygmund spaces `𝒞^s → 𝒞^t`, for every real `s`.

**The Fredholm property.** Smooth sections are dense in `B^s_{p,q}` only if `p` and `q` are finite,
so nothing is transferred from smooth sections by density. Instead `D` is compared with its action
on all distributional sections
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.BundleDistribution`): by
elliptic regularity a distributional section `v` is `B^s_{p,q}` exactly when `D v` is `B^t_{p,q}`.
So the kernel of `D` on `B^s_{p,q}` consists of the smooth solutions of `D v = 0`, and `D` is
Fredholm with the index of `D` on smooth sections, in real dimensions. It depends on none of `s`,
`p`, `q`.

**Estimates.** The range of a Fredholm operator is closed, which gives
`‖u‖_{B^s_{p,q}} ≤ C (‖D u‖_{B^t_{p,q}} + ‖j u‖)` for every continuous linear map `j` which is
injective on the smooth solutions of `D v = 0`, for instance an inclusion into a larger Besov
space. On the `L²`-orthogonal complement of these solutions,
`‖u‖_{B^s_{p,q}} ≤ C ‖D u‖_{B^t_{p,q}}`. For `p = q = ∞` these are the Schauder estimates in the
Hölder–Zygmund norms.

**Solvability.** For `f ∈ B^t_{p,q}(W)`, the equation `D u = f` has a solution `u ∈ B^s_{p,q}(V)`
exactly when `f` vanishes at the dual-density tests `ψ` of `W` with `Dᵗ ψ = 0`, which form a
finite-dimensional space. If `M` and the bundles carry Riemannian metrics and `D'` is a formal
adjoint of `D`, this says that `∫ ⟪w, f⟫ dV = 0` for every smooth `w` with `D' w = 0`, and
`B^t_{p,q}(W) = D B^s_{p,q}(V) ⊕ ker D'`.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `memBesov_extendBundleDistributionCLM_real_iff`,
  `memLittleBesov_extendBundleDistributionCLM_real_iff`: elliptic regularity.
* `isFredholm_besovRealSectionPseudodifferentialCLM`,
  `map_ker_besovRealSectionPseudodifferentialCLM`,
  `index_besovRealSectionPseudodifferentialCLM`: the operator on the Besov spaces is Fredholm, with
  smooth kernel and the index of `D` on smooth sections.
* `exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_add_norm`,
  `exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_of_orthogonal`: the elliptic
  estimates.
* `mem_range_besovRealSectionPseudodifferentialCLM_iff`,
  `mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`: solvability.
* `existsUnique_besovRealSectionPseudodifferentialCLM_eq`,
  `existsUnique_littleBesovRealSectionPseudodifferentialCLM_eq`: the solution orthogonal to the
  kernel.
* `isTopCompl_range_besovRealSectionPseudodifferentialCLM_of_isFormalAdjoint`: the Fredholm
  alternative.
* `isFredholm_littleBesovRealSectionPseudodifferentialCLM`,
  `map_ker_littleBesovRealSectionPseudodifferentialCLM`,
  `index_littleBesovRealSectionPseudodifferentialCLM`,
  `mem_range_littleBesovRealSectionPseudodifferentialCLM_iff`,
  `finrank_quotient_range_littleBesovRealSectionPseudodifferentialCLM`: the results on the little
  Besov spaces.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §19.2
  (elliptic operators on a compact manifold without boundary).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces and the mapping theorem on them).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds).
-/

public section

noncomputable section

open Bundle ContMDiffSection MeasureTheory TauCeti.BundleTest TauCeti.BundleDistribution
open scoped ContDiff Manifold TensorProduct ENNReal RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

section Fredholm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (φ : ContDiffBump (0 : CoordinateSpace n)) {m r s t : ℝ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))

/-! ### Regularity -/

section Regularity

variable [SigmaCompactSpace M] {φ p q}

include hDe in
/-- **Besov elliptic regularity for real operators.** Let `D` be a real operator whose
complexification is an elliptic classical pseudodifferential operator of order `m`. For `t + m = s`
and `1 ≤ p, q ≤ ∞`, a distributional section `v` of `V` is `B^s_{p,q}` exactly when `D v` is
`B^t_{p,q}`. For `p = q = ∞` this is elliptic regularity on the Hölder–Zygmund spaces. -/
theorem memBesov_extendBundleDistributionCLM_real_iff [Fact (1 ≤ q)] (h : t + m = s)
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} :
    B.MemBesov φ t p q ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ↔
      A.MemBesov φ s p q v := by
  obtain rfl : t = s - m := by linarith
  simp only [SquareChartPartition.memBesov_iff_forall_isLocallyMemBesovAt,
    hDe.isLocallyMemBesovAt_extendBundleDistributionCLM_real_iff hD]

include hDe in
/-- **Little Besov elliptic regularity for real operators.** Let `D` be a real operator whose
complexification is an elliptic classical pseudodifferential operator of order `m`. For `t + m = s`
and `1 ≤ p ≤ ∞`, a distributional section `v` of `V` is `b^s_{p,∞}` exactly when `D v` is
`b^t_{p,∞}`. -/
theorem memLittleBesov_extendBundleDistributionCLM_real_iff (h : t + m = s)
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} :
    B.MemLittleBesov φ t p
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) ↔
      A.MemLittleBesov φ s p v := by
  obtain rfl : t = s - m := by linarith
  simp only [SquareChartPartition.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt,
    hDe.isLocallyMemLittleBesovAt_extendBundleDistributionCLM_real_iff hD]

end Regularity

variable [CompactSpace M]

/-! ### The Besov spaces -/

section Besov

variable [Fact (1 ≤ q)]

include hDe in
/-- Elliptic regularity: `v` is in `B^s_{p,q}` if `D v` is in `B^t_{p,q}`. -/
private theorem exists_besovToDistribution_eq_real (h : t + m = s)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) (y : B.besovSpace φ t p q)
    (hv : (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v =
      B.besovToDistribution φ t p q y) :
    ∃ x, A.besovToDistribution φ s p q x = v :=
  ⟨A.ofMemBesov φ ((hDe.memBesov_extendBundleDistributionCLM_real_iff A B hD h).1
    (hv ▸ B.memBesov_besovToDistribution φ y)), by simp⟩

include hDe in
/-- **Real elliptic operators are Fredholm on the Besov spaces**, as operators
`B^s_{p,q}(V) → B^t_{p,q}(W)` for `t + m = s`, every real `t` and all `1 ≤ p, q ≤ ∞`. For
`p = q = ∞` these are the Hölder–Zygmund spaces `𝒞^s` and `𝒞^t`. No measure, metric or formal
adjoint enters. -/
theorem isFredholm_besovRealSectionPseudodifferentialCLM (h : t + m = s) :
    (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).IsFredholm :=
  hDe.isFredholm_of_extendBundleDistributionCLM_real_apply_eq hD
    (fun u ↦ (A.besovToDistribution_besovRealSectionPseudodifferentialCLM B hD h.le u).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (hDe.exists_besovToDistribution_eq_real A B φ p q hD h)
    (B.range_ofContMDiffSection_le_range_besovToDistribution φ _ p q)

include hDe in
/-- **The kernel of a real elliptic operator on the Besov spaces is smooth.** The solutions of
`D u = 0` in any space `B^s_{p,q}(V)` are the smooth ones. In particular they depend on none of `s`,
`p`, `q`. -/
theorem map_ker_besovRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (LinearMap.ker D).map (A.besovOfContMDiffSection φ s p q) =
      (A.besovRealSectionPseudodifferentialCLM B φ p q hD h).ker :=
  hDe.map_ker_of_extendBundleDistributionCLM_real_apply_eq hD
    (fun u ↦ (A.besovToDistribution_besovRealSectionPseudodifferentialCLM B hD h u).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ) fun u ↦ by simp

include hDe in
/-- **The index of a real elliptic operator on the Besov spaces.** For `t + m = s` and all
`1 ≤ p, q ≤ ∞`, the index of `D : B^s_{p,q}(V) → B^t_{p,q}(W)` is the index
`dim ker D - dim (Γ(W) ⧸ D Γ(V))` of `D` on smooth sections. Both count real dimensions, so there is
no factor `2`, unlike for complex operators
(`TauCeti.IsSectionClassicalElliptic.index_besovSectionPseudodifferentialCLM`). -/
theorem index_besovRealSectionPseudodifferentialCLM (h : t + m = s) :
    (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).index = D.index :=
  (ContinuousLinearMap.index_def _).trans <|
    hDe.index_of_extendBundleDistributionCLM_real_apply_eq hD
      (fun u ↦ (A.besovToDistribution_besovRealSectionPseudodifferentialCLM B hD h.le u).symm)
      (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
      (hDe.exists_besovToDistribution_eq_real A B φ p q hD h)
      (B.range_ofContMDiffSection_le_range_besovToDistribution φ _ p q)

include hDe in
/-- **Solvability of real elliptic equations on the Besov spaces.** For `t + m = s` and all
`1 ≤ p, q ≤ ∞`, an element `f` of `B^t_{p,q}(W)` is `D u` for some `u ∈ B^s_{p,q}(V)` exactly when
the distributional section it represents vanishes at every dual-density test `ψ` of `W` with
`Dᵗ ψ = 0`, for the density transpose `Dᵗ` of `D`. -/
theorem mem_range_besovRealSectionPseudodifferentialCLM_iff (h : t + m = s)
    {f : B.besovSpace φ t p q} :
    f ∈ (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).range ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
        (realSectionPseudodifferentialCLM D hD).densityTranspose ψ = 0 →
          B.besovToDistribution φ t p q f ψ = 0 :=
  hDe.mem_range_iff_of_extendBundleDistributionCLM_real_apply_eq hD
    (fun u ↦ (A.besovToDistribution_besovRealSectionPseudodifferentialCLM B hD h.le u).symm)
    (B.besovToDistribution_injective φ) (hDe.exists_besovToDistribution_eq_real A B φ p q hD h)

include hDe in
/-- **The cokernel of a real elliptic operator on the Besov spaces** has the dimension of the space
of dual-density tests `ψ` of `W` with `Dᵗ ψ = 0`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_besovRealSectionPseudodifferentialCLM_iff` are
independent. -/
theorem finrank_quotient_range_besovRealSectionPseudodifferentialCLM (h : t + m = s) :
    Module.finrank ℝ (B.besovSpace φ t p q ⧸
        (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).range) =
      Module.finrank ℝ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker :=
  hDe.finrank_quotient_range_of_extendBundleDistributionCLM_real_apply_eq hD
    (fun u ↦ (A.besovToDistribution_besovRealSectionPseudodifferentialCLM B hD h.le u).symm)
    (B.besovToDistribution_injective φ) (hDe.exists_besovToDistribution_eq_real A B φ p q hD h)
    (B.range_ofContMDiffSection_le_range_besovToDistribution φ _ p q)

include hDe in
/-- **The elliptic estimate transverse to the kernel.** Let `t + m = s`, and let `j` be a continuous
linear map on `B^s_{p,q}(V)` which is injective on the smooth solutions of `D v = 0`, for instance
the pairings with a basis of them. Then
`‖u‖_{B^s_{p,q}} ≤ C (‖D u‖_{B^t_{p,q}} + ‖j u‖)`. -/
theorem exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_add_norm (h : t + m = s)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : A.besovSpace φ s p q →L[ℝ] Z)
    (hj : ∀ v, D v = 0 → j (A.besovOfContMDiffSection φ s p q v) = 0 → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besovSpace φ s p q,
      ‖u‖ ≤ C * (‖A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le u‖ + ‖j u‖) := by
  have hF := hDe.isFredholm_besovRealSectionPseudodifferentialCLM A B φ p q hD h
  have := hF.finite_ker
  obtain ⟨_, _, hK, hbound⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hF.isClosed_range
  refine ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate _ hK hbound ?_
  rw [← hDe.map_ker_besovRealSectionPseudodifferentialCLM A B φ p q hD h.le,
    Submodule.disjoint_def]
  rintro _ ⟨v, hv, rfl⟩ hjv
  rw [hj v hv hjv, map_zero]

include hDe in
/-- **The elliptic estimate on the Besov spaces for real operators.** For `t + m = s`, `r ≤ s` and
`q ≤ q'`, `‖u‖_{B^s_{p,q}} ≤ C (‖D u‖_{B^t_{p,q}} + ‖u‖_{B^r_{p,q'}})`. For `p = q = ∞` this is the
Schauder estimate in the Hölder–Zygmund norms. -/
theorem exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_add (h : t + m = s)
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hrs : r ≤ s) (hq : q ≤ q') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : A.besovSpace φ s p q,
      ‖u‖ ≤ C * (‖A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le u‖ +
        ‖A.besovInclusion φ p hrs hq u‖) :=
  hDe.exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_add_norm A B φ p q hD h
    (A.besovInclusion φ p hrs hq) fun v _ hv ↦
      A.besovOfContMDiffSection_injective φ r p q' (by simpa using hv)

end Besov

/-! ### The little Besov spaces -/

section LittleBesov

/-- The operator on the little Besov spaces is given by the action on distributional sections. -/
private theorem extendBundleDistributionCLM_littleBesovToDistribution_real (h : t + m ≤ s)
    (u : A.littleBesovSpace φ s p) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
        (A.littleBesovToDistribution φ s p u) =
      B.littleBesovToDistribution φ t p
        ((A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h).toLinearMap u) := by
  simp

include hDe in
/-- Elliptic regularity: `v` is in `b^s_{p,∞}` if `D v` is in `b^t_{p,∞}`. -/
private theorem exists_littleBesovToDistribution_eq_real (h : t + m = s)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) (y : B.littleBesovSpace φ t p)
    (hv : (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v =
      B.littleBesovToDistribution φ t p y) :
    ∃ x, A.littleBesovToDistribution φ s p x = v := by
  rw [← LinearMap.mem_range, SquareChartPartition.range_littleBesovToDistribution,
    SquareChartPartition.mem_memLittleBesovSubmodule,
    ← hDe.memLittleBesov_extendBundleDistributionCLM_real_iff A B hD h, hv]
  exact B.memLittleBesov_littleBesovToDistribution φ y

include hDe in
/-- **Real elliptic operators are Fredholm on the little Besov spaces**, as operators
`b^s_{p,∞}(V) → b^t_{p,∞}(W)` for `t + m = s`, every real `t` and `1 ≤ p ≤ ∞`. For `p = ∞` these are
the little Hölder–Zygmund spaces. -/
theorem isFredholm_littleBesovRealSectionPseudodifferentialCLM (h : t + m = s) :
    ContinuousLinearMap.IsFredholm (E := A.littleBesovSpace φ s p) (F := B.littleBesovSpace φ t p)
      (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le) :=
  hDe.isFredholm_of_extendBundleDistributionCLM_real_apply_eq (X := A.littleBesovSpace φ s p)
    (Y := B.littleBesovSpace φ t p) hD
    (extendBundleDistributionCLM_littleBesovToDistribution_real A B φ p hD h.le)
    (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
    (hDe.exists_littleBesovToDistribution_eq_real A B φ p hD h)
    (B.range_ofContMDiffSection_le_range_littleBesovToDistribution φ _ p)

include hDe in
/-- **The kernel of a real elliptic operator on the little Besov spaces is smooth**, as on the Besov
spaces (`TauCeti.IsSectionClassicalElliptic.map_ker_besovRealSectionPseudodifferentialCLM`). -/
theorem map_ker_littleBesovRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (LinearMap.ker D).map ((A.besovOfContMDiffSection φ s p ∞).codRestrict
        (A.littleBesovSpace φ s p) (A.besovOfContMDiffSection_mem_littleBesovSpace φ s p)) =
      LinearMap.ker (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h).toLinearMap :=
  hDe.map_ker_of_extendBundleDistributionCLM_real_apply_eq (X := A.littleBesovSpace φ s p)
    (Y := B.littleBesovSpace φ t p)
    (T := (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h).toLinearMap)
    (i := A.littleBesovToDistribution φ s p) (j := B.littleBesovToDistribution φ t p) hD
    (extendBundleDistributionCLM_littleBesovToDistribution_real A B φ p hD h)
    (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
    fun u ↦ by simp

include hDe in
/-- **The index of a real elliptic operator on the little Besov spaces** is the index of `D` on
smooth sections, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.index_besovRealSectionPseudodifferentialCLM`). -/
theorem index_littleBesovRealSectionPseudodifferentialCLM (h : t + m = s) :
    ContinuousLinearMap.index (E := A.littleBesovSpace φ s p) (F := B.littleBesovSpace φ t p)
      (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le) = D.index :=
  (ContinuousLinearMap.index_def _).trans <|
    hDe.index_of_extendBundleDistributionCLM_real_apply_eq (X := A.littleBesovSpace φ s p)
      (Y := B.littleBesovSpace φ t p) hD
      (extendBundleDistributionCLM_littleBesovToDistribution_real A B φ p hD h.le)
      (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
      (hDe.exists_littleBesovToDistribution_eq_real A B φ p hD h)
      (B.range_ofContMDiffSection_le_range_littleBesovToDistribution φ _ p)

include hDe in
/-- **Solvability of real elliptic equations on the little Besov spaces.** For `t + m = s` and
`1 ≤ p ≤ ∞`, an element `f` of `b^t_{p,∞}(W)` is `D u` for some `u ∈ b^s_{p,∞}(V)` exactly when the
distributional section it represents vanishes at every dual-density test `ψ` of `W` with
`Dᵗ ψ = 0`. -/
theorem mem_range_littleBesovRealSectionPseudodifferentialCLM_iff (h : t + m = s)
    {f : B.littleBesovSpace φ t p} :
    f ∈ LinearMap.range (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le).toLinearMap ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
        (realSectionPseudodifferentialCLM D hD).densityTranspose ψ = 0 →
          B.besovToDistribution φ t p ∞ f ψ = 0 := by
  simpa using hDe.mem_range_iff_of_extendBundleDistributionCLM_real_apply_eq (S := f) hD
    (extendBundleDistributionCLM_littleBesovToDistribution_real A B φ p hD h.le)
    (B.littleBesovToDistribution_injective φ)
    (hDe.exists_littleBesovToDistribution_eq_real A B φ p hD h)

include hDe in
/-- **The cokernel of a real elliptic operator on the little Besov spaces** has the dimension of the
space of dual-density tests `ψ` of `W` with `Dᵗ ψ = 0`, as on the Besov spaces
(`finrank_quotient_range_besovRealSectionPseudodifferentialCLM`). -/
theorem finrank_quotient_range_littleBesovRealSectionPseudodifferentialCLM (h : t + m = s) :
    Module.finrank ℝ (B.littleBesovSpace φ t p ⧸
        LinearMap.range (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le).toLinearMap) =
      Module.finrank ℝ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker :=
  hDe.finrank_quotient_range_of_extendBundleDistributionCLM_real_apply_eq
    (X := A.littleBesovSpace φ s p) (Y := B.littleBesovSpace φ t p)
    (T := (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le).toLinearMap)
    (i := A.littleBesovToDistribution φ s p) (j := B.littleBesovToDistribution φ t p) hD
    (extendBundleDistributionCLM_littleBesovToDistribution_real A B φ p hD h.le)
    (B.littleBesovToDistribution_injective φ)
    (hDe.exists_littleBesovToDistribution_eq_real A B φ p hD h)
    (B.range_ofContMDiffSection_le_range_littleBesovToDistribution φ _ p)

end LittleBesov

end Fredholm

/-! ### The orthogonal complement of the kernel -/

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (φ : ContDiffBump (0 : CoordinateSpace n)) {m s t : ℝ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]

section Kernel

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) [Fact (1 ≤ q)]

include hDe in
/-- **The orthogonal complement of the kernel.** For a real elliptic operator `D`, the space
`B^s_{p,q}(V)` is the topological direct sum of the kernel of `D` and of the elements that are
orthogonal, for the `L²` pairing of a smooth fibre metric `g`, to every smooth solution of
`D v = 0`. -/
theorem isTopCompl_ker_besovRealSectionPseudodifferentialCLM (h : t + m ≤ s) :
    (A.besovRealSectionPseudodifferentialCLM B φ p q hD h).ker.IsTopCompl
      (⨅ v : LinearMap.ker D, (A.besovMetricPairing φ s p q g v).ker) := by
  have := hDe.finiteDimensional_ker_of_complexifyLinearMap hD
  rw [← hDe.map_ker_besovRealSectionPseudodifferentialCLM A B φ p q hD h]
  exact isTopCompl_map_iInf_ker fun _ _ ↦ (A.besovMetricPairing_self_eq_zero_iff φ g).1

include hDe in
/-- **The elliptic estimate orthogonal to the kernel.** Let `D` be a real elliptic operator of order
`m` and `t + m = s`. There is a constant `C` with `‖u‖_{B^s_{p,q}} ≤ C ‖D u‖_{B^t_{p,q}}` for every
`u ∈ B^s_{p,q}(V)` which is orthogonal, for the `L²` pairing of a smooth fibre metric `g`, to every
smooth solution of `D v = 0`. For `p = q = ∞` this is the Schauder estimate without lower-order term
in the Hölder–Zygmund norms. -/
theorem exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_of_orthogonal
    (h : t + m = s) :
    ∃ C > 0, ∀ u : A.besovSpace φ s p q,
      (∀ v, D v = 0 → A.besovMetricPairing φ s p q g v u = 0) →
        ‖u‖ ≤ C * ‖A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le u‖ := by
  obtain ⟨C, hC, hle⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem _
    (hDe.isFredholm_besovRealSectionPseudodifferentialCLM A B φ p q hD h).isClosed_range
    (hDe.isTopCompl_ker_besovRealSectionPseudodifferentialCLM φ p q A B g hD h.le)
  exact ⟨C, hC, fun u hu ↦ hle u ((Submodule.mem_iInf _).2 fun v ↦ hu v v.property)⟩

end Kernel

/-! ### Solvability with a formal adjoint -/

section FormalAdjoint

variable [MeasurableSpace M] [BorelSpace M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
  (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
  (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
  (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
  (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))

include hgW hDD' in
/-- Vanishing at the dual-density tests killed by the density transpose of `D` is orthogonality to
the smooth solutions of `D' w = 0`. -/
private theorem forall_densityTranspose_eq_zero_iff [Fact (1 ≤ q)] {f : B.besovSpace φ t p q} :
    (∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
        (realSectionPseudodifferentialCLM D hD).densityTranspose ψ = 0 →
          B.besovToDistribution φ t p q f ψ = 0) ↔
      ∀ w, D' w = 0 → B.besovMetricPairing φ t p q gW w f = 0 := by
  simp only [SquareChartPartition.besovMetricPairing_apply,
    ← densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE_eq_zero_iff
      (.ofInnerProductSpace 𝓘(ℝ, CoordinateSpace n) ∞ F V)
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner gW hgW hDD' hD]
  refine ⟨fun hf w ↦ hf _, fun hf ψ hψ ↦ ?_⟩
  -- Every dual-density test is `⟪w, ·⟫ ρ` for a smooth section `w`.
  obtain ⟨w, rfl⟩ := (dualDensityCLE gW riemannianDensitySection_ne_zero).surjective ψ
  obtain ⟨w, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) G W).surjective w
  exact hf w hψ

include hgW hDe hDD' in
/-- **Solvability on the Besov spaces through a formal adjoint.** Let `D : Γ(V) → Γ(W)` be a real
elliptic operator of order `m` between bundles with smooth Riemannian metrics over a compact
Riemannian manifold, and `D'` a formal adjoint of `D`. For `t + m = s` and all `1 ≤ p, q ≤ ∞`, an
element `f` of `B^t_{p,q}(W)` is `D u` for some `u ∈ B^s_{p,q}(V)` exactly when `∫ ⟪w, f⟫ dV = 0`
for every smooth section `w` with `D' w = 0`. -/
theorem mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint [Fact (1 ≤ q)]
    (h : t + m = s) {f : B.besovSpace φ t p q} :
    f ∈ (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).range ↔
      ∀ w, D' w = 0 → B.besovMetricPairing φ t p q gW w f = 0 :=
  (hDe.mem_range_besovRealSectionPseudodifferentialCLM_iff A B φ p q hD h).trans
    (forall_densityTranspose_eq_zero_iff φ p q B gW hgW hD hDD')

include hgW hDe hDD' in
/-- **Solvability on the little Besov spaces through a formal adjoint.** In the setting of
`mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, an element `f` of
`b^t_{p,∞}(W)` is `D u` for some `u ∈ b^s_{p,∞}(V)` exactly when `∫ ⟪w, f⟫ dV = 0` for every smooth
section `w` with `D' w = 0`. -/
theorem mem_range_littleBesovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint
    (h : t + m = s) {f : B.littleBesovSpace φ t p} :
    f ∈ LinearMap.range (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le).toLinearMap ↔
      ∀ w, D' w = 0 → B.besovMetricPairing φ t p ∞ gW w f = 0 :=
  (hDe.mem_range_littleBesovRealSectionPseudodifferentialCLM_iff A B φ p hD h).trans
    (forall_densityTranspose_eq_zero_iff φ p ∞ B gW hgW hD hDD')

include hgW hDe hDD' in
/-- **The solution orthogonal to the kernel.** In the setting of
`mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, if `f ∈ B^t_{p,q}(W)` is
orthogonal to the smooth solutions of `D' w = 0`, then `D u = f` has exactly one solution
`u ∈ B^s_{p,q}(V)` orthogonal, for the `L²` pairing of any smooth fibre metric `gV` on `V`, to the
smooth solutions of `D v = 0`. By
`exists_norm_le_mul_norm_besovRealSectionPseudodifferentialCLM_of_orthogonal`, it satisfies
`‖u‖ ≤ C ‖f‖` with a constant `C` independent of `f`. -/
theorem existsUnique_besovRealSectionPseudodifferentialCLM_eq [Fact (1 ≤ q)]
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V) (h : t + m = s)
    {f : B.besovSpace φ t p q}
    (hf : ∀ w, D' w = 0 → B.besovMetricPairing φ t p q gW w f = 0) :
    ∃! u : A.besovSpace φ s p q, A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le u = f ∧
      ∀ v, D v = 0 → A.besovMetricPairing φ s p q gV v u = 0 := by
  set T := A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le
  -- `D` maps the orthogonal complement of its kernel isomorphically onto its range, acting as `D`.
  let e := T.toLinearMap.kerComplementEquivRange
    (hDe.isTopCompl_ker_besovRealSectionPseudodifferentialCLM φ p q A B gV hD h.le).isCompl.symm
  have happ (x) : (e x : B.besovSpace φ t p q) = T x :=
    LinearMap.kerComplementEquivRange_apply_coe _ _ x
  obtain ⟨⟨u, hu⟩, huf, huniq⟩ := e.bijective.existsUnique
    ⟨f, (hDe.mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint φ p q A B gW hgW
      hD hDD' h).2 hf⟩
  refine ⟨u, ⟨(happ _).symm.trans (congrArg Subtype.val huf), ?_⟩, fun u' hu' ↦ ?_⟩
  · simpa [Submodule.mem_iInf] using hu
  · exact congrArg Subtype.val (huniq ⟨u', by simpa [Submodule.mem_iInf] using hu'.2⟩
      (Subtype.ext ((happ _).trans hu'.1)))

include hgW hDe hDD' in
/-- **The solution orthogonal to the kernel on the little Besov spaces.** In the setting of
`mem_range_littleBesovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint`, if
`f ∈ b^t_{p,∞}(W)` is orthogonal to the smooth solutions of `D' w = 0`, then `D u = f` has exactly
one solution `u ∈ b^s_{p,∞}(V)` orthogonal, for the `L²` pairing of any smooth fibre metric `gV` on
`V`, to the smooth solutions of `D v = 0`. -/
theorem existsUnique_littleBesovRealSectionPseudodifferentialCLM_eq
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V) (h : t + m = s)
    {f : B.littleBesovSpace φ t p}
    (hf : ∀ w, D' w = 0 → B.besovMetricPairing φ t p ∞ gW w f = 0) :
    ∃! u : A.littleBesovSpace φ s p,
      A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le u = f ∧
        ∀ v, D v = 0 → A.besovMetricPairing φ s p ∞ gV v u = 0 := by
  -- The solution in `B^s_{p,∞}` lies in `b^s_{p,∞}`, by little Besov elliptic regularity.
  obtain ⟨u, ⟨huf, hu⟩, huniq⟩ :=
    hDe.existsUnique_besovRealSectionPseudodifferentialCLM_eq φ p ∞ A B gW hgW hD hDD' gV h hf
  have hmem : u ∈ A.littleBesovSpace φ s p := by
    have hf' := (B.mem_littleBesovSpace_iff_memLittleBesov φ).1 f.property
    rw [← huf, SquareChartPartition.besovToDistribution_besovRealSectionPseudodifferentialCLM,
      hDe.memLittleBesov_extendBundleDistributionCLM_real_iff A B hD h] at hf'
    exact (A.mem_littleBesovSpace_iff_memLittleBesov φ).2 hf'
  have hcoe (u' : A.littleBesovSpace φ s p) :
      (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le u' : B.besovSpace φ t p ∞) =
        A.besovRealSectionPseudodifferentialCLM B φ p ∞ hD h.le u' :=
    SquareChartPartition.coe_littleBesovRealSectionPseudodifferentialCLM_apply A B hD h.le u'
  have hu₀ : A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h.le ⟨u, hmem⟩ = f := by
    apply Subtype.ext
    rw [hcoe]
    exact huf
  refine ⟨⟨u, hmem⟩, ⟨hu₀, hu⟩, ?_⟩
  rintro u' ⟨hu'f, hu'⟩
  apply Subtype.ext
  apply huniq
  refine ⟨?_, hu'⟩
  rw [← hcoe, hu'f]

include hgW hDe hDD' in
/-- **The Fredholm alternative on the Besov spaces.** Let `D : Γ(V) → Γ(W)` be a real elliptic
operator of order `m` with formal adjoint `D'`. Then `B^t_{p,q}(W) = D B^s_{p,q}(V) ⊕ ker D'`
topologically, for `t + m = s` and all `1 ≤ p, q ≤ ∞`, where `ker D'` consists of smooth
sections. -/
theorem isTopCompl_range_besovRealSectionPseudodifferentialCLM_of_isFormalAdjoint [Fact (1 ≤ q)]
    (h : t + m = s) :
    (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).range.IsTopCompl
      ((LinearMap.ker D').map (B.besovOfContMDiffSection φ t p q)) := by
  -- `w ↦ ⟪w, ·⟫ ρ` embeds the kernel of `D'` in that of `Dᵗ`, which is finite-dimensional.
  have := hDe.finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM hD
  let J := (dualDensityCLE gW (I := 𝓘(ℝ, CoordinateSpace n))
    riemannianDensitySection_ne_zero).toLinearEquiv.toLinearMap ∘ₗ
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) G W).toLinearMap
  have hJ : Function.Injective J :=
    (dualDensityCLE gW riemannianDensitySection_ne_zero).injective.comp
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) G W).injective
  have : FiniteDimensional ℝ (LinearMap.ker D') :=
    Module.Finite.of_injective (J.restrict
        (q := (realSectionPseudodifferentialCLM D hD).densityTranspose.ker) fun w hw ↦
        (densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE_eq_zero_iff
          (.ofInnerProductSpace 𝓘(ℝ, CoordinateSpace n) ∞ F V)
          ContMDiffRiemannianMetric.ofInnerProductSpace_inner gW hgW hDD' hD w).2 hw)
      fun _ _ hvw ↦ Subtype.ext (hJ (congrArg Subtype.val hvw))
  have hrange : (A.besovRealSectionPseudodifferentialCLM B φ p q hD h.le).range =
      ⨅ w : LinearMap.ker D', (B.besovMetricPairing φ t p q gW w).ker := by
    ext f
    rw [hDe.mem_range_besovRealSectionPseudodifferentialCLM_iff_of_isFormalAdjoint φ p q A B gW hgW
      hD hDD' h, Submodule.mem_iInf]
    exact ⟨fun hf w ↦ hf w w.property, fun hf w hw ↦ hf ⟨w, hw⟩⟩
  rw [hrange]
  exact (isTopCompl_map_iInf_ker
    fun _ _ ↦ (B.besovMetricPairing_self_eq_zero_iff φ gW).1).symm

end FormalAdjoint

end TauCeti.IsSectionClassicalElliptic
