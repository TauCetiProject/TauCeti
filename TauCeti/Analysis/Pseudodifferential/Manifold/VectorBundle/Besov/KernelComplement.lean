/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GeneralizedInverse

/-!
# Elliptic estimates without lower-order term on the Besov and Hölder–Zygmund spaces

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `E` and `F` smooth complex
vector bundles over `M`, and `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator of
order `m` (`TauCeti.IsSectionClassicalElliptic`). On the Besov spaces `B^s_{p,q}` the elliptic
estimate bounds `u` by `P u` and a lower-order norm of `u`. The lower-order term cannot be dropped
in general, since `P` may have a kernel. This file removes it on complements of the kernel, for
every real `s` and all `1 ≤ p, q ≤ ∞`. The case `p = q = ∞` is that of the Hölder–Zygmund spaces.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`. The first three concern the
transpose `T ↦ T ∘ P` on functionals on the tests of `F`, and a complement `D` of the range of `P`
in `Γ(F)`. If `Q` is a formal adjoint of `P`, then `D` can be the kernel of `Q`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`).

* `exists_norm_le_mul_norm_besovSectionPseudodifferentialDualCLM_of_forall_mem_eq_zero`:
  `‖T‖_{B^s_{p,q}} ≤ C ‖T ∘ P‖_{B^{s - m}_{p,q}}` for every `T` vanishing on `D`.
* `existsUnique_besovSectionPseudodifferentialDualCLM_eq`: if `S ∈ B^{s - m}_{p,q}` vanishes on the
  smooth solutions of `P v = 0`, then `T ∘ P = S` has exactly one solution `T ∈ B^s_{p,q}` which
  vanishes on `D`.
* `existsUnique_littleBesovSectionPseudodifferentialDualCLM_eq`: the same on the little Besov
  spaces `b^s_{p,∞}`.
* `exists_norm_le_mul_norm_besovSectionPseudodifferentialCLM_of_forall_eq_zero`: for the action of
  `P` on distributional sections of `E`, `‖u‖_{B^s_{p,q}} ≤ C ‖P u‖_{B^{s - m}_{p,q}}` for every `u`
  orthogonal to the smooth solutions of `P v = 0`, for a Riemannian metric on `M` and a Hermitian
  metric on `E`.

## The argument

A generalized inverse `G` of `P` with kernel `D` is a classical pseudodifferential operator of order
`-m` (`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GeneralizedInverse`), so
it is bounded on the Besov scales. A functional `T` vanishing on `D` is `(T ∘ P) ∘ G`, and a
distributional section `u` orthogonal to the kernel of `P` is `G (P u)` for a suitable `G`. This
uses neither the compactness of inclusions between Besov spaces nor the density of the smooth
sections, which fails when `p` or `q` is infinite.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §19.2
  (elliptic operators on a compact manifold without boundary).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces and the mapping theorem on them).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {D : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-! ### Transposes of elliptic operators -/

namespace IsSectionClassicalElliptic

open BundleTest SquareChartPartition

section Dual

variable [NeZero n] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hD : IsCompl (LinearMap.range P) D)

include hPe hD

omit [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **The elliptic estimate on the Besov spaces without lower-order term.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`, and `D` a complement of its range in `Γ(F)`, for instance the kernel of a formal adjoint
of `P`. For every real `s` and all `1 ≤ p, q ≤ ∞` there is `C > 0` with
`‖T‖_{B^s_{p,q}} ≤ C ‖T ∘ P‖_{B^{s - m}_{p,q}}` for every `T ∈ B^s_{p,q}` vanishing on `D`. For
`p = q = ∞` this is the Schauder estimate in the Hölder–Zygmund norms. -/
theorem exists_norm_le_mul_norm_besovSectionPseudodifferentialDualCLM_of_forall_mem_eq_zero :
    ∃ C > 0, ∀ T : A.besovSpace φ s p q,
      (∀ v ∈ D, A.besovToDistribution φ s p q T
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0) →
      ‖T‖ ≤ C * ‖A.besovSectionPseudodifferentialDualCLM B φ s p q hP T‖ := by
  obtain ⟨G, hG, rfl, -, hGPG, -, -⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq hP hD
  have hs : s ≤ s - m - -m := by linarith
  -- The transpose of the generalized inverse `G` is bounded, and `T = (T ∘ P) ∘ G`.
  set L := A.besovInclusion φ p hs le_rfl ∘L
    B.besovSectionPseudodifferentialDualCLM A φ (s - m) p q hG
  obtain ⟨C, hC, hLC⟩ := L.bound
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hLT : L (A.besovSectionPseudodifferentialDualCLM B φ s p q hP T) = T :=
    A.besovToDistribution_injective φ <| by
      simpa [L] using
        sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq hP hG hGPG
          fun v hv ↦ hT v hv
  simpa only [hLT] using hLC (A.besovSectionPseudodifferentialDualCLM B φ s p q hP T)

omit [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **Unique solvability on the Besov spaces.** On a compact manifold of positive dimension, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and `D` a
complement of its range in `Γ(F)`. If `S ∈ B^{s - m}_{p,q}` vanishes on the smooth solutions of
`P v = 0`, there is exactly one `T ∈ B^s_{p,q}` with `T ∘ P = S` vanishing on `D`. -/
theorem existsUnique_besovSectionPseudodifferentialDualCLM_eq
    {S : B.besovSpace φ (s - m) p q}
    (hS : ∀ v, P v = 0 → B.besovToDistribution φ (s - m) p q S
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0) :
    ∃! T : A.besovSpace φ s p q, A.besovSectionPseudodifferentialDualCLM B φ s p q hP T = S ∧
      ∀ v ∈ D, A.besovToDistribution φ s p q T
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0 := by
  obtain ⟨G, hG, hGD, hPGP, -, -, -⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq hP hD
  have hs : s ≤ s - m - -m := by linarith
  -- The solution is `T = S ∘ G`, for the generalized inverse `G` of `P` with kernel `D`.
  set T₀ := A.besovInclusion φ p hs le_rfl
    (B.besovSectionPseudodifferentialDualCLM A φ (s - m) p q hG S)
  have hPT₀ : A.besovSectionPseudodifferentialDualCLM B φ s p q hP T₀ = S :=
    B.besovToDistribution_injective φ <| by
      simpa [T₀] using
        sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq hG hP hPGP
          hS
  have hT₀D : ∀ v ∈ D, A.besovToDistribution φ s p q T₀
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0 := fun v hv ↦ by
    rw [← hGD] at hv
    simp [T₀, LinearMap.mem_ker.1 hv]
  refine ⟨T₀, ⟨hPT₀, hT₀D⟩, fun T ⟨hT, hTD⟩ ↦ ?_⟩
  obtain ⟨C, -, hC⟩ :=
    exists_norm_le_mul_norm_besovSectionPseudodifferentialDualCLM_of_forall_mem_eq_zero A B φ s p q
      hP hPe hD
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  simpa [hT, hPT₀] using hC (T - T₀) fun v hv ↦ by simp [hTD v hv, hT₀D v hv]

omit [Fact (1 ≤ q)] [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **Unique solvability on the little Besov spaces.** The solution of
`existsUnique_besovSectionPseudodifferentialDualCLM_eq` lies in the little Besov space `b^s_{p,∞}`
when the right side lies in `b^{s - m}_{p,∞}`. For `p = ∞` these are the little Hölder–Zygmund
spaces. -/
theorem existsUnique_littleBesovSectionPseudodifferentialDualCLM_eq
    {S : B.littleBesovSpace φ (s - m) p}
    (hS : ∀ v, P v = 0 → B.besovToDistribution φ (s - m) p ∞ S
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0) :
    ∃! T : A.littleBesovSpace φ s p,
      A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP T = S ∧
        ∀ v ∈ D, A.besovToDistribution φ s p ∞ T
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F v) = 0 := by
  obtain ⟨T, ⟨hT, hTD⟩, hT'⟩ :=
    existsUnique_besovSectionPseudodifferentialDualCLM_eq A B φ s p ∞ hP hPe hD hS
  obtain ⟨G, hG, hGD, -, hGPG, -, -⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq hP hD
  -- `T = (T ∘ P) ∘ G = S ∘ G` for the generalized inverse `G` of `P` with kernel `D`.
  have hTG := sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq hP
    hG hGPG fun v hv ↦ hTD v (hGD ▸ hv)
  have hTl : T ∈ A.littleBesovSpace φ s p := by
    rw [A.mem_littleBesovSpace_iff_memLittleBesov φ, ← hTG,
      ← besovToDistribution_besovSectionPseudodifferentialDualCLM A B φ hP, hT]
    exact (((B.mem_littleBesovSpace_iff_memLittleBesov φ).1
      S.property).sectionPseudodifferentialDualCLM B A φ hG).mono (by linarith)
  refine ⟨⟨T, hTl⟩, ⟨Subtype.ext ?_, hTD⟩, fun T' h ↦ Subtype.ext (hT' T' ⟨?_, h.2⟩)⟩
  · rwa [coe_littleBesovSectionPseudodifferentialDualCLM_apply]
  · rw [← coe_littleBesovSectionPseudodifferentialDualCLM_apply, h.1]

end Dual

/-! ### Elliptic operators on distributional sections -/

section Distribution

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hgE : ∀ x (v w : E x), gE.inner x (Complex.I • v) (Complex.I • w) = gE.inner x v w)

-- A smooth Riemannian metric on `M` is continuous.
local instance instIsContinuousRiemannianBundleTangentSpaceBesovKernelComplement :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

variable [NeZero n] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)

include hgE hPe in
/-- **The elliptic estimate for distributional sections on the orthogonal complement of the
kernel.** On a compact Riemannian manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`, and `gE` a smooth fibre metric of `E`
invariant under multiplication by `i`. For every real `s` and all `1 ≤ p, q ≤ ∞` there is `C > 0`
with `‖u‖_{B^s_{p,q}} ≤ C ‖P u‖_{B^{s - m}_{p,q}}` for every distributional section `u ∈ B^s_{p,q}`
which is orthogonal to the smooth solutions `v` of `P v = 0`, that is, vanishes at the dual-density
tests `⟪v, ·⟫ ρ` for the Riemannian density `ρ`. For `p = q = ∞` this is the Schauder estimate in
the Hölder–Zygmund norms. -/
theorem exists_norm_le_mul_norm_besovSectionPseudodifferentialCLM_of_forall_eq_zero :
    ∃ C > 0, ∀ u : A.besovSpace φ s p q,
      (∀ v, P v = 0 → A.besovToDistribution φ s p q u (dualDensityCLE gE
        riemannianDensitySection_ne_zero (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v)) = 0) →
      ‖u‖ ≤ C * ‖A.besovSectionPseudodifferentialCLM B φ s p q hP u‖ := by
  -- A generalized inverse `G` of `P` with `G (P u) = u` for the `u` in question.
  obtain ⟨D, hD⟩ := (LinearMap.range P).exists_isCompl
  obtain ⟨G, hG, -, -, -, hGPu⟩ :=
    hPe.exists_forall_extendBundleDistributionCLM_comp_eq_self gE hgE hP hD
  have hs : s ≤ s - m - -m := by linarith
  set L := A.besovInclusion φ p hs le_rfl ∘L
    B.besovSectionPseudodifferentialCLM A φ (s - m) p q hG
  obtain ⟨C, hC, hLC⟩ := L.bound
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hLu : L (A.besovSectionPseudodifferentialCLM B φ s p q hP u) = u :=
    A.besovToDistribution_injective φ <| by simpa [L] using hGPu _ hu
  simpa only [hLu] using hLC (A.besovSectionPseudodifferentialCLM B φ s p q hP u)

end Distribution

end IsSectionClassicalElliptic

end TauCeti
