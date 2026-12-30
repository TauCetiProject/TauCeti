/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GeneralizedInverse
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich

/-!
# Elliptic operators on tests, and their transposes on functionals

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, let `E` and `F` be smooth
complex vector bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). Since `M` is
compact, the tests of `E` are the smooth sections, and `P` acts continuously on them
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`). This file proves that this action is a Fredholm
operator. Its transpose `T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) maps the
real functionals on the tests of `F` to those on the tests of `E`. The file determines the kernel,
the range, the cokernel and the index of the transpose from the operator on smooth sections, and
transfers the results to spaces of functionals adapted to the regularity of `P`. No metric, no
measure and no formal adjoint is chosen.

This is the analogue, for the transpose, of the comparison for the action of `P` on distributional
sections in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution`.

## Main results

The results are in the namespace `TauCeti.IsSectionClassicalElliptic`, except for the second one,
which is in `TauCeti.BundleTest` and holds without ellipticity.

* `isFredholm_sectionPseudodifferentialCLM`: `P` is a Fredholm operator on smooth sections, with
  their `C^∞` topology.
* `index_sectionPseudodifferentialCLM`: its index over `ℝ` is twice the index of `P` over `ℂ`.
* `mem_range_sectionPseudodifferentialDualCLM_iff`: **solvability**. A functional `S` on the tests
  of `E` is `T ∘ P` for a functional `T` on the tests of `F` exactly when `S v = 0` for every smooth
  solution `v` of `P v = 0`.
* `finrank_ker_sectionPseudodifferentialDualCLM`: the kernel of the transpose has the real dimension
  of the cokernel `Γ(F) ⧸ P Γ(E)` of `P` on smooth sections.
* `finrank_quotient_range_sectionPseudodifferentialDualCLM`: the cokernel of the transpose has the
  real dimension of the kernel of `P` on smooth sections.
* `index_sectionPseudodifferentialDualCLM`: the index of the transpose is `-2` times the index of
  `P` on smooth sections. The factor `2` is `dim_ℝ ℂ`: the functionals are real, while the index on
  smooth sections counts complex dimensions.
* `isFredholm_of_sectionPseudodifferentialDualCLM_apply_eq`: a bounded operator `L : X → Y` between
  Banach spaces of functionals on the tests of `F` and `E` which is given by `T ↦ T ∘ P` is
  Fredholm, if `Y` contains the smooth functionals and `T ∘ P ∈ Y` implies `T ∈ X`.
* `mem_range_iff_of_sectionPseudodifferentialDualCLM_apply_eq`,
  `finrank_ker_of_sectionPseudodifferentialDualCLM_apply_eq`,
  `finrank_quotient_range_of_sectionPseudodifferentialDualCLM_apply_eq`,
  `index_of_sectionPseudodifferentialDualCLM_apply_eq`: solvability, the dimensions of the kernel
  and the cokernel, and the index for such an `L`.

## The argument

A generalized inverse `G : Γ(F) → Γ(E)` of `P` is a classical pseudodifferential operator
(`exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq`), so it acts continuously on
tests. The operators `G ∘ P - 1` and `P ∘ G - 1` take values in the kernels of `P` and `G`, which
are finite-dimensional. So `G` is a continuous quasi-inverse of `P`, and `P` is Fredholm. The
kernel, the cokernel and the index of the transpose are then those of the transpose of a Fredholm
operator between topological vector spaces (`TauCeti.Analysis.Fredholm.Transpose`). If `S` vanishes
on the kernel of `P`, then `S = (S ∘ G) ∘ P`, which gives solvability.

For the transfer to spaces of functionals, let `Q` be a parametrix of `P`. Then
`S = (S ∘ Q) ∘ P - S ∘ (Q ∘ P - 1)` for every `S`, and `Q ∘ P - 1` has order `-∞`, so the last term
is smooth. So the hypotheses of the comparison of kernels, cokernels and indices in
`TauCeti.Algebra.Module.LinearMap.Index` hold. No density of smooth functionals is needed.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §19.2
  (elliptic operators on a compact manifold without boundary).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the range of an elliptic operator on a compact manifold and the kernel of its adjoint).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

/-! ### The operator on tests -/

/-- On a compact manifold, the action of `P` on tests is the action on smooth sections. -/
private theorem sectionPseudodifferentialCLM_toLinearMap_eq_arrowCongr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).toLinearMap =
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).arrowCongr
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F) (P.restrictScalars ℝ) := by
  ext Φ : 1
  obtain ⟨u, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).surjective Φ
  simp

/-- The kernel of `P` on tests is the kernel of `P` on smooth sections. -/
private theorem ker_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).ker = (LinearMap.ker (P.restrictScalars ℝ)).map
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).toLinearMap := by
  rw [sectionPseudodifferentialCLM_toLinearMap_eq_arrowCongr hP, LinearEquiv.ker_arrowCongr]

/-- An operator with values in the kernel of `P`, for finite-dimensional `ker P`, has finite range
on tests. -/
private theorem hasFiniteRange_of_sectionPseudodifferentialCLM_comp_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) [FiniteDimensional ℂ (LinearMap.ker P)]
    {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X →ₗ[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) V E}
    (hf : (sectionPseudodifferentialCLM P hP).toLinearMap ∘ₗ f = 0) : f.HasFiniteRange := by
  have : FiniteDimensional ℝ (LinearMap.ker (P.restrictScalars ℝ)) :=
    Module.Finite.trans (R := ℝ) ℂ (LinearMap.ker P)
  have : FiniteDimensional ℝ (sectionPseudodifferentialCLM P hP).ker := by
    rw [ker_sectionPseudodifferentialCLM hP]
    infer_instance
  have hle : LinearMap.range f ≤ (sectionPseudodifferentialCLM P hP).ker :=
    LinearMap.range_le_ker_iff.2 hf
  have := Submodule.finiteDimensional_of_le hle
  exact LinearMap.hasFiniteRange_iff_range.2 (Module.Finite.iff_fg.1 this)

namespace BundleTest

/-- **The index on tests** of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` over a
compact manifold is twice its index `dim ker P - dim (Γ(F) ⧸ P Γ(E))` on smooth sections. The factor
`2` is `dim_ℝ ℂ`: tests form a real vector space, while `P.index` counts complex dimensions. -/
theorem index_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialCLM P hP).index = 2 * P.index := by
  rw [ContinuousLinearMap.index_def, sectionPseudodifferentialCLM_toLinearMap_eq_arrowCongr hP,
    LinearMap.index_arrowCongr, LinearMap.index_restrictScalars, Complex.finrank_real_complex,
    Nat.cast_two]

end BundleTest

/-- The transpose on functionals with the topology of compact convergence is the transpose on the
strong dual. -/
private theorem sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap =
      (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {K : Set (BundleTest 𝓘(ℝ, CoordinateSpace n) W F) | IsCompact K}).arrowCongr
      (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {K : Set (BundleTest 𝓘(ℝ, CoordinateSpace n) V E) | IsCompact K})
      (ContinuousLinearMap.precomp ℝ (sectionPseudodifferentialCLM P hP)).toLinearMap := by
  ext T Φ
  simp

namespace IsSectionClassicalElliptic

variable [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

/-- **Elliptic operators are Fredholm on smooth sections.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. Its action on
tests, that is, on smooth sections with their `C^∞` topology, is a Fredholm operator: besides the
finite dimension of the kernel and the cokernel, its range is closed, and it is an open map onto its
range. -/
theorem isFredholm_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionPseudodifferentialCLM P hP).IsFredholm := by
  obtain ⟨D, hD⟩ := (LinearMap.range P).exists_isCompl
  obtain ⟨G, hG, hGD, hPGP, hGPG, -, -⟩ :=
    hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq hP hD
  have := hPe.finiteDimensional_ker hP
  have := hPe.finiteDimensional_coker hP
  have : FiniteDimensional ℂ (LinearMap.ker G) :=
    hGD ▸ (Submodule.quotientEquivOfIsCompl _ D hD).finiteDimensional
  -- The generalized inverse `G` is a quasi-inverse: `G ∘ P - 1` takes values in `ker P`, and
  -- `P ∘ G - 1` takes values in `ker G`.
  refine .of_isQuasiInverse (v := sectionPseudodifferentialCLM G hG)
    ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
  · refine hasFiniteRange_of_sectionPseudodifferentialCLM_comp_eq_zero hP ?_
    ext Φ : 1
    obtain ⟨u, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).surjective Φ
    have h : P (G (P u)) = P u := LinearMap.congr_fun hPGP u
    simp [h]
  · refine hasFiniteRange_of_sectionPseudodifferentialCLM_comp_eq_zero hG ?_
    ext Φ : 1
    obtain ⟨u, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) W F).surjective Φ
    have h : G (P (G u)) = G u := LinearMap.congr_fun hGPG u
    simp [h]

/-! ### All functionals -/

/-- **Solvability for the transpose of an elliptic operator.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. A functional
`S` on the tests of `E` is `T ∘ P` for a functional `T` on the tests of `F` exactly when `S v = 0`
for every smooth solution `v` of `P v = 0`. These `v` form a finite-dimensional space
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker`). -/
theorem mem_range_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ} :
    S ∈ LinearMap.range (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap ↔
      ∀ v, P v = 0 → S (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0 := by
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨T, rfl⟩ v hv
    simp [hv]
  · obtain ⟨D, hD⟩ := (LinearMap.range P).exists_isCompl
    obtain ⟨G, hG, -, hPGP, -, -, -⟩ :=
      hPe.exists_mem_sectionClassicalPseudodifferentialOperators_comp_comp_eq hP hD
    -- `S = (S ∘ G) ∘ P` for a generalized inverse `G` of `P`.
    exact ⟨sectionPseudodifferentialDualCLM G hG S,
      sectionPseudodifferentialDualCLM_sectionPseudodifferentialDualCLM_of_comp_comp_eq hG hP hPGP
        hS⟩

/-- **The kernel of the transpose of an elliptic operator is finite-dimensional**, on the
functionals on tests over a compact manifold of positive dimension. -/
theorem finiteDimensional_ker_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ
      (LinearMap.ker (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap) := by
  have h := hPe.isFredholm_sectionPseudodifferentialCLM hP
  have := h.finite_coker
  have := (ContinuousLinearMap.kerPrecompEquivKerDualMap _ h.isClosed_range).symm.finiteDimensional
  rw [sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr hP, LinearEquiv.ker_arrowCongr]
  infer_instance

/-- **The dimension of the kernel of the transpose.** On a compact manifold of positive dimension,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The space of functionals
`T` on the tests of `F` with `T ∘ P = 0` has the real dimension of the cokernel `Γ(F) ⧸ P Γ(E)` of
`P` on smooth sections. -/
theorem finrank_ker_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (LinearMap.ker (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap) =
      Module.finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) := by
  have h := hPe.isFredholm_sectionPseudodifferentialCLM hP
  have := h.finite_coker
  rw [sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr hP, LinearEquiv.ker_arrowCongr,
    LinearEquiv.finrank_map_eq,
    ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range _ h.isClosed_range,
    sectionPseudodifferentialCLM_toLinearMap_eq_arrowCongr hP,
    LinearMap.finrank_quotient_range_arrowCongr]
  rfl

/-- **The cokernel of the transpose of an elliptic operator is finite-dimensional**, on the
functionals on tests over a compact manifold of positive dimension. -/
theorem finiteDimensional_quotient_range_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ ((BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ) ⧸
      LinearMap.range (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap) := by
  have h := hPe.isFredholm_sectionPseudodifferentialCLM hP
  have := h.finite_ker
  have := (ContinuousLinearMap.cokerPrecompEquivCokerDualMap h).symm.finiteDimensional
  rw [sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr hP]
  exact Module.Finite.equiv
    (Submodule.Quotient.equiv _ _ _ (LinearEquiv.range_arrowCongr _ _ _).symm)

/-- **The dimension of the cokernel of the transpose.** On a compact manifold of positive dimension,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The cokernel of
`T ↦ T ∘ P`, on the functionals on tests, has the real dimension of the space of smooth solutions of
`P v = 0`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_sectionPseudodifferentialDualCLM_iff` are
independent. -/
theorem finrank_quotient_range_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ ((BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ) ⧸
      LinearMap.range (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker P) := by
  rw [sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr hP,
    LinearMap.finrank_quotient_range_arrowCongr, ContinuousLinearMap.finrank_quotient_range_precomp
      (hPe.isFredholm_sectionPseudodifferentialCLM hP),
    ker_sectionPseudodifferentialCLM hP, LinearEquiv.finrank_map_eq]
  rfl

/-- **The index of the transpose of an elliptic operator.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The index of
`T ↦ T ∘ P`, on the functionals on tests, is `-2` times the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth sections. The factor `2` is `dim_ℝ ℂ`: the
functionals form a real vector space, while `P.index` counts complex dimensions. -/
theorem index_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap.index = -2 * P.index := by
  rw [sectionPseudodifferentialDualCLM_toLinearMap_eq_arrowCongr hP, LinearMap.index_arrowCongr,
    ← ContinuousLinearMap.index_def,
    ContinuousLinearMap.index_precomp (hPe.isFredholm_sectionPseudodifferentialCLM hP),
    index_sectionPseudodifferentialCLM hP, neg_mul]

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- **The transpose of an elliptic operator is surjective modulo smooth functionals.** On a compact
manifold, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator, and let `N` be
a space of functionals on the tests of `E` containing those with empty singular support. Every
functional on the tests of `E` is the sum of `T ∘ P`, for a functional `T` on the tests of `F`, and
an element of `N`. -/
theorem range_sectionPseudodifferentialDualCLM_sup_eq_top
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {N : Submodule ℝ (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ)}
    (hN : ∀ S, singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅ → S ∈ N) :
    LinearMap.range (sectionPseudodifferentialDualCLM (G := ℝ) P hP).toLinearMap ⊔ N = ⊤ := by
  obtain ⟨Q, hQ, -, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hQP
  refine eq_top_iff.2 fun S _ ↦ ?_
  -- `S = (S ∘ Q) ∘ P - S ∘ (Q ∘ P - 1)`, where the second term is smooth.
  rw [eq_sectionPseudodifferentialDualCLM_comp_sub hQ hP hR S]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right (hN _
      (singularSupport_sectionPseudodifferentialDualCLM_eq_empty hR hQP S)))

/-! ### Spaces of functionals adapted to the regularity of the operator -/

section Comparison

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {L : X →ₗ[ℝ] Y} {i : X →ₗ[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
  {j : Y →ₗ[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ}

/-- **Solvability for the transpose in a space of functionals.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator, and let
`L : X → Y` be given by `T ↦ T ∘ P`, for linear maps `i` and `j` from `X` and `Y` to the functionals
on the tests of `F` and `E`, with `j` injective. If every functional `T` with `T ∘ P ∈ Y` lies in
`X`, then `S ∈ Y` is in the range of `L` exactly when it vanishes at every smooth solution `v` of
`P v = 0`. -/
theorem mem_range_iff_of_sectionPseudodifferentialDualCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hL : ∀ x, sectionPseudodifferentialDualCLM P hP (i x) = j (L x))
    (hj : Function.Injective j)
    (hreg : ∀ T y, sectionPseudodifferentialDualCLM P hP T = j y → ∃ x, i x = T) {S : Y} :
    S ∈ LinearMap.range L ↔
      ∀ v, P v = 0 → j S (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0 := by
  rw [← hPe.mem_range_sectionPseudodifferentialDualCLM_iff hP, ← Submodule.mem_comap,
    LinearMap.comap_range_eq_range_of_regularity hL hj hreg]

/-- **The kernel of the transpose in a space of functionals.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator, and let
`L : X → Y` be given by `T ↦ T ∘ P`, for injective linear maps `i` and `j` from `X` and `Y` to the
functionals on the tests of `F` and `E`. If every functional `T` with `T ∘ P ∈ Y` lies in `X`, then
the kernel of `L` has the real dimension of the cokernel `Γ(F) ⧸ P Γ(E)` of `P` on smooth
sections. -/
theorem finrank_ker_of_sectionPseudodifferentialDualCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hL : ∀ x, sectionPseudodifferentialDualCLM P hP (i x) = j (L x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ T y, sectionPseudodifferentialDualCLM P hP T = j y → ∃ x, i x = T) :
    Module.finrank ℝ (LinearMap.ker L) =
      Module.finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) :=
  (LinearMap.kerEquivOfRegularity hL hi hj hreg).finrank_eq.trans
    (hPe.finrank_ker_sectionPseudodifferentialDualCLM hP)

/-- **The cokernel of the transpose in a space of functionals.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator, and let
`L : X → Y` be given by `T ↦ T ∘ P`, for linear maps `i` and `j` from `X` and `Y` to the functionals
on the tests of `F` and `E`, with `j` injective. If `Y` contains the functionals with empty singular
support, and every functional `T` with `T ∘ P ∈ Y` lies in `X`, then the cokernel of `L` has the
real dimension of the space of smooth solutions of `P v = 0`. -/
theorem finrank_quotient_range_of_sectionPseudodifferentialDualCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hL : ∀ x, sectionPseudodifferentialDualCLM P hP (i x) = j (L x))
    (hj : Function.Injective j)
    (hreg : ∀ T y, sectionPseudodifferentialDualCLM P hP T = j y → ∃ x, i x = T)
    (hsmooth : ∀ S, singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅ → S ∈ LinearMap.range j) :
    Module.finrank ℝ (Y ⧸ LinearMap.range L) = Module.finrank ℝ (LinearMap.ker P) :=
  (LinearMap.cokerEquivOfRegularity hL hj hreg
    (hPe.range_sectionPseudodifferentialDualCLM_sup_eq_top hP hsmooth)).finrank_eq.trans
    (hPe.finrank_quotient_range_sectionPseudodifferentialDualCLM hP)

/-- **The index of the transpose in a space of functionals.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator, and let
`L : X → Y` be given by `T ↦ T ∘ P`, for injective linear maps `i` and `j` from `X` and `Y` to the
functionals on the tests of `F` and `E`. If `Y` contains the functionals with empty singular
support, and every functional `T` with `T ∘ P ∈ Y` lies in `X`, then the index of `L` is `-2` times
the index of `P` on smooth sections. The factor `2` is `dim_ℝ ℂ`. -/
theorem index_of_sectionPseudodifferentialDualCLM_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hL : ∀ x, sectionPseudodifferentialDualCLM P hP (i x) = j (L x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ T y, sectionPseudodifferentialDualCLM P hP T = j y → ∃ x, i x = T)
    (hsmooth : ∀ S, singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅ → S ∈ LinearMap.range j) :
    L.index = -2 * P.index :=
  (LinearMap.index_eq_of_regularity hL hi hj hreg
    (hPe.range_sectionPseudodifferentialDualCLM_sup_eq_top hP hsmooth)).trans
    (hPe.index_sectionPseudodifferentialDualCLM hP)

end Comparison

/-- **Transposes of elliptic operators are Fredholm between spaces adapted to their regularity.** On
a compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator, and let `i` and `j` be injective linear maps from Banach spaces `X` and
`Y` to the functionals on the tests of `F` and `E`. Let `L : X → Y` be a bounded operator given by
`T ↦ T ∘ P`. If `Y` contains the functionals with empty singular support, and every functional `T`
with `T ∘ P ∈ Y` lies in `X`, then `L` is Fredholm. Smooth functionals need not be dense in `Y`. -/
theorem isFredholm_of_sectionPseudodifferentialDualCLM_apply_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {L : X →L[ℝ] Y} {i : X →ₗ[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {j : Y →ₗ[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ}
    (hL : ∀ x, sectionPseudodifferentialDualCLM P hP (i x) = j (L x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ T y, sectionPseudodifferentialDualCLM P hP T = j y → ∃ x, i x = T)
    (hsmooth : ∀ S, singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅ → S ∈ LinearMap.range j) :
    L.IsFredholm := by
  have := hPe.finiteDimensional_ker_sectionPseudodifferentialDualCLM hP
  have := hPe.finiteDimensional_quotient_range_sectionPseudodifferentialDualCLM hP
  have hsup := hPe.range_sectionPseudodifferentialDualCLM_sup_eq_top hP hsmooth
  exact .of_finite_ker_coker L (LinearMap.kerEquivOfRegularity hL hi hj hreg).symm.finiteDimensional
    (LinearMap.cokerEquivOfRegularity hL hj hreg hsup).symm.finiteDimensional

end IsSectionClassicalElliptic

end TauCeti
