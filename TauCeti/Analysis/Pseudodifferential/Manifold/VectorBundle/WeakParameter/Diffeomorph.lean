/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WeakParameter.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Section.Semilinear

/-!
# Weakly parametric operators between bundles under diffeomorphisms and bundle maps

Let `Φ : M → N` be a diffeomorphism of manifolds modelled on `ℝⁿ`, let `E`, `F` be smooth complex
vector bundles of finite rank over `M` and `E'`, `F'` smooth complex vector bundles over `N`. Let
`A : Γ(E') → Γ(E)` and `B : Γ(F) → Γ(F')` be semilinear over the compositions with `Φ` and `Φ⁻¹`:

`A (g s) = (g ∘ Φ) A s` and `B (f h) = (f ∘ Φ⁻¹) B h`

for complex-valued smooth functions `g` on `N` and `f` on `M`, as for the actions on sections of
smooth bundle maps `E' → E` and `F → F'` covering `Φ⁻¹` and `Φ`. If `(P(r))` is a weakly parametric
pseudodifferential operator from `E` to `F`, then `(B ∘ P(r) ∘ A)` is one from `E'` to `F'`, of the
same frequency order and anisotropy
(`TauCeti.comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_of_map_smul`). When `A` and
`B` are invertible, the converse holds
(`TauCeti.comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_iff`). For `Φ` the identity,
this is invariance under bundle maps and under isomorphisms of the bundles over `M`.

On the functions supported in a compact set, every matrix entry of `B ∘ P(r) ∘ A` is the pushforward
along `Φ` of a finite sum of readings of `P(r)` along a fixed section, multiplied by fixed smooth
functions (`TauCeti.exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator`). These depend on
the family only through its supports, which are uniform in `r`. So the statement follows from the
invariance under diffeomorphisms of the weakly parametric operators on functions
(`TauCeti.conj_mem_weakParameterPseudodifferentialOperators`).

## Main results

* `TauCeti.comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_of_map_smul`: maps of
  sections semilinear over a diffeomorphism preserve the weakly parametric pseudodifferential
  operators.
* `TauCeti.comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_iff`: for invertible maps,
  `B ∘ P(r) ∘ A` is one exactly when `P(r)` is.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), Definition 2.1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and the discussion after Definition 18.1.20.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N) {R : Opens ℂ} {d m : ℝ}
  {P : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Diffeomorphism invariance of the weakly parametric operators between bundles.** Let
`Φ : M → N` be a diffeomorphism, `A` a map from the sections of `E'` over `N` to those of `E` over
`M` with `A (g s) = (g ∘ Φ) A s`, and `B` a map from the sections of `F` over `M` to those of `F'`
over `N` with `B (f h) = (f ∘ Φ⁻¹) B h`, for all complex-valued smooth functions `f` on `M` and
`g` on `N`; for instance, the actions on sections of smooth bundle maps `E' → E` and `F → F'`
covering `Φ⁻¹` and `Φ`. If `E` and `F` have finite-dimensional fibres and `P` is a weakly parametric
pseudodifferential operator from `E` to `F`, then `B ∘ P(r) ∘ A` is one from `E'` to `F'`, of the
same orders. -/
theorem comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_of_map_smul
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    (fun r ↦ B ∘ₗ P r ∘ₗ A) ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  have hPs := (mem_sectionWeakParameterPseudodifferentialOperators_iff.1 hP).1
  have hBPA := hPs.comp_comp_of_map_smul Φ hA hB
  refine mem_sectionWeakParameterPseudodifferentialOperators_iff.2
    ⟨hBPA, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
      mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact.2
        ⟨hBPA.sectionEntry t ψ hψ v t' χ hχ ℓ, fun K hK ↦ ?_⟩⟩
  -- On the functions supported in `K`, the entries are pushforwards of sums of readings of `P(r)`,
  -- with the same frames and coefficients for all `r`.
  obtain ⟨K', hK', hPK', -⟩ := isSectionUniformlyProperlySupported_iff.1 hPs (Φ ⁻¹' K)
    (Φ.toHomeomorph.isCompact_preimage.2 hK)
  obtain ⟨ι, _, c, g, hg, h, hentry⟩ :=
    exists_forall_sectionEntry_comp_comp_eq_pushforwardOperator Φ hA hB t ψ hψ v t' χ hχ ℓ K hK'
  have hQ := conj_mem_weakParameterPseudodifferentialOperators Φ.symm
    (sum_mem fun i (_ : i ∈ Finset.univ) ↦ sum_mem fun j (_ : j ∈ Finset.univ) ↦
      mulLeft_comp_mem_weakParameterPseudodifferentialOperators
        (cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_weakParameterPseudodifferentialOperators hP
          (trivializationAt W F (c i)) (g i) (hg i)
          ((Module.finBasis ℂ W).coord j).toContinuousLinearMap
          (A (t.cutoffFrameSection ψ hψ v))) (h i j))
  refine ⟨_, hQ, fun r f hf ↦ (hentry (P r) (hPK' r) f hf).trans ?_⟩
  simp only [Diffeomorph.pushforwardOperator_apply_eq_conj, Finset.sum_apply]

/-- **Invariance under bundle isomorphisms covering a diffeomorphism.** Let `Φ : M → N` be a
diffeomorphism, `A : Γ(E') ≃ Γ(E)` with `A (g s) = (g ∘ Φ) A s` and `B : Γ(F) ≃ Γ(F')` with
`B (f h) = (f ∘ Φ⁻¹) B h`, for instance the actions on sections of smooth bundle isomorphisms
covering `Φ⁻¹` and `Φ`. If all four bundles have finite-dimensional fibres, `B ∘ P(r) ∘ A` is a
weakly parametric pseudodifferential operator exactly when `P` is one, of the same orders. -/
theorem comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_iff
    [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) s,
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s)
    (hB : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h) :
    (fun r ↦ B.toLinearMap ∘ₗ P r ∘ₗ A.toLinearMap) ∈
        sectionWeakParameterPseudodifferentialOperators R d m ↔
      P ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  refine ⟨fun h ↦ ?_, fun hP ↦
    comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_of_map_smul Φ hP hA hB⟩
  -- The inverses are semilinear over `Φ⁻¹`, and they undo `A` and `B`.
  have hP := comp_comp_mem_sectionWeakParameterPseudodifferentialOperators_of_map_smul Φ.symm h
    (A := A.symm.toLinearMap) (B := B.symm.toLinearMap)
    (A.symm_map_smul_compRightComplexAlgEquiv hA)
    (B.symm_map_smul_compRightComplexAlgEquiv (Ψ := Φ.symm) hB)
  convert hP using 2
  ext s x
  simp

end TauCeti
