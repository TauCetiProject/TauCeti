/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Pullback

/-!
# Bundle maps covering diffeomorphisms acting on the Sobolev spaces of sections

Let `Φ : M → N` be a diffeomorphism of manifolds modelled on `ℝⁿ`, and let `E → M` and `E' → N` be
smooth complex vector bundles with finite-dimensional fibres. A map `A` from the smooth sections of
`E'` to those of `E` *covers* `Φ` when

`A (g s) = (g ∘ Φ) A s`

for every smooth complex-valued function `g` on `N`. For instance the pullback `s ↦ s ∘ Φ` of
sections (`ContMDiffSection.pullback`, by
`ContMDiffSection.pullback_smul_function_of_normedAlgebra`) covers `Φ`, and so does
`s ↦ α ∘ s ∘ Φ` for every smooth bundle map `α : Φ^* E' → E`; a group acting on `M` and, by
fibrewise linear maps, on `E` acts on the sections of `E` by such maps. This file shows that such
maps act on the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`).

* **Transport of chart readings.** Chart and frame data of `E` transport along a diffeomorphism
  `Ψ : N → M` to data of the pullback bundle `Ψ^* E`: the charts `Ψ ≫ eᵢ`, the same cutoffs `ψᵢ`,
  the pulled-back trivializations and the functions `ρᵢ ∘ Ψ`. The chart readings of the pullback
  `u ∘ Ψ` of a section in the transported data are those of `u`
  (`Diffeomorph.sectionChartReading_pullback`).
* **The estimate.** If `A` covers `Φ`, then `u ↦ (A u) ∘ Φ⁻¹` is linear over the smooth functions on
  `N`, so it is a pseudodifferential operator of order `0` from `E'` to `Φ⁻¹^* E`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). Its Sobolev estimate
  (`TauCeti.exists_norm_sectionChartReading_apply_le`), read through the transported data, bounds
  the chart readings of `A u` in any data of `E` by those of `u` in a chart partition of `E'`
  (`TauCeti.exists_norm_sectionChartReading_apply_le_of_map_smul`).
* **The action.** A linear equivalence `A` covering `Φ` therefore extends by continuity to an
  isomorphism `H^s(N; E') ≃L H^s(M; E)` for every real `s`
  (`LinearEquiv.sectionChartSobolevEquiv`), with inverse the extension of `A⁻¹`, which covers `Φ⁻¹`
  (`LinearEquiv.sectionChartSobolevEquiv_symm`). These isomorphisms are functorial
  (`LinearEquiv.sectionChartSobolevEquiv_trans`) and commute with the inclusions `H^s ⊆ H^r`
  (`LinearEquiv.sectionChartSobolevInclusion_comp_sectionChartSobolevEquiv`).
* **Intertwining operators.** If classical pseudodifferential operators `P` on `M` and `P'` on `N`
  satisfy `P ∘ A = B ∘ P'` for equivalences `A`, `B` covering `Φ`, then their extensions
  `H^s → H^q` satisfy the same relation with the actions of `A` and `B`
  (`LinearEquiv.sectionChartSobolevExtension_comp_sectionChartSobolevEquiv`). In particular an
  operator invariant under a group acting on a bundle has extensions commuting with the action on
  the Sobolev spaces.

## Main definitions

* `LinearEquiv.sectionChartSobolevEquiv`: the isomorphism `H^s(N; E') ≃L H^s(M; E)` extending a
  linear equivalence of smooth sections that covers a diffeomorphism `M → N`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds and their invariance under
  changes of charts and frames).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. **87** (1968),
  §5 (the action of a compact group on the Sobolev spaces of an equivariant bundle).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]

/-! ### Chart readings of pulled-back sections -/

namespace Diffeomorph

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [FiniteDimensional ℂ V]
  (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
  {ι κ : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- **Chart readings of a pulled-back section.** Transport chart and frame data of `E` along a
diffeomorphism `Ψ : N → M`: the charts `Ψ ≫ eᵢ` of `N`, which have the same targets as the `eᵢ`,
the same cutoffs `ψᵢ`, the pulled-back trivializations `Ψ^* tᵢ` of `Ψ^* E` and the functions
`ρᵢ ∘ Ψ`. The chart readings of the pullback `u ∘ Ψ` of a smooth section `u` of `E` in these data
are the chart readings of `u` in the original data. -/
theorem sectionChartReading_pullback (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartReading (fun i ↦ Ψ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (he i)) ψ
        (fun i ↦ (t i).pullback (ContinuousMap.ofClass Ψ.toContMDiffMap))
        (fun i ↦ (ρ i).comp Ψ.toContMDiffMap)
        (fun i ↦ Trivialization.tsupport_comp_subset_pullback_baseSet (hρ i)) b s
        (u.pullback Ψ.toContMDiffMap) =
      sectionChartReading he ψ t ρ hρ b s u := by
  ext1 ik
  refine (sectionChartReading_apply _ _ _ _ _ _ s _ ik).trans
    (Eq.trans ?_ (sectionChartReading_apply he ψ t ρ hρ b s u ik).symm)
  congr 1
  ext y
  refine (cutoffPushforwardSchwartz_apply _ _ _ y).trans
    (Eq.trans ?_ (cutoffPushforwardSchwartz_apply (he ik.1) _ _ y).symm)
  rw [Trivialization.cutoffFrameCoeff_pullback (hρ ik.1)]
  -- The chart `Ψ ≫ eᵢ` has inverse `Ψ⁻¹ ∘ eᵢ⁻¹`, and `Ψ` read as a `C^∞` map is `Ψ`, so the
  -- coefficient is evaluated at `Ψ (Ψ⁻¹ (eᵢ⁻¹ y)) = eᵢ⁻¹ y`. The two cutoffs are `ψᵢ`, read in the
  -- target of `eᵢ` or in that of `Ψ ≫ eᵢ`, which is the target of `eᵢ` by definition.
  exact congrArg₂ (· • ·) rfl (congrArg _ (Ψ.apply_symm_apply ((e ik.1).symm y)))

end Diffeomorph

/-! ### The Sobolev estimate for maps covering a diffeomorphism -/

namespace TauCeti

variable {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable (Φ A) in
/-- The operator `u ↦ (A u) ∘ Φ⁻¹` from the sections of `E'` to those of the pullback of `E` along
`Φ⁻¹`, both bundles over `N`. -/
private def pullbackSymmComp :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, ContinuousMap.ofClass Φ.symm.toContMDiffMap *ᵖ E⟯ where
  toFun u := (A u).pullback Φ.symm.toContMDiffMap
  map_add' u u' := by rw [map_add, ContMDiffSection.pullback_add]
  map_smul' c u := by
    rw [map_smul, RingHom.id_apply, ← ContMDiffSection.const_smul_of_normedAlgebra,
      ContMDiffSection.pullback_smul_function_of_normedAlgebra,
      ← ContMDiffSection.const_smul_of_normedAlgebra]
    rfl

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)] in
private theorem pullbackSymmComp_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
    pullbackSymmComp Φ A u = (A u).pullback Φ.symm.toContMDiffMap :=
  (rfl)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [T2Space N]

/-- If `A (g u) = (g ∘ Φ) A u`, then `u ↦ (A u) ∘ Φ⁻¹` is linear over the smooth functions on
`N`, so it is a pseudodifferential operator of order `0`. -/
private theorem pullbackSymmComp_mem
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u) :
    pullbackSymmComp Φ A ∈ sectionClassicalPseudodifferentialOperators 0 := by
  refine mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul fun g u ↦ ?_
  rw [pullbackSymmComp_apply, pullbackSymmComp_apply, hA,
    ContMDiffSection.pullback_smul_function_of_normedAlgebra]
  congr 1
  ext y
  simp

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {f : ν → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)} {t' : ν → Trivialization V' (π V' E')}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V'}

/-- **Maps covering a diffeomorphism are bounded on the Sobolev scale.** Let `Φ : M → N` be a
diffeomorphism and `A` a map from the smooth sections of a bundle `E'` over `N` to those of a
bundle `E` over `M` with `A (g u) = (g ∘ Φ) A u` for every smooth function `g` on `N`, such as
`u ↦ α ∘ u ∘ Φ` for a smooth bundle map `α : Φ^* E' → E`. Let `φⱼ` be cutoffs in charts `fⱼ` of `N`
whose readings on `N` add up to `1`, with trivializations `t'ⱼ` of `E'` and functions `χⱼ`
supported in their base sets and equal to `1` on `fⱼ⁻¹(supp φⱼ)`. For any finitely many cutoffs
`ψᵢ` in charts `eᵢ` of `M`, trivializations `tᵢ` of `E` with cutoffs `ρᵢ`, and orders `q ≤ s`,
there is a constant `C` such that every smooth section `u` of `E'` satisfies

`‖(ψᵢ · (ρᵢ b_k*(tᵢ (A u)) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^q} ≤ C ‖(φⱼ · (χⱼ b'ₗ*(t'ⱼ u) ∘ fⱼ⁻¹))ⱼₗ‖_{⨁ H^s}`. -/
theorem exists_norm_sectionChartReading_apply_le_of_map_smul
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
    (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((f j).symm y) = 1) {q s : ℝ} (hq : q ≤ s) :
    ∃ C, ∀ u, ‖sectionChartReading he ψ t ρ hρ b q (A u)‖ ≤
      C * ‖sectionChartReading hf φ t' χ hχ b' s u‖ := by
  -- Read `A u` on `N` through `Φ⁻¹`: its readings in the data transported along `Φ⁻¹` are those
  -- of `A u`, and `u ↦ (A u) ∘ Φ⁻¹` has order `0`.
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le
    (he' := fun i ↦ Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (he i)) (φ := ψ)
    (t' := fun i ↦ (t i).pullback (ContinuousMap.ofClass Φ.symm.toContMDiffMap))
    (χ := fun i ↦ (ρ i).comp Φ.symm.toContMDiffMap)
    (hχ := fun i ↦ Trivialization.tsupport_comp_subset_pullback_baseSet (hρ i)) (b' := b)
    (t := t') (hρ := hχ) (b := b') (pullbackSymmComp_mem hA) hφ hχφ ((sub_zero s).symm ▸ hq)
  refine ⟨C, fun u ↦ ?_⟩
  rw [← Φ.symm.sectionChartReading_pullback he ψ t ρ hρ b q (A u), ← pullbackSymmComp_apply]
  exact hC u

end TauCeti

/-! ### The action on the Sobolev spaces -/

namespace LinearEquiv

variable {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N}
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)] in
/-- If a linear equivalence `A` of section spaces satisfies `A (g u) = (g ∘ Φ) A u` for the smooth
functions `g` on `N`, then its inverse satisfies `A⁻¹ (g u) = (g ∘ Φ⁻¹) A⁻¹ u` for the smooth
functions `g` on `M`. -/
theorem symm_map_smul_of_map_smul
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    A.symm (g • u) = Φ.symm.compRightComplexAlgEquiv g • A.symm u := by
  rw [symm_apply_eq, hA, apply_symm_apply]
  congr 1
  ext x
  simp

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (CoordinateSpace n) L]
  {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V'']
  {E'' : L → Type*} [TopologicalSpace (TotalSpace V'' E'')] [∀ z, AddCommGroup (E'' z)]
  [∀ z, Module ℝ (E'' z)] [∀ z, Module ℂ (E'' z)] [∀ z, TopologicalSpace (E'' z)]
  [FiberBundle V'' E''] [VectorBundle ℝ V'' E''] [VectorBundle ℂ V'' E'']
  [ContMDiffVectorBundle ∞ V'' E'' 𝓘(ℝ, CoordinateSpace n)]
  {Ψ : L ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V'', E''⟯}

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V'' E'' 𝓘(ℝ, CoordinateSpace n)] in
/-- If `A` covers `Φ : M → N` and `B` covers `Ψ : L → M`, then `B ∘ A` covers `Φ ∘ Ψ`. -/
theorem trans_map_smul_of_map_smul
    (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
    (hB : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      B (g • u) = Ψ.compRightComplexAlgEquiv g • B u)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
    A.trans B (g • u) = (Ψ.trans Φ).compRightComplexAlgEquiv g • A.trans B u := by
  rw [trans_apply, trans_apply, hA, hB, Diffeomorph.compRightComplexAlgEquiv_trans,
    AlgEquiv.trans_apply]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  [T2Space M] [T2Space N] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {f : ν → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)} {t' : ν → Trivialization V' (π V' E')}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V'}
  (hA : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
    A (g • u) = Φ.compRightComplexAlgEquiv g • A u)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((f j).symm y) = 1)

variable (A he ψ t ρ hρ b hf φ t' χ hχ b') in
/-- **Maps covering a diffeomorphism act on the Sobolev spaces.** Let `Φ : M → N` be a
diffeomorphism and `A` a linear equivalence from the smooth sections of a bundle `E'` over `N` to
those of a bundle `E` over `M` with `A (g u) = (g ∘ Φ) A u` for the smooth functions `g` on `N`,
such as `u ↦ α ∘ u ∘ Φ` for a smooth isomorphism of bundles `α : Φ^* E' → E`. For chart and frame
data of `E` and `E'` whose cutoffs add up to `1` (so that `M` and `N` are compact), `A` extends
by continuity to an isomorphism `H^s(N; E') ≃L H^s(M; E)` of the Sobolev spaces, for every real
order `s`. Its inverse is the extension of `A⁻¹`
(`LinearEquiv.sectionChartSobolevEquiv_symm`). -/
def sectionChartSobolevEquiv (s : ℝ) :
    sectionChartSobolevSpace hf φ t' χ hχ b' s ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  A.extend (toSectionChartSobolevSpace hf φ t' χ hχ b' s)
    (toSectionChartSobolevSpace he ψ t ρ hρ b s)
    (sectionChartReading hf φ t' χ hχ b' s).denseRange_toRangeClosure
    (by
      simpa using (exists_norm_sectionChartReading_apply_le_of_map_smul (he := he) (ψ := ψ)
        (hρ := hρ) (b := b) (A := A.toLinearMap) hA hφ hχφ le_rfl))
    (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure
    (by
      simpa using (exists_norm_sectionChartReading_apply_le_of_map_smul (he := hf) (ψ := φ)
        (hρ := hχ) (b := b') (A := A.symm.toLinearMap) (A.symm_map_smul_of_map_smul hA) hψ hρψ
        le_rfl))

/-- On smooth sections the action of `A` on the Sobolev spaces is `A`. -/
@[simp]
theorem sectionChartSobolevEquiv_toSectionChartSobolevSpace {s : ℝ}
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
    A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s
        (toSectionChartSobolevSpace hf φ t' χ hχ b' s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (A u) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ u

/-- The inverse of the action of `A` on the Sobolev spaces is the action of `A⁻¹`. -/
@[simp]
theorem sectionChartSobolevEquiv_symm {s : ℝ} :
    (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s).symm =
      A.symm.sectionChartSobolevEquiv hf φ t' χ hχ b' he ψ t ρ hρ b
        (A.symm_map_smul_of_map_smul hA) hφ hχφ hψ hρψ s := by
  refine ContinuousLinearEquiv.coe_injective (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevEquiv_toSectionChartSobolevSpace, ContinuousLinearEquiv.symm_apply_eq,
    sectionChartSobolevEquiv_toSectionChartSobolevSpace, apply_symm_apply]

/-- **The action commutes with the inclusions** `H^s ⊆ H^r` for `r ≤ s`. -/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevEquiv {r s : ℝ} (h : r ≤ s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s :
          _ →L[ℂ] _) =
      (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ r :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevInclusion hf φ t' χ hχ b' h :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- **The action is functorial.** If `A` covers `Φ : M → N` and `B` covers `Ψ : L → M`, then acting
on the Sobolev spaces by `A` and then by `B` is acting by `B ∘ A`, which covers `Φ ∘ Ψ`. -/
theorem sectionChartSobolevEquiv_trans [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ L] [T2Space L]
    [FiniteDimensional ℂ V''] {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    {c : ι₂ → OpenPartialHomeomorph L (CoordinateSpace n)}
    {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ L}
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {r : ι₂ → Trivialization V'' (π V'' E'')}
    [∀ i, MemTrivializationAtlas (r i)] {σ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), L; ℝ⟯}
    {hσ : ∀ i, tsupport (σ i) ⊆ (r i).baseSet} {d : Module.Basis κ₂ ℂ V''}
    (hB : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      B (g • u) = Ψ.compRightComplexAlgEquiv g • B u)
    (hθ : ∀ z, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 z = 1)
    (hσθ : ∀ i, ∀ y ∈ tsupport (θ i), σ i ((c i).symm y) = 1) {s : ℝ} :
    (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s).trans
        (B.sectionChartSobolevEquiv hc θ r σ hσ d he ψ t ρ hρ b hB hθ hσθ hψ hρψ s) =
      (A.trans B).sectionChartSobolevEquiv hc θ r σ hσ d hf φ t' χ hχ b'
        (A.trans_map_smul_of_map_smul hA hB) hθ hσθ hφ hχφ s :=
  ContinuousLinearEquiv.coe_injective (LinearMap.rangeClosure_ext _ fun u ↦ by simp)

/-! ### Intertwining operators -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  {C : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {ι₂ κ₂ ν₂ μ₂ : Type*} [Fintype ι₂] [Fintype κ₂] [Fintype ν₂] [Fintype μ₂]
  {c : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {r : ι₂ → Trivialization W (π W F)}
  [∀ i, MemTrivializationAtlas (r i)] {σ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ i, tsupport (σ i) ⊆ (r i).baseSet} {d : Module.Basis κ₂ ℂ W}
  {c' : ν₂ → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {θ' : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)} {r' : ν₂ → Trivialization W' (π W' F')}
  [∀ j, MemTrivializationAtlas (r' j)] {σ' : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), N; ℝ⟯}
  {hσ' : ∀ j, tsupport (σ' j) ⊆ (r' j).baseSet} {d' : Module.Basis μ₂ ℂ W'}
  (hC : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) u,
    C (g • u) = Φ.compRightComplexAlgEquiv g • C u)
  (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
  (hσθ : ∀ i, ∀ y ∈ tsupport (θ i), σ i ((c i).symm y) = 1)
  (hθ' : ∀ y, ∑ j, (c' j).cutoffPullback (hc' j) (θ' j) 1 y = 1)
  (hσθ' : ∀ j, ∀ y ∈ tsupport (θ' j), σ' j ((c' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
  {m : ℝ}

/-- **Intertwined operators have intertwined extensions.** Let `P : Γ(E) → Γ(F)` on `M` and
`P' : Γ(E') → Γ(F')` on `N` be classical pseudodifferential operators of order `m`, and let
`A : Γ(E') ≃ Γ(E)` and `C : Γ(F') ≃ Γ(F)` cover a diffeomorphism `Φ : M → N`, with
`P ∘ A = C ∘ P'`. Then the extensions `H^s → H^q`, `q ≤ s - m`, of `P` and `P'` satisfy the same
relation with the actions of `A` and `C` on the Sobolev spaces. For `M = N`, `E' = E`, `F' = F`
and `P' = P`, this says that the extension of an operator invariant under maps covering a
diffeomorphism commutes with their action on the Sobolev spaces. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevEquiv
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPAC : P ∘ₗ A.toLinearMap = C.toLinearMap ∘ₗ P') {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b hc θ r σ hσ d P s q ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b hf φ t' χ hχ b' hA hψ hρψ hφ hχφ s :
          _ →L[ℂ] _) =
      (C.sectionChartSobolevEquiv hc θ r σ hσ d hc' θ' r' σ' hσ' d' hC hθ hσθ hθ' hσθ' q :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension hf φ t' χ hχ b' hc' θ' r' σ' hσ' d' P' s q :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevEquiv_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP' hφ hχφ hq]
    exact congrArg _ (LinearMap.congr_fun hPAC u)

end LinearEquiv
