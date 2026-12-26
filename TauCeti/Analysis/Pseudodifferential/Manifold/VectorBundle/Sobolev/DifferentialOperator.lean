/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Multiplication
import TauCeti.Geometry.Manifold.DifferentialOperator.FiniteExpansion
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Family

/-!
# Smooth families of differential operators on the Sobolev scale of a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres, with the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`). A differential operator `A : Γ(E) → Γ(F)` of order at most `m`
extends to a bounded operator `H^s(M; E) → H^q(M; F)` for `q ≤ s - m`
(`TauCeti.sectionChartSobolevExtension`). This file shows that the extension depends continuously
on `A` in the operator norm, along families `A p` that are smooth in a parameter `p` of a real
normed space, in the sense that for every smooth section `u` the sections `A p u` are jointly smooth
in `p` and the point of `M`
(`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators`). No local
coordinates enter the hypothesis; in local coordinates and frames it says that the coefficients of
`A p` are jointly smooth. For `m = 0` this is
`TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`.

## The argument

There are finitely many sections `wⱼ` of `E` and scalar-valued differential operators `Dⱼ` on `Γ(E)`
of order at most `m`, independent of `p`, with `A p u = ∑ⱼ Dⱼ(u) A p wⱼ`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`). Expanding `A p wⱼ` in
finitely many cut-off frame sections `τᵢ` of `F` with coefficients `gᵢⱼ(p)` gives

`A p = ∑ᵢⱼ gᵢⱼ(p) Qᵢⱼ`, `Qᵢⱼ u = Dⱼ(u) τᵢ`,

where the `Qᵢⱼ` are fixed differential operators of order at most `m` and the functions `gᵢⱼ(p)` are
jointly smooth in `p` and the point of `M`. The multiplications by `gᵢⱼ(p)` are continuous in `p` on
the Sobolev scale (`TauCeti.continuous_sectionChartSobolevExtension_smul_id`), so the products with
the fixed bounded extensions of the `Qᵢⱼ` are too.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §7 (boundedness on Sobolev spaces).
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis μ ℂ W}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Smooth multiples of a fixed operator are continuous on the Sobolev scale.** Let
`Q : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` on a compact manifold and
`g p` complex-valued smooth functions jointly smooth in a parameter `p` of a real normed space and
the point of `M`. Then the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the operators
`u ↦ g p • Q u` depend continuously on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_smul
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    Continuous fun p ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (g p • Q) s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  -- Factor through `H^q(M; F)`, read in chart and frame data whose cutoffs add up to `1`.
  obtain ⟨N, c, ϑ, σ, hϑ, hσ, hσϑ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have hcomp (p : P) := sectionChartSobolevExtension_comp_of_mem (he'' := he') (ϑ := φ)
    (t'' := t') (hσ := hχ) (b'' := b') (t := t) (hρ := hρ) (b := b)
    (t' := fun j ↦ trivializationAt W F (c j)) (hχ := hσ) (b' := Module.finBasis ℂ W) hQ
    (smul_mem_sectionClassicalPseudodifferentialOperators
      id_mem_sectionClassicalPseudodifferentialOperators (g p)) hψ hρψ hϑ hσϑ hq (sub_zero q).ge
  simp only [LinearMap.smul_comp, LinearMap.id_comp] at hcomp
  simp_rw [← hcomp]
  exact (continuous_sectionChartSobolevExtension_smul_id hg hϑ hσϑ le_rfl).clm_comp continuous_const

/-- **Smooth families of differential operators are continuous on the Sobolev scale.** Let
`A p : Γ(E) → Γ(F)` be differential operators of order at most `m` between the smooth sections of
complex vector bundles, in Grothendieck's sense for commutators with multiplication by
complex-valued smooth functions. Suppose that they depend smoothly on a parameter `p` of a real
normed space: for every smooth section `u` of `E` the sections `A p u` are jointly smooth in `p` and
the point of `M`. For source chart and frame data for `E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to
`1` and whose frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame
data for `F`, the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the `A p` depend continuously
on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_of_mem_differentialOperators {m : ℕ}
    {A : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ p, A p ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ m)
    (hAs : ∀ u, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun q : P × M ↦ TotalSpace.mk' W q.2 (A q.1 u q.2))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A p) s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  obtain ⟨k, D, w, hD⟩ := exists_forall_mem_differentialOperators_section_apply_eq_sum
    (I := 𝓘(ℝ, CoordinateSpace n)) (V := V) (E := E) (W := W) (F := F) m
  obtain ⟨α, _, c, ρ', ψ', hρ', hψ', hdec⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) (Module.finBasis ℂ W)
  -- The coefficients of `A p (w j)` in the cut-off frames, and the fixed operators they multiply.
  let g (j : Fin k) (i : α) (l) (p : P) := (trivializationAt W F (c i)).cutoffFrameCoeff (ρ' i)
    (hρ' i) ((Module.finBasis ℂ W).coord l).toContinuousLinearMap (A p (w j))
  let Q (j : Fin k) (i : α) (l) := (LinearMap.toSpanSingleton _ _ ((trivializationAt W F
    (c i)).cutoffFrameSection (ψ' i) (hψ' i) (Module.finBasis ℂ W l))).restrictScalars ℂ ∘ₗ
      (D j).val
  have hQ (j : Fin k) (i : α) (l) :
      Q j i l ∈ sectionClassicalPseudodifferentialOperators (m : ℝ) :=
    mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators <| by
      simpa using comp_mem_differentialOperators
        (LinearMap.restrictScalars_mem_differentialOperators_zero _) (D j).property
  have hsum (p : P) : A p = ∑ j, ∑ i, ∑ l, g j i l p • Q j i l := by
    ext1 u
    rw [hD (A p) (hA p) u]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← ContMDiffSection.ext fun x ↦ hdec (A p (w j)) x (mem_univ x)]
    simp only [Finset.smul_sum, g, Q, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
  simp_rw [hsum]
  refine (sum_mem_and_continuous_sectionChartSobolevExtension _ hψ hρψ hq fun j _ ↦
    sum_mem_and_continuous_sectionChartSobolevExtension _ hψ hρψ hq fun i _ ↦
      sum_mem_and_continuous_sectionChartSobolevExtension _ hψ hρψ hq fun l _ ↦
        ⟨fun p ↦ smul_mem_sectionClassicalPseudodifferentialOperators (hQ j i l) _, ?_⟩).2
  exact continuous_sectionChartSobolevExtension_smul (hQ j i l)
    ((trivializationAt W F (c i)).contMDiff_cutoffFrameCoeff_apply (h := fun p ↦ A p (w j))
      (hAs _) (ρ' i) (hρ' i) _) hψ hρψ hq

end TauCeti
