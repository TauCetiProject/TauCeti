/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Symmetric quantization between bundles over a square partition of unity

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. Take finitely many charts `eᵢ` whose sources lie in the
base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, and cutoffs `ρᵢ` in them whose squares,
read on `M`, add up to `1`. Let `aᵢ` be the symbol of the chart compression of `P` by `ρᵢ` and `ρᵢ`,
the chart symbol of `ρᵢ P ρᵢ`. The **symmetric patched quantization** `∑ᵢ Op_{eᵢ}(aᵢ)`, localized
by cutoffs `φᵢ` and `ψᵢ` equal to `1` on the support of `ρᵢ`
(`OpenPartialHomeomorph.sectionChartQuantization`), is `∑ᵢ ρᵢ P ρᵢ`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul`), and therefore differs
from `P` by an operator of order `m - 2`
(`TauCeti.sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`),
because `∑ᵢ ρᵢ P ρᵢ - P = -½ ∑ᵢ [[P, ρᵢ], ρᵢ]`
(`TauCeti.sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`). Consequently
it differs from the ordinary patched quantization over a partition of unity, which is `P` modulo
order `-∞`
(`TauCeti.sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`), by
an operator of order `m - 2`
(`TauCeti.sum_sectionChartQuantization_sub_sum_mem_sectionClassicalPseudodifferentialOperators`).

The difference does not have order `-∞` in general. Already for scalar operators on `ℝ`, with
`D = -i ∂`, square partitions give `∑ᵢ χᵢ D² χᵢ = D² + ∑ᵢ (χᵢ')²`.

The same holds for locally finite square partitions on a noncompact manifold. If the
complex-valued smooth functions `gᵢ` have compact supports forming a locally finite family and
`∑ᵢ gᵢ² = 1`, the locally finite sum `∑ᵢ gᵢ P gᵢ` differs from `P` by an operator of order `m - 2`
(`TauCeti.locallyFiniteSum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`).
Membership in the class is local. Near a compact set `K`, the sum `θ` of the `gᵢ²` whose
supports meet `K` is `1` on `K` and supported in a compact set `L`. On a neighbourhood of `L` only
the finitely many `gᵢ` whose supports meet `L` are nonzero, so their squares add up to `h = 1`
there. Over these finitely many indices the double commutator identity reads
`∑ᵢ [[P, gᵢ], gᵢ] = P h + h P - 2 ∑ᵢ gᵢ P gᵢ`
(`TauCeti.sum_smulCommutator_smulCommutator_eq_add_sub`). Cut off by `θ`, the term `h P - P`
vanishes, and `P h - P` becomes `θ P (h - 1)` with `h - 1` vanishing near the support of `θ`, of
order `-∞` by pseudolocality. Read in charts,
the symmetric patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.sectionPatchedQuantization`) over a
locally finite square partition is `P` modulo order `m - 2`
(`TauCeti.sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`), and
hence differs by order `m - 2` from the ordinary patched quantization, which is `P` modulo order
`-∞` (`TauCeti.sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`).

On a compact manifold such data exist once and for all
(`TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`):
there are finitely many charts, each with its source inside the base sets of the preferred
trivializations of `E` and `F` at a point, and cutoffs in them, such that every classical
pseudodifferential operator `P` of every order `m` is a sum of chart quantizations of classical
symbols of order `m` modulo order `m - 2`, the symbols being those of the symmetric compressions
`ρᵢ P ρᵢ`. The square partition is supplied by `TauCeti.exists_sum_sq_complexCutoffPullback_eq_one`.
On a σ-compact manifold the same holds with infinitely many charts and the symmetric patched
quantization
(`TauCeti.exists_sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`),
the square partition being supplied by
`TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source`.

These are the bundle versions of the scalar
`TauCeti.sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators` and
`sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators`
(`Manifold/Commutator.lean`).

## Main results

* `TauCeti.sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`: the
  symmetric patched quantization over a square partition of unity is `P` modulo order `m - 2`.
* `TauCeti.sum_sectionChartQuantization_sub_sum_mem_sectionClassicalPseudodifferentialOperators`:
  it differs from the ordinary patched quantization over a partition of unity by order `m - 2`.
* `TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`:
  on a compact manifold, fixed charts and square cutoffs exhibit every classical pseudodifferential
  operator between the bundles as a symmetric patched quantization modulo order `m - 2`.
* `TauCeti.locallyFiniteSum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`:
  `∑ᵢ gᵢ P gᵢ` over a locally finite square partition of unity is `P` modulo order `m - 2`.
* `TauCeti.sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`: so is
  the symmetric patched quantization over a locally finite square partition in charts.
* `TauCeti.exists_sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`:
  on a σ-compact manifold, fixed charts and locally finite square cutoffs exhibit every classical
  pseudodifferential operator between the bundles as a symmetric patched quantization modulo order
  `m - 2`.

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Symmetric patching -/

section Symmetric

variable {ι : Type*} {s : Finset ι} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  {ρ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n V W m}

/-- **Symmetric quantization between bundles over a square partition of unity.** Let `P` be a
classical pseudodifferential operator of order `m` from the sections of `E` to those of `F`. For
finitely many charts `eᵢ` whose sources lie in the base sets of trivializations `tᵢ` of `E` and
`t'ᵢ` of `F`, let `ρᵢ` be cutoffs whose squares, read on `M`, add up to `1`, and `aᵢ` the symbol of
the chart compression `u ↦ ρᵢ · t'ᵢ (P (tᵢ⁻¹ ((ρᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P`. If `φᵢ` and `ψᵢ` are
cutoffs equal to `1` on the supports of the `ρᵢ`, the symmetric patched operator `∑ᵢ Op_{eᵢ}(aᵢ)`,
localized by `φᵢ` on the left and `ψᵢ` on the right, is `∑ᵢ ρᵢ P ρᵢ`, and it differs from `P` by an
operator of order `m - 2`. -/
theorem sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 ^ 2 = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (ρ i) u) ((e i).symm y)))
    (hφ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), φ i y = 1)
    (hψ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), ψ i y = 1) :
    ∑ i ∈ s, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) - P ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  rw [Finset.sum_congr rfl fun i hi ↦
    (e i).sectionChartQuantization_eq_smul_comp_comp_smul (he i) (t i) (t' i) (hE i) (hF i)
      (ha i hi) (hφ i hi) (hψ i hi)]
  exact sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators hP hρ

/-- **The symmetric and the ordinary patched quantizations between bundles differ by order
`m - 2`.** The symmetric quantization of `P` over a square partition of unity
(`TauCeti.sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`) and
the ordinary quantization over a partition of unity
(`TauCeti.sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`), over
possibly different charts, trivializations and cutoffs, differ by an operator of order `m - 2`. -/
theorem sum_sectionChartQuantization_sub_sum_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 ^ 2 = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (ρ i) u) ((e i).symm y)))
    (hφ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), φ i y = 1)
    (hψ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), ψ i y = 1)
    {κ : Type*} {r : Finset κ} {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {u : κ → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (u j)]
    {u' : κ → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (u' j)]
    (hE' : ∀ j, (e' j).source ⊆ (u j).baseSet) (hF' : ∀ j, (e' j).source ⊆ (u' j).baseSet)
    {ρ' χ' φ' ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    {b : κ → ClassicalSymbol n V W m}
    (hρ' : ∑ j ∈ r, (e' j).complexCutoffPullback (he' j) (ρ' j) 1 = 1)
    (hχ' : ∀ j ∈ r, ∀ᶠ y in 𝓝ˢ (tsupport (ρ' j)), χ' j y = 1)
    (hb : ∀ j ∈ r, ∀ (w : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (b j).toSymbol.coefficient w y =
        ρ' j y • (u' j).continuousLinearMapAt ℂ ((e' j).symm y)
          (P ((u j).chartCutoffSection (he' j) (hE' j) (χ' j) w) ((e' j).symm y)))
    (hφ' : ∀ j ∈ r, ∀ y ∈ tsupport (ρ' j), φ' j y = 1)
    (hψ' : ∀ j ∈ r, ∀ y ∈ tsupport (χ' j), ψ' j y = 1) :
    ∑ i ∈ s, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) -
      ∑ j ∈ r, (e' j).sectionChartQuantization (he' j) (u j) (u' j) (φ' j) (ψ' j)
        (((e' j).symm_image_tsupport_subset_source (φ' j)).trans (hF' j))
        (((e' j).symm_image_tsupport_subset_source (ψ' j)).trans (hE' j)) (b j) ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  rw [← sub_add_sub_cancel _ P]
  exact add_mem
    (sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators hE hF hP hρ
      ha hφ hψ)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      (sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators hE' hF' hP
        hρ' hχ' hb hφ' hψ'))

end Symmetric

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Square partitions near the support of a cutoff.** Let `P` be a classical pseudodifferential
operator of order `m` between bundles, and let `θ` and `gᵢ` be complex-valued smooth functions,
finitely many, such that the `gᵢ²` add up to `1` near the support of `θ`. Then
`s ↦ θ (∑ᵢ gᵢ P (gᵢ s) - P s)` has order `m - 2`. For `θ = 1` this is
`TauCeti.sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`. -/
theorem smul_sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {ι : Type*} (s : Finset ι)
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hθ : ∀ᶠ x in 𝓝ˢ (tsupport θ), (∑ i ∈ s, g i ^ 2) x = 1) :
    θ • (∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) - P) ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  set h := ∑ i ∈ s, g i ^ 2
  have hθh : θ * h = θ := by
    ext y
    by_cases hy : y ∈ tsupport θ
    · simp [hθ.self_of_nhdsSet y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  -- `2 (∑ gᵢ P gᵢ - P) = (P h - P) + (h P - P) - ∑ [[P, gᵢ], gᵢ]`; multiplied by `θ`, the middle
  -- term vanishes since `θ h = θ`, and `θ (P h - P) = θ P (h - 1)` has order `-∞`.
  have hid : ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) =
      P ∘ₗ (h • LinearMap.id) + h • P - 2 • ∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) := by
    simpa only [Algebra.lsmul_eq_smul_one, Module.End.one_eq_id] using
      sum_smulCommutator_smulCommutator_eq_add_sub s g P
  have h2 : (2 : ℂ) • (θ • (∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) - P)) =
      -(θ • P - θ • (P ∘ₗ (h • LinearMap.id))) -
        θ • ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) := by
    rw [hid]
    simp only [two_smul, smul_sub, smul_add, smul_smul θ h, hθh]
    abel
  have hC : ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) ∈
      sectionClassicalPseudodifferentialOperators (m - 2) :=
    Submodule.sum_mem _ fun i _ ↦ by
      simpa [sub_sub, one_add_one_eq_two] using
        smulCommutator_mem_sectionClassicalPseudodifferentialOperators
          (smulCommutator_mem_sectionClassicalPseudodifferentialOperators hP (g i)) (g i)
  have hmem : (2 : ℂ) • (θ • (∑ i ∈ s, g i • (P ∘ₗ (g i • LinearMap.id)) - P)) ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
    rw [h2]
    exact sub_mem (neg_mem
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
        (smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP hθ)))
      (smul_mem_sectionClassicalPseudodifferentialOperators hC θ)
  simpa [smul_smul] using Submodule.smul_mem _ (2⁻¹ : ℂ) hmem

/-! ### Locally finite square partitions -/

section LocallyFinite

variable {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {hQ : ∀ s, LocallyFinite fun i ↦ {x | (g i • (P ∘ₗ (g i • LinearMap.id))) s x ≠ 0}}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Symmetric localizations by locally finite families.** If `P` is a classical
pseudodifferential operator of order `m` between bundles and the complex-valued smooth functions
`gᵢ` have compact supports forming a locally finite family, the locally finite sum
`s ↦ ∑ᵢ gᵢ P (gᵢ s)` is a classical pseudodifferential operator of order `m`. -/
theorem locallyFiniteSum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hg : LocallyFinite fun i ↦ tsupport (g i)) (hgc : ∀ i, HasCompactSupport (g i)) :
    ContMDiffSection.locallyFiniteSum (fun i ↦ g i • (P ∘ₗ (g i • LinearMap.id))) hQ ∈
      sectionClassicalPseudodifferentialOperators m := by
  refine locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators hg hgc
    (fun i ↦ smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _) _)
    (fun i s ↦ (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
      inter_subset_left) fun i s hs ↦ ?_
  -- A section vanishing near the support of `gᵢ` is killed by the right factor `gᵢ`.
  have h0 : g i • s = 0 := by
    ext y
    by_cases hy : g i y = 0
    · simp [hy]
    · simp [hs.self_of_nhdsSet y (subset_tsupport _ hy)]
  simp [h0]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Locally finite square partitions reproduce an operator modulo order `m - 2`.** Let `P` be a
classical pseudodifferential operator of order `m` between bundles, and let `gᵢ` be complex-valued
smooth functions with compact supports forming a locally finite family, with `∑ᵢ gᵢ² = 1`. Then the
locally finite sum `s ↦ ∑ᵢ gᵢ P (gᵢ s)` differs from `P` by an operator of order `m - 2`. This is
the locally finite counterpart of
`TauCeti.sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators`. -/
theorem locallyFiniteSum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hg : LocallyFinite fun i ↦ tsupport (g i)) (hgc : ∀ i, HasCompactSupport (g i))
    (hsq : ∀ x, ∑ᶠ i, g i x ^ 2 = 1) :
    ContMDiffSection.locallyFiniteSum (fun i ↦ g i • (P ∘ₗ (g i • LinearMap.id))) hQ - P ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  classical
  have hQP := sub_mem
    (locallyFiniteSum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators (hQ := hQ) hP
      hg hgc) hP
  refine mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQP).1 fun K hK ↦ ?_
  -- At a point outside the supports of the `gᵢ` with `i ∉ s`, the squares of the `gᵢ` with `i ∈ s`
  -- add up to `1`.
  have hsum (s : Finset ι) (y : M) (hy : ∀ i ∉ s, y ∉ tsupport (g i)) :
      (∑ i ∈ s, g i ^ 2) y = 1 := by
    rw [← hsq y, ContMDiffMap.coe_sum, Finset.sum_apply]
    refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun h ↦
      hy i h (subset_tsupport _ fun h0 ↦ hi (by simp [h0]))).symm
  -- `θ = ∑ gᵢ²` over the indices `i ∈ F₀` whose supports meet `K` equals `1` on `K` and is
  -- supported in the compact union `L` of these supports.
  set F₀ := (hg.finite_nonempty_inter_compact hK).toFinset
  set L := ⋃ i ∈ F₀, tsupport (g i)
  have hL : IsCompact L := F₀.isCompact_biUnion fun i _ ↦ hgc i
  set θ := ∑ i ∈ F₀, g i ^ 2
  have hθL : tsupport θ ⊆ L := by
    refine closure_minimal (fun y hy ↦ ?_) hL.isClosed
    obtain ⟨i, hi, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simpa [θ, ContMDiffMap.coe_sum, Finset.sum_apply] using hy)
    exact mem_biUnion hi (subset_tsupport _ fun h0 ↦ hy' (by simp [h0]))
  -- The squares of the `gᵢ` over the indices `i ∈ F` whose supports meet `L` add up to `1` on the
  -- open set `U` where only these `gᵢ` live, a neighbourhood of `L`.
  set F := (hg.finite_nonempty_inter_compact hL).toFinset
  set U := (⋃ i : {i // i ∉ F}, tsupport (g i))ᶜ
  have hU : IsOpen U :=
    ((hg.comp_injective Subtype.val_injective).isClosed_iUnion
      fun _ ↦ isClosed_tsupport _).isOpen_compl
  have hLU : L ⊆ U := fun y hy hy' ↦ by
    obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hy'
    exact hi ((hg.finite_nonempty_inter_compact hL).mem_toFinset.2 ⟨y, hyi, hy⟩)
  have hh : ∀ᶠ y in 𝓝ˢ (tsupport θ), (∑ i ∈ F, g i ^ 2) y = 1 :=
    eventually_of_mem (hU.mem_nhdsSet.2 (hθL.trans hLU)) fun y hy ↦
      hsum F y fun i hi hyi ↦ hy (mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩)
  have hθK : EqOn θ 1 K := fun y hy ↦ by
    rw [hsum F₀ y fun i hi hyi ↦
      hi ((hg.finite_nonempty_inter_compact hK).mem_toFinset.2 ⟨y, hyi, hy⟩), Pi.one_apply]
  refine ⟨θ, hθK, ?_⟩
  -- On the support `L` of `θ`, only the terms with `i ∈ F` act.
  have hθQ : θ • ContMDiffSection.locallyFiniteSum (fun i ↦ g i • (P ∘ₗ (g i • LinearMap.id))) hQ =
      θ • ∑ i ∈ F, g i • (P ∘ₗ (g i • LinearMap.id)) := by
    ext s x
    simp only [LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hx : x ∈ L
    · rw [ContMDiffSection.locallyFiniteSum_apply_eq_sum hg (fun i s ↦
          (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
            inter_subset_left) hL s hx,
        LinearMap.coe_sum, Finset.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hθL h)]
  rw [smul_sub, hθQ, ← smul_sub]
  exact smul_sum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators hP F g hh

variable {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  {ρ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n V W m}

/-- **Symmetric patched quantization over a locally finite square partition.** Let `P` be a
classical pseudodifferential operator of order `m` from the sections of `E` to those of `F`. For
charts `eᵢ` whose sources lie in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, let
`ρᵢ` be cutoffs whose squares, read on `M`, add up to `1`, and `aᵢ` the symbol of the chart
compression of `P` by `ρᵢ` and `ρᵢ`. If `φᵢ` and `ψᵢ` are cutoffs equal to `1` on the supports of
the `ρᵢ`, with locally finite chart preimages, the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)`
(`TauCeti.sectionPatchedQuantization`) is `∑ᵢ ρᵢ P ρᵢ`, and it differs from `P` by an operator of
order `m - 2`. Since the ordinary patched quantization over a locally finite partition of unity is
`P` modulo order `-∞`
(`TauCeti.sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`), the two
patched quantizations differ by order `m - 2`. This is the locally finite counterpart of
`TauCeti.sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`. -/
theorem sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hρ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (ρ i) 1 x ^ 2 = 1)
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (ρ i) u) ((e i).symm y)))
    (hφ : ∀ i, ∀ y ∈ tsupport (ρ i), φ i y = 1) (hψ : ∀ i, ∀ y ∈ tsupport (ρ i), ψ i y = 1)
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS - P ∈
      sectionClassicalPseudodifferentialOperators (m - 2) := by
  set g := fun i ↦ (e i).complexCutoffPullback (he i) (ρ i) 1
  -- The support of `ρᵢ`, read on `M`, lies in the chart preimage of the support of `φᵢ`.
  have hgS (i : ι) : tsupport (g i) ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
    ((e i).tsupport_complexCutoffPullback_subset (he i) _ _).trans (image_mono fun y hy ↦
      Or.inl (subset_tsupport _ (by simp [hφ i y hy])))
  have hg : LocallyFinite fun i ↦ tsupport (g i) := hS.subset hgS
  have hQ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      LocallyFinite fun i ↦ {x | (g i • (P ∘ₗ (g i • LinearMap.id))) s x ≠ 0} :=
    hg.subset fun i x hx ↦
      (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
        inter_subset_left (ContMDiffSection.mem_tsupport_of_ne_zero _ hx)
  -- Each chart quantization is `ρᵢ P ρᵢ`.
  have key : sectionPatchedQuantization he t t' hE hF φ ψ a hS =
      ContMDiffSection.locallyFiniteSum (fun i ↦ g i • (P ∘ₗ (g i • LinearMap.id))) hQ := by
    ext s x
    rw [sectionPatchedQuantization_apply, ContMDiffSection.locallyFiniteSum_apply]
    simp only [(e _).sectionChartQuantization_eq_smul_comp_comp_smul (he _) _ _ (hE _) (hF _)
      (ha _) (hφ _) (hψ _), g]
  rw [key]
  exact locallyFiniteSum_smul_comp_smul_sub_mem_sectionClassicalPseudodifferentialOperators hP hg
    (fun i ↦ (e i).isCompact_symm_image_tsupport (ρ i) |>.of_isClosed_subset (isClosed_tsupport _)
      ((e i).tsupport_complexCutoffPullback_subset (he i) _ _)) hρ

end LocallyFinite

/-- **On a σ-compact manifold, operators between bundles are symmetric patched quantizations
modulo order `m - 2`.** If `M` is σ-compact, there are points `cᵢ`, charts `eₓ` of the maximal
atlas at every `x` whose sources lie in the base sets of the trivializations of `E` and `F` at `x`,
cutoffs `ρᵢ` in the targets of the charts `e_{cᵢ}` whose squares, read on `M`, add up to `1`, and
cutoffs `φᵢ` equal to `1` on the supports of the `ρᵢ`, whose chart preimages form a locally finite
family, such that every classical pseudodifferential operator `P` of any order `m` from the
sections of `E` to those of `F` differs from the symmetric patched quantization
`∑ᵢ Op_{e_{cᵢ}}(aᵢ)` (`TauCeti.sectionPatchedQuantization`), localized by `φᵢ` on both sides, by an
operator of order `m - 2`. Here `aᵢ` is the symbol of the chart compression of `P` by `ρᵢ` and
`ρᵢ`; the charts and cutoffs do not depend on `P`. This generalizes
`TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`,
for compact `M`. -/
theorem exists_sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators
    [SigmaCompactSpace M] :
    ∃ (ι : Type u) (c : ι → M) (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ x, (e x).source ⊆ (trivializationAt V E x).baseSet)
      (hF : ∀ x, (e x).source ⊆ (trivializationAt W F x).baseSet)
      (ρ φ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ))
      (hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (φ i))),
      (∀ x, ∑ᶠ i, (e (c i)).complexCutoffPullback (he (c i)) (ρ i) 1 x ^ 2 = 1) ∧
        (∀ i, ∀ y ∈ tsupport (ρ i), φ i y = 1) ∧
        ∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          P ∈ sectionClassicalPseudodifferentialOperators m →
            ∃ a : ι → ClassicalSymbol n V W m,
              (∀ i (w : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
                quantizeSchwartzValue (a i).toSymbol.coefficient w y =
                  ρ i y • (trivializationAt W F (c i)).continuousLinearMapAt ℂ ((e (c i)).symm y)
                    (P ((trivializationAt V E (c i)).chartCutoffSection (he (c i)) (hE (c i))
                      (ρ i) w) ((e (c i)).symm y))) ∧
              sectionPatchedQuantization (fun i ↦ he (c i)) (fun i ↦ trivializationAt V E (c i))
                  (fun i ↦ trivializationAt W F (c i)) (fun i ↦ hE (c i)) (fun i ↦ hF (c i)) φ φ
                  a hS - P ∈
                sectionClassicalPseudodifferentialOperators (m - 2) := by
  -- At each `x`, a chart `e x` of the maximal atlas at `x` over which both bundles are trivial.
  choose e he hx hE hF using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  -- Cutoffs `ρᵢ` in the charts `e_{cᵢ}` whose squares add up to `1`, inside open sets `Uᵢ` with
  -- locally finite preimages, and cutoffs `φᵢ = 1` near `supp ρᵢ`, supported in `Uᵢ`.
  obtain ⟨ι, c, ρ, U, hU, hUf, hρ⟩ :=
    exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source e he hx
  choose φ _ hφ hφU using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e (c i)).target, (e (c i)).open_target⟩) (ρ i).hasCompactSupport.isCompact (hU i).1
    (hU i).2.1 (hU i).2.2
  have hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (φ i)) :=
    hUf.subset fun i ↦ image_mono (union_subset (hφU i) (hφU i))
  have hφρ (i : ι) : ∀ y ∈ tsupport (ρ i), φ i y = 1 := fun y hy ↦ (hφ i).self_of_nhdsSet y hy
  -- The pullbacks of the `ρᵢ`, read as complex functions, have squares adding up to `1`.
  have hρ' (x : M) : ∑ᶠ i, (e (c i)).complexCutoffPullback (he (c i)) (ρ i) 1 x ^ 2 = 1 := by
    simp only [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_pow]
    exact (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
      _).symm.trans (by simp [hρ x])
  refine ⟨ι, c, e, he, hE, hF, ρ, φ, hS, hρ', hφρ, fun m P hP ↦ ?_⟩
  choose a ha using fun i ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he (c i))
    (trivializationAt V E (c i)) (hE (c i)) hP (trivializationAt W F (c i)) (hF (c i)) (ρ i) (ρ i)
  exact ⟨a, ha, sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators
    (fun i ↦ hE (c i)) (fun i ↦ hF (c i)) hP hρ' ha hφρ hφρ hS⟩

/-! ### Operators on a compact manifold -/

section Compact

variable [CompactSpace M]

/-- **On a compact manifold, operators between bundles are symmetric patched quantizations modulo
order `m - 2`.** If `M` is compact, there are finitely many points `x`, charts `eₓ` of the maximal
atlas whose sources lie in the base sets of the trivializations of `E` and `F` at `x`, cutoffs `ρₓ`
in their targets whose squares, read on `M`, add up to `1`, and cutoffs `φₓ` equal to `1` on the
supports of the `ρₓ`, such that every classical pseudodifferential operator `P` of any order `m`
from the sections of `E` to those of `F` differs from the symmetric patched quantization
`∑ₓ Op_{eₓ}(aₓ)`, localized by `φₓ` on both sides, by an operator of order `m - 2`. Here `aₓ` is the
symbol of the chart compression of `P` by `ρₓ` and `ρₓ`; the charts and cutoffs do not depend on
`P`. -/
theorem exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators :
    ∃ (s : Finset M) (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ x, (e x).source ⊆ (trivializationAt V E x).baseSet)
      (hF : ∀ x, (e x).source ⊆ (trivializationAt W F x).baseSet)
      (ρ φ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)),
      ∑ x ∈ s, (e x).complexCutoffPullback (he x) (ρ x) 1 ^ 2 = 1 ∧
        (∀ x, ∀ y ∈ tsupport (ρ x), φ x y = 1) ∧
        ∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          P ∈ sectionClassicalPseudodifferentialOperators m →
            ∃ a : ∀ _ : M, ClassicalSymbol n V W m,
              (∀ x (w : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
                quantizeSchwartzValue (a x).toSymbol.coefficient w y =
                  ρ x y • (trivializationAt W F x).continuousLinearMapAt ℂ ((e x).symm y)
                    (P ((trivializationAt V E x).chartCutoffSection (he x) (hE x) (ρ x) w)
                      ((e x).symm y))) ∧
              ∑ x ∈ s, (e x).sectionChartQuantization (he x) (trivializationAt V E x)
                  (trivializationAt W F x) (φ x) (φ x)
                  (((e x).symm_image_tsupport_subset_source (φ x)).trans (hF x))
                  (((e x).symm_image_tsupport_subset_source (φ x)).trans (hE x)) (a x) - P ∈
                sectionClassicalPseudodifferentialOperators (m - 2) := by
  -- At each `x`, a chart `e x` of the maximal atlas at `x` over which both bundles are trivial.
  choose e he hx hE hF using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  -- Cutoffs `ρ x` in the charts `e x` at the finitely many `x ∈ s` whose squares add up to `1`,
  -- and cutoffs `φ x` equal to `1` near their supports.
  obtain ⟨s, ρ, hρ⟩ := exists_sum_sq_complexCutoffPullback_eq_one e he hx
  choose φ hφ using fun x ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (ρ x).hasCompactSupport.isCompact (ρ x).tsupport_subset
  have hφρ (x : M) : ∀ y ∈ tsupport (ρ x), φ x y = 1 := fun y hy ↦ (hφ x).1.self_of_nhdsSet y hy
  refine ⟨s, e, he, hE, hF, ρ, φ, hρ, hφρ, fun m P hP ↦ ?_⟩
  choose a ha using fun x ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he x)
    (trivializationAt V E x) (hE x) hP (trivializationAt W F x) (hF x) (ρ x) (ρ x)
  exact ⟨a, ha, sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators hE
    hF hP hρ (fun x _ ↦ ha x) (fun x _ ↦ hφρ x) fun x _ ↦ hφρ x⟩

end Compact

end TauCeti
