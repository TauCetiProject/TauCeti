/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization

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

On a compact manifold such data exist once and for all
(`TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`):
there are finitely many charts, each with its source inside the base sets of the preferred
trivializations of `E` and `F` at a point, and cutoffs in them, such that every classical
pseudodifferential operator `P` of every order `m` is a sum of chart quantizations of classical
symbols of order `m` modulo order `m - 2`, the symbols being those of the symmetric compressions
`ρᵢ P ρᵢ`. The square partition is supplied by `TauCeti.exists_sum_sq_complexCutoffPullback_eq_one`.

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

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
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
  -- The chart at `x`, restricted to the base sets of the trivializations of `E` and `F` at `x`.
  set U : M → Set M := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet
  have hU (x : M) : IsOpen (U x) :=
    (trivializationAt V E x).open_baseSet.inter (trivializationAt W F x).open_baseSet
  set e : M → OpenPartialHomeomorph M (CoordinateSpace n) := fun x ↦ (chartAt _ x).restr (U x)
  have he (x : M) : e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) (hU x)
  have hsource (x : M) : (e x).source = (chartAt _ x).source ∩ U x :=
    (chartAt _ x).restr_source' _ (hU x)
  have hE (x : M) : (e x).source ⊆ (trivializationAt V E x).baseSet :=
    (hsource x).subset.trans (inter_subset_right.trans inter_subset_left)
  have hF (x : M) : (e x).source ⊆ (trivializationAt W F x).baseSet :=
    (hsource x).subset.trans (inter_subset_right.trans inter_subset_right)
  -- Cutoffs `ρ x` in the charts `e x` at the finitely many `x ∈ s` whose squares add up to `1`,
  -- and cutoffs `φ x` equal to `1` near their supports.
  obtain ⟨s, ρ, hρ⟩ := exists_sum_sq_complexCutoffPullback_eq_one e he fun x ↦ by
    rw [hsource x]
    exact ⟨mem_chart_source _ x, mem_baseSet_trivializationAt V E x,
      mem_baseSet_trivializationAt W F x⟩
  choose φ hφ using fun x ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (ρ x).hasCompactSupport.isCompact (ρ x).tsupport_subset
  refine ⟨s, e, he, hE, hF, ρ, φ, hρ, fun m P hP ↦ ?_⟩
  choose a ha using fun x ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he x)
    (trivializationAt V E x) (hE x) hP (trivializationAt W F x) (hF x) (ρ x) (ρ x)
  have hφρ (x : M) : ∀ y ∈ tsupport (ρ x), φ x y = 1 := fun y hy ↦ (hφ x).1.self_of_nhdsSet y hy
  exact ⟨a, ha, sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators hE
    hF hP hρ (fun x _ ↦ ha x) (fun x _ ↦ hφρ x) fun x _ ↦ hφρ x⟩

end Compact

end TauCeti
