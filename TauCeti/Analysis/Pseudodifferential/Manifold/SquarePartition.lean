/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Commutator
public import TauCeti.Analysis.Pseudodifferential.Manifold.PatchedQuantization
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Symmetric quantization over locally finite square partitions of unity

Let `M` be a manifold modelled on `ℝⁿ` and `P` a classical pseudodifferential operator of order
`m` on `M`. For finitely many smooth functions `gᵢ` with `∑ᵢ gᵢ² = 1`, the symmetric localization
`∑ᵢ gᵢ P gᵢ` is `P` modulo order `m - 2`
(`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`), since
`∑ᵢ gᵢ P gᵢ - P = -½ ∑ᵢ [[P, gᵢ], gᵢ]`. On a noncompact manifold a square partition of unity is
infinite, and this file proves the same for locally finite families: if the `gᵢ` have compact
supports forming a locally finite family and `∑ᵢ gᵢ² = 1`, the locally finite sum `∑ᵢ gᵢ P gᵢ` is
`P` modulo order `m - 2`
(`TauCeti.locallyFiniteSum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`).

The proof localizes, as membership in the class is local
(`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`). Near a compact set
only finitely many `gᵢ` act. If `θ` is a cutoff and the finitely many `gᵢ` have `h = ∑ᵢ gᵢ² = 1`
only near the support of `θ`, rather than everywhere, the double commutators give

`2 θ (∑ᵢ gᵢ P gᵢ - P) = θ P (h - 1) - θ ∑ᵢ [[P, gᵢ], gᵢ]`,

and `θ P (h - 1)` has order `-∞` by pseudolocality
(`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`), so
`θ (∑ᵢ gᵢ P gᵢ - P)` has order `m - 2`
(`TauCeti.mulLeft_comp_sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`).

Read in charts, this is the comparison of the symmetric patched quantization with `P`: for cutoffs
`ρᵢ` in charts `eᵢ` whose squares, read on `M`, add up to `1`, and the symbols `aᵢ` of the chart
compressions `ρᵢ P ρᵢ`, the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.patchedQuantization`)
is `P` modulo order `m - 2`
(`TauCeti.patchedQuantization_sub_mem_classicalPseudodifferentialOperators`). Hence it differs from
the ordinary patched quantization over a partition of unity, which is `P` modulo order `-∞`
(`TauCeti.sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`), by an operator of
order `m - 2`
(`TauCeti.patchedQuantization_sub_patchedQuantization_mem_classicalPseudodifferentialOperators`).
These are the locally finite counterparts of
`TauCeti.sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators` and
`TauCeti.sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators`.

The order `m - 2` cannot be improved to `-∞`: on `ℝ`, with `D = -i ∂`, square partitions give
`∑ᵢ χᵢ D² χᵢ = D² + ∑ᵢ (χᵢ')²`.

Such data exist once and for all. Given a chart `eₓ` of the maximal atlas at each point `x`, a
σ-compact manifold carries points `cᵢ`, cutoffs `ρᵢ` in the charts `e_{cᵢ}` whose squares, read on
`M`, add up to `1`, and cutoffs `φᵢ` equal to `1` on the supports of the `ρᵢ` with locally finite
chart preimages, such that every classical pseudodifferential operator `P` of every order `m` is the
symmetric patched quantization of the symbols of its compressions `ρᵢ P ρᵢ`, localized by `φᵢ` on
both sides, modulo order `m - 2`
(`TauCeti.exists_patchedQuantization_sub_mem_classicalPseudodifferentialOperators`). On a compact
manifold finitely many charts suffice, and the patched quantization is a finite sum of chart
quantizations
(`TauCeti.exists_sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators`). These are the
scalar counterparts of
`TauCeti.exists_sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators` and
`TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`
for operators between vector bundles. The square partition is supplied by
`TauCeti.exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source`.

## Main results

* `TauCeti.locallyFiniteSum_mulLeft_comp_comp_mulLeft_mem_classicalPseudodifferentialOperators`:
  `∑ᵢ gᵢ P gᵢ` over a locally finite family of compactly supported functions has order `m`.
* `TauCeti.locallyFiniteSum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`:
  over a locally finite square partition of unity, `∑ᵢ gᵢ P gᵢ - P` has order `m - 2`.
* `TauCeti.patchedQuantization_sub_mem_classicalPseudodifferentialOperators`: the symmetric patched
  quantization over a locally finite square partition of unity in charts is `P` modulo order
  `m - 2`.
* `TauCeti.patchedQuantization_sub_patchedQuantization_mem_classicalPseudodifferentialOperators`:
  it differs from the ordinary patched quantization by an operator of order `m - 2`.
* `TauCeti.exists_patchedQuantization_sub_mem_classicalPseudodifferentialOperators`: on a σ-compact
  manifold, fixed charts and locally finite square cutoffs exhibit every classical
  pseudodifferential operator as a symmetric patched quantization modulo order `m - 2`.
* `TauCeti.exists_sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators`: on a compact
  manifold, finitely many fixed charts and square cutoffs do the same with a finite sum of chart
  quantizations.

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ} {ι : Type*}

/-! ### Square partitions near a compact set -/

/-- **Square partitions near the support of a cutoff.** If `P` is a classical pseudodifferential
operator of order `m`, and finitely many smooth functions `gᵢ` have `∑ᵢ gᵢ² = 1` near the support
of a smooth function `θ`, then `θ (∑ᵢ gᵢ P gᵢ - P)` has order `m - 2`, as for
`∑ᵢ gᵢ² = 1` everywhere
(`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`). -/
theorem mulLeft_comp_sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) {s : Finset ι}
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ∀ᶠ y in 𝓝ˢ (tsupport θ), ∑ i ∈ s, g i y ^ 2 = 1) :
    LinearMap.mulLeft ℂ θ ∘ₗ
        (∑ i ∈ s, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) - P) ∈
      classicalPseudodifferentialOperators (m - 2) := by
  set h := ∑ i ∈ s, g i ^ 2 with hdef
  have hh (y : M) : h y = ∑ i ∈ s, g i y ^ 2 := by simp [hdef]
  -- `h = 1` on an open set `U` containing the support of `θ`.
  obtain ⟨U, hU, hθU, hUh⟩ := mem_nhdsSet_iff_exists.1 hg
  have hU1 {y : M} (hy : y ∈ U) : h y = 1 := (hh y).trans (hUh hy)
  have hθh : θ * h = θ := by
    ext y
    by_cases hy : y ∈ U
    · simp [hU1 hy]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hθU h)]
  have hsub : Function.support ⇑(h - 1) ⊆ Uᶜ := fun y hy hyU ↦ hy (by simp [hU1 hyU])
  have hdisj : Disjoint (tsupport θ) (tsupport ⇑(h - 1)) :=
    (disjoint_compl_right.mono_left hθU).mono_right (closure_minimal hsub hU.isClosed_compl)
  have hsmooth := mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hdisj
  -- `2 θ (∑ᵢ gᵢ P gᵢ - P) = θ P (h - 1) - θ ∑ᵢ [[P, gᵢ], gᵢ]`.
  have key : (2 : ℂ) • (LinearMap.mulLeft ℂ θ ∘ₗ
      (∑ i ∈ s, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) - P)) =
      LinearMap.mulLeft ℂ θ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (h - 1) -
        LinearMap.mulLeft ℂ θ ∘ₗ ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) := by
    ext f : 1
    have hsq (b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
        smulCommutator ℂ b (smulCommutator ℂ b P) f =
          P (b ^ 2 * f) - 2 * (b * P (b * f)) + b ^ 2 * P f := by
      simp only [smulCommutator_apply_apply, smul_eq_mul]
      ring_nf
    have hPh : ∑ i ∈ s, P (g i ^ 2 * f) = P (h * f) := by
      rw [← map_sum, ← Finset.sum_mul]
    rw [two_smul]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.mulLeft_apply, hsq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hPh, ← Finset.sum_mul, ← Finset.mul_sum, map_sub, sub_mul, one_mul]
    linear_combination (P f) * hθh
  have : LinearMap.mulLeft ℂ θ ∘ₗ
      (∑ i ∈ s, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) - P) =
      (2⁻¹ : ℂ) • (LinearMap.mulLeft ℂ θ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (h - 1) -
        LinearMap.mulLeft ℂ θ ∘ₗ ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P)) := by
    rw [← key, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (sub_mem
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hsmooth)
    (mulLeft_comp_mem_classicalPseudodifferentialOperators
      (sum_smulCommutator_smulCommutator_mem_classicalPseudodifferentialOperators hP g) θ))

/-! ### Locally finite square partitions -/

section LocallyFinite

variable {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {hQ : ∀ f, LocallyFinite fun i ↦ Function.support
    ((LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) f)}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The output of `g P g` is supported in the support of `g`. -/
private theorem tsupport_mulLeft_comp_comp_mulLeft_subset
    (g f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport ((LinearMap.mulLeft ℂ g ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g) f) ⊆ tsupport g := by
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
  exact tsupport_mul_subset_left

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Symmetric localization over a locally finite family.** If `P` is a classical
pseudodifferential operator of order `m` and the smooth functions `gᵢ` have compact supports
forming a locally finite family, then the locally finite sum `∑ᵢ gᵢ P gᵢ` is a classical
pseudodifferential operator of order `m`. -/
theorem locallyFiniteSum_mulLeft_comp_comp_mulLeft_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) (hgc : ∀ i, HasCompactSupport (g i))
    (hg : LocallyFinite fun i ↦ tsupport (g i)) :
    ContMDiffMap.locallyFiniteSum
        (fun i ↦ LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) hQ ∈
      classicalPseudodifferentialOperators m := by
  refine locallyFiniteSum_mem_classicalPseudodifferentialOperators hg (fun i ↦ hgc i)
    (fun i ↦ mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hP _) _)
    (fun i ↦ tsupport_mulLeft_comp_comp_mulLeft_subset (g i)) fun i f hf ↦ ?_
  -- A function vanishing near the support of `gᵢ` is killed by the right factor `gᵢ`.
  have h0 : LinearMap.mulLeft ℂ (g i) f = 0 := by
    ext y
    by_cases hy : y ∈ tsupport (g i)
    · simp [hf.self_of_nhdsSet y hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  simp [h0]

/-- **Locally finite square partitions reproduce an operator modulo order `m - 2`.** If `P` is a
classical pseudodifferential operator of order `m`, and the smooth functions `gᵢ` have compact
supports forming a locally finite family with `∑ᵢ gᵢ² = 1`, then `∑ᵢ gᵢ P gᵢ - P` has order
`m - 2`. This is the locally finite counterpart of
`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`. -/
theorem locallyFiniteSum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) (hgc : ∀ i, HasCompactSupport (g i))
    (hg : LocallyFinite fun i ↦ tsupport (g i)) (hsq : ∀ y, ∑ᶠ i, g i y ^ 2 = 1) :
    ContMDiffMap.locallyFiniteSum
        (fun i ↦ LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) hQ - P ∈
      classicalPseudodifferentialOperators (m - 2) := by
  have hQm := locallyFiniteSum_mulLeft_comp_comp_mulLeft_mem_classicalPseudodifferentialOperators
    (hQ := hQ) hP hgc hg
  refine mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem
    (mem_classicalPseudodifferentialOperators_iff.1 (sub_mem hQm hP)).1 fun K hK ↦ ?_
  -- Cutoffs `θ = 1` near `K` and `θ₂ = 1` near the support of `θ`. Only the finitely many `gᵢ`
  -- whose supports meet the compact support `L` of `θ₂` act there.
  obtain ⟨θ, hθc, hθ⟩ :=
    hK.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨θ₂, hθ₂c, hθ₂⟩ := IsCompact.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n) hθc
  set L := tsupport θ₂
  set F := (hg.finite_nonempty_inter_compact hθ₂c).toFinset
  have hF (y : M) (hy : y ∈ L) : ∑ᶠ i, g i y ^ 2 = ∑ i ∈ F, g i y ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦
      (hg.finite_nonempty_inter_compact hθ₂c).mem_toFinset.2
        ⟨y, subset_tsupport _ (by simpa using hi), hy⟩
  have hL : ∀ᶠ y in 𝓝ˢ (tsupport (ContMDiffMap.ofReal θ)), ∑ i ∈ F, g i y ^ 2 = 1 := by
    rw [ContMDiffMap.tsupport_ofReal]
    filter_upwards [hθ₂] with y hy
    rw [← hF y (subset_tsupport _ (by simp [hy])), hsq]
  refine ⟨ContMDiffMap.ofReal θ, fun y hy ↦ by simp [hθ.self_of_nhdsSet y hy], ?_⟩
  -- On the support of `θ`, the locally finite sum is the finite sum over `F`.
  have heq : LinearMap.mulLeft ℂ (ContMDiffMap.ofReal θ) ∘ₗ
      (ContMDiffMap.locallyFiniteSum
        (fun i ↦ LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) hQ - P) =
      LinearMap.mulLeft ℂ (ContMDiffMap.ofReal θ) ∘ₗ
        (∑ i ∈ F, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) - P) := by
    ext f y
    by_cases hy : θ y = 0
    · simp [hy]
    have hyL : y ∈ L := subset_tsupport _ (by
      simp [(hθ₂.filter_mono (nhds_le_nhdsSet (subset_tsupport _ hy))).self_of_nhds])
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.mul_apply, Pi.sub_apply,
      ContMDiffMap.locallyFiniteSum_apply_eq_sum hg
        (fun i ↦ tsupport_mulLeft_comp_comp_mulLeft_subset (g i)) hθ₂c f hyL]
    simp [F]
  rw [heq]
  exact mulLeft_comp_sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators
    hP hL

end LocallyFinite

/-! ### Symmetric patched quantization -/

section PatchedQuantization

variable {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ρ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n ℂ ℂ m}

/-- **Symmetric patched quantization over a locally finite square partition of unity.** Let `ρᵢ`
be cutoffs in charts `eᵢ` whose squares, read on `M`, add up to `1`, and `aᵢ` the symbol of the
chart compression of a classical pseudodifferential operator `P` of order `m` by `ρᵢ` and `ρᵢ`. If
`φᵢ` and `ψᵢ` are cutoffs equal to `1` on the supports of the `ρᵢ`, with locally finite chart
preimages, the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.patchedQuantization`) differs from
`P` by an operator of order `m - 2`. -/
theorem patchedQuantization_sub_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ∀ y, ∑ᶠ i, (e i).cutoffPullback (he i) (ρ i) 1 y ^ 2 = 1)
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (ρ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i, EqOn (φ i) 1 (tsupport (ρ i))) (hψ : ∀ i, EqOn (ψ i) 1 (tsupport (ρ i)))
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) :
    patchedQuantization he φ ψ a hS - P ∈ classicalPseudodifferentialOperators (m - 2) := by
  set g := fun i ↦ (e i).complexCutoffPullback (he i) (ρ i) 1
  have hgS (i : ι) : tsupport (g i) ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
    ((e i).tsupport_complexCutoffPullback_subset (he i) _ _).trans (image_mono fun y hy ↦
      Or.inl (subset_tsupport _ (by simp [hφ i hy])))
  have hg : LocallyFinite fun i ↦ tsupport (g i) := hS.subset hgS
  have hQ (f) : LocallyFinite fun i ↦ Function.support
      ((LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) f) :=
    hg.subset fun i ↦ (subset_tsupport _).trans (tsupport_mulLeft_comp_comp_mulLeft_subset (g i) f)
  -- The patched quantization is the locally finite sum `∑ᵢ ρᵢ P ρᵢ`.
  have heq : patchedQuantization he φ ψ a hS = ContMDiffMap.locallyFiniteSum
      (fun i ↦ LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i)) hQ := by
    ext f x
    rw [patchedQuantization_apply, ContMDiffMap.locallyFiniteSum_apply]
    simp only [(e _).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he _) (ha _) (hφ _) (hψ _),
      g]
  -- The squares of the complex cutoffs add up to `1`.
  have hsq (y : M) : ∑ᶠ i, g i y ^ 2 = 1 := by
    rw [finsum_complexCutoffPullback_one_pow_apply he, hρ y, Complex.ofReal_one]
  rw [heq]
  exact locallyFiniteSum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators hP
    (fun i ↦ (((e i).isCompact_symm_image_tsupport (ρ i)).of_isClosed_subset (isClosed_tsupport _)
      ((e i).tsupport_complexCutoffPullback_subset (he i) _ _))) hg hsq

/-- **The symmetric and the ordinary patched quantizations differ by order `m - 2`.** The symmetric
patched quantization of `P` over a locally finite square partition of unity
(`TauCeti.patchedQuantization_sub_mem_classicalPseudodifferentialOperators`) and the ordinary
patched quantization over a locally finite partition of unity
(`TauCeti.sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`), over possibly
different charts and cutoffs, differ by an operator of order `m - 2`. -/
theorem patchedQuantization_sub_patchedQuantization_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ∀ y, ∑ᶠ i, (e i).cutoffPullback (he i) (ρ i) 1 y ^ 2 = 1)
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (ρ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i, EqOn (φ i) 1 (tsupport (ρ i))) (hψ : ∀ i, EqOn (ψ i) 1 (tsupport (ρ i)))
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    {κ : Type*} {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ρ' χ' φ' ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    {b : κ → ClassicalSymbol n ℂ ℂ m}
    (hρ' : ∀ x, ∑ᶠ j, (e' j).complexCutoffPullback (he' j) (ρ' j) 1 x = 1)
    (hχ' : ∀ j, ∀ᶠ y in 𝓝ˢ (tsupport (ρ' j)), χ' j y = 1)
    (hb : ∀ j (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (b j).toSymbol.coefficient u x =
        (e' j).complexChartCompression (he' j) (ρ' j) (χ' j) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ' : ∀ j, EqOn (φ' j) 1 (tsupport (ρ' j))) (hψ' : ∀ j, EqOn (ψ' j) 1 (tsupport (χ' j)))
    (hS' : LocallyFinite fun j ↦ (e' j).symm '' (tsupport (φ' j) ∪ tsupport (ψ' j))) :
    patchedQuantization he φ ψ a hS - patchedQuantization he' φ' ψ' b hS' ∈
      classicalPseudodifferentialOperators (m - 2) := by
  rw [← sub_add_sub_cancel _ P]
  exact add_mem (patchedQuantization_sub_mem_classicalPseudodifferentialOperators hP hρ ha hφ hψ hS)
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _
      (sub_patchedQuantization_mem_smoothingPseudodifferentialOperators he' φ' ψ' b hP hρ' hχ' hb
        hφ' hψ' hS'))

end PatchedQuantization

/-! ### Existence of symmetric patched quantizations -/

section Existence

variable (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
  (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (hmem : ∀ x, x ∈ (e x).source)

include hmem in
/-- **On a σ-compact manifold, operators are symmetric patched quantizations modulo order
`m - 2`.** Let `M` be σ-compact, with a chart `eₓ` of the maximal atlas at each point `x`. There are
points `cᵢ`, cutoffs `ρᵢ` in the targets of the charts `e_{cᵢ}` whose squares, read on `M`, add up
to `1`, and cutoffs `φᵢ` equal to `1` on the supports of the `ρᵢ`, whose chart preimages form a
locally finite family, such that every classical pseudodifferential operator `P` of any order `m`
differs from the symmetric patched quantization `∑ᵢ Op_{e_{cᵢ}}(aᵢ)`
(`TauCeti.patchedQuantization`), localized by `φᵢ` on both sides, by an operator of order `m - 2`.
Here `aᵢ` is the symbol of the chart compression of `P` by `ρᵢ` and `ρᵢ`; the charts and cutoffs do
not depend on `P`. The charts may be the preferred ones, `eₓ = chartAt x`. This is the square
counterpart of `TauCeti.exists_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`,
and the scalar counterpart of
`TauCeti.exists_sectionPatchedQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`. -/
theorem exists_patchedQuantization_sub_mem_classicalPseudodifferentialOperators
    [SigmaCompactSpace M] :
    ∃ (ι : Type u) (c : ι → M) (ρ φ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ))
      (hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (φ i))),
      (∀ y, ∑ᶠ i, (e (c i)).cutoffPullback (he (c i)) (ρ i) 1 y ^ 2 = 1) ∧
        (∀ i, EqOn (φ i) 1 (tsupport (ρ i))) ∧
        ∀ (m : ℝ) (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          P ∈ classicalPseudodifferentialOperators m →
            ∃ a : ι → ClassicalSymbol n ℂ ℂ m,
              (∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
                quantizeSchwartzValue (a i).toSymbol.coefficient u x =
                  (e (c i)).complexChartCompression (he (c i)) (ρ i) (ρ i) P
                    (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) ∧
              patchedQuantization (fun i ↦ he (c i)) φ φ a hS - P ∈
                classicalPseudodifferentialOperators (m - 2) := by
  -- Cutoffs `ρᵢ` whose squares add up to `1`, inside open sets `Uᵢ` with locally finite chart
  -- preimages, and cutoffs `φᵢ = 1` near `supp ρᵢ`, supported in `Uᵢ`.
  obtain ⟨ι, c, ρ, U, hU, hUf, hρ⟩ :=
    exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_of_mem_source e he hmem
  choose φ _ hφ hφU using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e (c i)).target, (e (c i)).open_target⟩) (ρ i).hasCompactSupport.isCompact (hU i).1
    (hU i).2.1 (hU i).2.2
  have hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (φ i)) :=
    hUf.subset fun i ↦ image_mono (union_subset (hφU i) (hφU i))
  have hφρ (i : ι) : EqOn (φ i) 1 (tsupport (ρ i)) := fun y hy ↦ (hφ i).self_of_nhdsSet y hy
  refine ⟨ι, c, ρ, φ, hS, hρ, hφρ, fun m P hP ↦ ?_⟩
  choose a ha using fun i ↦
    (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e (c i)) (he (c i)) (ρ i) (ρ i)
  exact ⟨a, ha,
    patchedQuantization_sub_mem_classicalPseudodifferentialOperators hP hρ ha hφρ hφρ hS⟩

include hmem in
/-- **On a compact manifold, operators are symmetric patched quantizations modulo order `m - 2`.**
Let `M` be compact, with a chart `eₓ` of the maximal atlas at each point `x`. There are finitely
many points `x`, cutoffs `ρₓ` in the targets of the charts `eₓ` whose squares, read on `M`, add up
to `1`, and cutoffs `φₓ` equal to `1` on the supports of the `ρₓ`, such that every classical
pseudodifferential operator `P` of any order `m` differs from the symmetric patched operator
`∑ₓ Op_{eₓ}(aₓ)`, localized by `φₓ` on both sides, by an operator of order `m - 2`. Here `aₓ` is the
symbol of the chart compression of `P` by `ρₓ` and `ρₓ`; the charts and cutoffs do not depend on
`P`. This is the scalar counterpart of
`TauCeti.exists_sum_sectionChartQuantization_sub_mem_sectionClassicalPseudodifferentialOperators`.
-/
theorem exists_sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators
    [CompactSpace M] :
    ∃ (s : Finset M) (ρ φ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)),
      ∑ x ∈ s, (e x).complexCutoffPullback (he x) (ρ x) 1 ^ 2 = 1 ∧
        (∀ x, EqOn (φ x) 1 (tsupport (ρ x))) ∧
        ∀ (m : ℝ) (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          P ∈ classicalPseudodifferentialOperators m →
            ∃ a : M → ClassicalSymbol n ℂ ℂ m,
              (∀ x (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
                quantizeSchwartzValue (a x).toSymbol.coefficient u y =
                  (e x).complexChartCompression (he x) (ρ x) (ρ x) P
                    (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
              ∑ x ∈ s, (e x).chartQuantization (he x) (φ x) (φ x) (a x) - P ∈
                classicalPseudodifferentialOperators (m - 2) := by
  -- Cutoffs `ρₓ` at the finitely many `x ∈ s` whose squares add up to `1`, and cutoffs `φₓ`
  -- equal to `1` near their supports.
  obtain ⟨s, ρ, hρ⟩ := exists_sum_sq_complexCutoffPullback_eq_one e he hmem
  choose φ hφ using fun x ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (ρ x).hasCompactSupport.isCompact (ρ x).tsupport_subset
  have hφρ (x : M) : EqOn (φ x) 1 (tsupport (ρ x)) := fun y hy ↦ (hφ x).1.self_of_nhdsSet y hy
  refine ⟨s, ρ, φ, hρ, hφρ, fun m P hP ↦ ?_⟩
  choose a ha using fun x ↦
    (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e x) (he x) (ρ x) (ρ x)
  exact ⟨a, ha, sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators hP hρ
    (fun x _ ↦ ha x) (fun x _ ↦ hφρ x) fun x _ ↦ hφρ x⟩

end Existence

end TauCeti
