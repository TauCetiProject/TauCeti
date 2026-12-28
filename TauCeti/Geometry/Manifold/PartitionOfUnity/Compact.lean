/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Smooth cutoff functions and finite partitions of unity on compact sets

On a Hausdorff manifold modelled on a finite-dimensional real space, a compact set `K` inside an
open set `W` has a smooth cutoff function: a smooth `σ : M → [0, 1]`, equal to `1` on a
neighbourhood of `K`, whose support is a compact subset of `W`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`), also as a bundled smooth map
(`IsCompact.exists_contMDiffMap_one_nhds_hasCompactSupport`). Applied twice around a compact subset
`K` of an open set `O`, it gives nested cutoffs: `f = 1` near `K` and `f₁ = 1` on the support of
`f`, with `f₁` supported in `O` (`IsCompact.exists_nested_contMDiffMap_cutoffs`). Applied to
disjoint neighbourhoods of disjoint compact sets `A` and `B`, it gives cutoffs equal to `1` near
`A` and near `B` with disjoint supports (`IsCompact.exists_contMDiffMap_cutoffs_of_disjoint`).

Mathlib's smooth Urysohn lemma `exists_contMDiffMap_one_nhds_of_subset_interior` gives such a
function for a closed set, but assumes the manifold σ-compact and does not make the support
compact. Here neither is needed, since finitely many bump functions cover `K`. Cutoffs of this
form extend a vector field given near a compact set to a compactly supported one, and so a
complete one. For the same reason a compact set has a smooth bump covering indexed by a finite type
and subordinate to any given neighbourhoods of its points
(`IsCompact.exists_smoothBumpCovering_isSubordinate`), the input of Mathlib's Whitney embedding
`SmoothBumpCovering.embeddingPiTangent`. On a `C^n` manifold (`n ≤ ∞`), a `SmoothBumpCovering`
yields a continuous `BumpCovering` (`SmoothBumpCovering.toBumpCoveringOfIsManifold`) and hence a
finite `C^n` partition of unity, which regroups over any cover assignment
(`PartitionOfUnity.exists_finset_contMDiff_sum_eq_one`). Thus a compact set has a finite `C^n`
partition of unity subordinate to any open cover (`IsCompact.exists_finset_contMDiff_sum_eq_one`),
requiring neither σ-compactness nor `C^∞` regularity of the manifold
(`BumpCovering.contMDiff_toPartitionOfUnity_of_contMDiff`); in the smooth case finitely many
functions subordinate to the cover sum to one on `K`
(`IsCompact.exists_finite_smooth_sum_eq_one_subordinate`). Such a family splits a compactly
supported smooth cutoff `χ` near a fibre of a continuous map `f`, as `∑ ρ i χ` with pieces in given
neighbourhoods plus a remainder whose support `f` maps away from a given point
(`HasCompactSupport.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul`). Any
compactly supported `C^k` vector field decomposes into a finite sum of `C^k` vector fields
subordinate to a cover of its support (`HasCompactSupport.exists_subordinate_vectorField_sum`).

The cutoff construction, smoothing a finite sum of bump functions by `Real.smoothTransition`,
follows the bump cover in the proof of `TauCeti.exists_vectorField_mvfderiv_eq_neg_one`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

section

variable [IsManifold I ∞ M]

variable (I) in
/-- **A smooth cutoff around a compact set.** If `K` is a compact subset of an open set `W` of a
Hausdorff manifold modelled on a finite-dimensional space, there is a smooth function
`σ : M → [0, 1]` equal to `1` on a neighbourhood of `K` whose topological support is a compact
subset of `W`. -/
theorem IsCompact.exists_contMDiff_one_nhds_tsupport_subset {K W : Set M} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ σ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ σ ∧ (∀ᶠ x in 𝓝ˢ K, σ x = 1) ∧ HasCompactSupport σ ∧
      tsupport σ ⊆ W ∧ ∀ x, σ x ∈ Icc 0 1 := by
  -- Bump functions at the points of `K` supported in `W`; finitely many of the open sets where
  -- one of them is `1` cover `K`.
  choose ρ hρ using fun x : K ↦
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1 (hW.mem_nhds
        (hKW x.property))
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ interior {y | ρ ⟨x, hx⟩ y = 1})
    fun x hx ↦ interior_mem_nhds.2 (ρ ⟨x, hx⟩).eventuallyEq_one
  -- Smoothing the sum of these bumps by a smooth step function gives a cutoff which is `1` where
  -- one of them is, and `0` off their supports.
  set C := ⋃ i ∈ t, tsupport (ρ i)
  have hC : IsCompact C := t.isCompact_biUnion fun i _ ↦ (ρ i).hasCompactSupport
  have hσC : ∀ y ∉ C, Real.smoothTransition (∑ i ∈ t, ρ i y) = 0 := fun y hy ↦ by
    have h0 : ∀ i ∈ t, ρ i y = 0 := fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_iUnion₂.2 ⟨i, hi, h⟩)
    simp [Finset.sum_eq_zero h0]
  have hsupp : tsupport (fun y ↦ Real.smoothTransition (∑ i ∈ t, ρ i y)) ⊆ C :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ mem_support.1 hy (hσC y h)) hC.isClosed
  refine ⟨fun y ↦ Real.smoothTransition (∑ i ∈ t, ρ i y),
    Real.smoothTransition.contDiff.contMDiff.comp (ContMDiff.sum fun i _ ↦ (ρ i).contMDiff),
    ?_, hC.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (iUnion₂_subset fun i _ ↦ (hρ i).2),
    fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  filter_upwards [(isOpen_biUnion fun _ _ ↦ isOpen_interior).mem_nhdsSet.2 ht] with y hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  refine Real.smoothTransition.one_of_one_le ?_
  have := Finset.single_le_sum (fun j _ ↦ (ρ j).nonneg) hi (f := fun j ↦ ρ j y)
  rwa [(interior_subset hyi : ρ i y = 1)] at this

variable (I) in
/-- **A bundled smooth cutoff around a compact set.** A compact subset `K` of a Hausdorff manifold
modelled on a finite-dimensional space has a smooth compactly supported function `χ : C^∞(M, ℝ)`
equal to `1` on a neighbourhood of `K`. -/
theorem IsCompact.exists_contMDiffMap_one_nhds_hasCompactSupport {K : Set M} (hK : IsCompact K) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨χ, hχ, h1, hc, -, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  exact ⟨⟨χ, hχ⟩, hc, h1⟩

variable (I) in
/-- **Nested smooth cutoffs around a compact set.** Around a compact subset `K` of an open set `O`
of a Hausdorff manifold modelled on a finite-dimensional space, there are smooth functions `f` and
`f₁` with `f = 1` on a neighbourhood of `K`, `f₁ = 1` on the topological support of `f`, and the
topological support of `f₁` contained in `O`. -/
theorem IsCompact.exists_nested_contMDiffMap_cutoffs {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f f₁ : C^∞⟮I, M; ℝ⟯, (∀ᶠ z in 𝓝ˢ K, f z = 1) ∧ (∀ z ∈ tsupport f, f₁ z = 1) ∧
      tsupport f₁ ⊆ O := by
  obtain ⟨f, hf, hf1, hfc, hfO, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hO hKO
  obtain ⟨f₁, hf₁, hf₁1, -, hf₁O, -⟩ :=
    hfc.isCompact.exists_contMDiff_one_nhds_tsupport_subset I hO hfO
  exact ⟨⟨f, hf⟩, ⟨f₁, hf₁⟩, hf1, fun z hz ↦ hf₁1.self_of_nhdsSet z hz, hf₁O⟩

variable (I) in
/-- **Smooth cutoffs with disjoint supports.** Disjoint compact subsets `A` and `B` of a Hausdorff
manifold modelled on a finite-dimensional space have smooth compactly supported functions `f` and
`g`, equal to `1` on neighbourhoods of `A` and of `B`, whose topological supports are disjoint. -/
theorem IsCompact.exists_contMDiffMap_cutoffs_of_disjoint {A B : Set M} (hA : IsCompact A)
    (hB : IsCompact B) (hAB : Disjoint A B) :
    ∃ f g : C^∞⟮I, M; ℝ⟯, HasCompactSupport f ∧ HasCompactSupport g ∧
      Disjoint (tsupport f) (tsupport g) ∧ (∀ᶠ x in 𝓝ˢ A, f x = 1) ∧ ∀ᶠ x in 𝓝ˢ B, g x = 1 := by
  obtain ⟨U, U', hU, hU', hAU, hBU', hUU'⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hAB
  obtain ⟨f, hf, hf1, hfc, hfU, -⟩ := hA.exists_contMDiff_one_nhds_tsupport_subset I hU hAU
  obtain ⟨g, hg, hg1, hgc, hgU', -⟩ := hB.exists_contMDiff_one_nhds_tsupport_subset I hU' hBU'
  exact ⟨⟨f, hf⟩, ⟨g, hg⟩, hfc, hgc, hUU'.mono hfU hgU', hf1, hg1⟩

end

variable (I) in
/-- **A finite smooth bump covering of a compact set.** If `K` is a compact subset of a Hausdorff
manifold modelled on a finite-dimensional space and `U x` is a neighbourhood of `x` for every
`x ∈ K`, there is a smooth bump covering of `K` indexed by a finite type and subordinate to `U`.

Mathlib's `SmoothBumpCovering.exists_isSubordinate` covers a closed set of a σ-compact manifold,
with an index type which need not be finite. -/
theorem IsCompact.exists_smoothBumpCovering_isSubordinate {K : Set M} (hK : IsCompact K)
    {U : M → Set M} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (f : SmoothBumpCovering ι I M K), f.IsSubordinate U := by
  -- Bump functions at the points of `K` supported in `U`; finitely many of the open sets where
  -- one of them is `1` cover `K`.
  choose ρ hρ using fun x : K ↦
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1 (hU x x.property)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ interior {y | ρ ⟨x, hx⟩ y = 1})
    fun x hx ↦ interior_mem_nhds.2 (ρ ⟨x, hx⟩).eventuallyEq_one
  refine ⟨t, inferInstance, ⟨fun i ↦ i.val, fun i ↦ ρ i.val, fun i ↦ i.val.property,
    locallyFinite_of_finite _, fun x hx ↦ ?_⟩, fun i ↦ (hρ i.val).2⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨⟨i, hi⟩, mem_interior_iff_mem_nhds.1 hxi⟩

namespace PartitionOfUnity

/-- **Regrouping a finite `C^n` partition of unity by a cover index.** Given a finite `C^n`
`PartitionOfUnity` on `K` whose supports map via `j₀ : ι → κ` into a family `U : κ → Set M`,
summing the fibres over `j₀` yields finitely many compactly supported `C^n` functions indexed by
`κ` that are subordinate to `U`, nonnegative, sum to at most `1` everywhere, and sum to `1` on
`K`. -/
theorem exists_finset_contMDiff_sum_eq_one {ι E H M : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {K : Set M} {κ : Type*} {U : κ → Set M}
    (P : PartitionOfUnity ι M K) (hP_cont : ∀ i, CMDiff n (P i))
    (hP_cpt : ∀ i, HasCompactSupport (P i)) (j₀ : ι → κ)
    (hP_sub : ∀ i, tsupport (P i) ⊆ U (j₀ i)) :
    ∃ (s : Finset κ) (ρ : κ → C^n⟮I, M; ℝ⟯),
      (∀ j, tsupport (ρ j) ⊆ U j) ∧
      (∀ j, HasCompactSupport (ρ j)) ∧
      (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j ∈ s, ρ j x ≤ 1) ∧
      (∀ x ∈ K, ∑ j ∈ s, ρ j x = 1) := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset κ := Finset.univ.image j₀
  let ρ : κ → C^n⟮I, M; ℝ⟯ := fun j ↦
    ⟨fun x ↦ ∑ i ∈ Finset.univ with j₀ i = j, P i x,
      ContMDiff.sum fun i _ ↦ hP_cont i⟩
  have hρ (j : κ) (x : M) : ρ j x = ∑ i ∈ Finset.univ with j₀ i = j, P i x := rfl
  have hsupp (j : κ) :
      tsupport (ρ j) ⊆ ⋃ i ∈ Finset.univ.filter (fun i ↦ j₀ i = j), tsupport (P i) :=
    closure_minimal
      ((Finset.support_sum (Finset.univ.filter (fun i ↦ j₀ i = j)) (fun i x ↦ P i x)).trans
        (iUnion₂_mono fun i _ ↦ subset_tsupport (P i)))
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_tsupport _)
  have hsum_eq (x : M) : ∑ j ∈ s, ρ j x = ∑ᶠ i, P i x := by
    simp_rw [hρ]
    rw [Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem j₀ (Finset.mem_univ i)) (fun i ↦ P i x),
      finsum_eq_sum_of_fintype]
  refine ⟨s, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine (hsupp j).trans (iUnion₂_subset fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi ▸ hP_sub i
  · intro j
    exact (Finset.isCompact_biUnion _ fun i _ ↦ hP_cpt i).of_isClosed_subset
      (isClosed_tsupport _) (hsupp j)
  · intro j x
    rw [hρ]
    exact Finset.sum_nonneg fun i _ ↦ P.nonneg i x
  · intro x
    rw [hsum_eq]
    exact P.sum_le_one x
  · intro x hx
    rw [hsum_eq]
    exact P.sum_eq_one hx

end PartitionOfUnity

namespace SmoothBumpCovering

/-- Reinterpret a `SmoothBumpCovering` on a `C^n` manifold (`n ≤ ∞`) as a continuous
`BumpCovering`. Unlike Mathlib's `SmoothBumpCovering.toBumpCovering`, this requires only `C^n`
regularity of the manifold. -/
noncomputable def toBumpCoveringOfIsManifold {ι : Type*} {K : Set M}
    (f : SmoothBumpCovering ι I M K) (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M] :
    BumpCovering ι M K where
  toFun i := ⟨f i, ((f i).contMDiff_of_isManifold (n := n)).continuous⟩
  locallyFinite' := f.locallyFinite
  nonneg' i _ := (f i).nonneg
  le_one' i _ := (f i).le_one
  eventuallyEq_one' := f.eventuallyEq_one'

/-- Coercing a member of `f.toBumpCoveringOfIsManifold n` to a function recovers `f i`. -/
@[simp]
theorem coe_toBumpCoveringOfIsManifold {ι : Type*} {K : Set M}
    (f : SmoothBumpCovering ι I M K) (n : ℕ∞ω) [ENat.LEInfty n] [IsManifold I n M] (i : ι) :
    ⇑(f.toBumpCoveringOfIsManifold n i) = f i := by
  unfold toBumpCoveringOfIsManifold
  rfl

end SmoothBumpCovering

variable (I) in
/-- **A finite `C^n` partition of unity on a compact set.** Let `K` be a compact subset of a
Hausdorff `C^n` manifold (`n ≤ ∞`) modelled on a finite-dimensional real space, covered by open
sets `U j`. Then finitely many compactly supported `C^n` functions, subordinate to `U` and indexed
directly by the cover, are nonnegative, sum to at most `1` everywhere, and sum to `1` on `K`.

Unlike `SmoothPartitionOfUnity.exists_isSubordinate`, this requires neither σ-compactness of the
manifold nor `C^∞` regularity of the atlas. -/
theorem IsCompact.exists_finset_contMDiff_sum_eq_one
    {n : ℕ∞ω} [IsManifold I n M] (hn : n ≤ ∞)
    {K : Set M} (hK : IsCompact K) {κ : Type*} {U : κ → Set M}
    (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x ∈ K, ∃ j, x ∈ U j) :
    ∃ (s : Finset κ) (ρ : κ → C^n⟮I, M; ℝ⟯),
      (∀ j, tsupport (ρ j) ⊆ U j) ∧
      (∀ j, HasCompactSupport (ρ j)) ∧
      (∀ j x, 0 ≤ ρ j x) ∧
      (∀ x, ∑ j ∈ s, ρ j x ≤ 1) ∧
      (∀ x ∈ K, ∑ j ∈ s, ρ j x = 1) := by
  classical
  have : ENat.LEInfty n := ⟨hn⟩
  -- Choose a cover member for each point of `K`, then a finite subordinate bump covering.
  let W : M → Set M := fun x ↦ if hx : x ∈ K then U (hcover x hx).choose else univ
  have hW : ∀ x ∈ K, W x ∈ 𝓝 x := fun x hx ↦ by
    simpa only [W, dite_eq_left hx] using (hU _).mem_nhds (hcover x hx).choose_spec
  obtain ⟨ι, _, f, hf⟩ := hK.exists_smoothBumpCovering_isSubordinate I hW
  let b := f.toBumpCoveringOfIsManifold n
  have hP_tsupp (i : ι) : tsupport (b.toPartitionOfUnity i) ⊆ tsupport (f i) :=
    closure_mono (b.support_toPartitionOfUnity_subset i)
  let j₀ : ι → κ := fun i ↦ (hcover (f.c i) (f.c_mem' i)).choose
  have hP_sub (i : ι) : tsupport (b.toPartitionOfUnity i) ⊆ U (j₀ i) := by
    have hfi : tsupport (f i) ⊆ W (f.c i) := hf i
    simpa only [W, dite_eq_left (f.c_mem' i), j₀] using (hP_tsupp i).trans hfi
  exact b.toPartitionOfUnity.exists_finset_contMDiff_sum_eq_one
    (b.contMDiff_toPartitionOfUnity_of_contMDiff fun i ↦ (f i).contMDiff_of_isManifold)
    (fun i ↦ (f i).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hP_tsupp i))
    j₀ hP_sub

variable (I) in
/-- **Finitely many smooth functions subordinate to an open cover of a compact set.** If a compact
subset `K` of a Hausdorff manifold modelled on a finite-dimensional space is covered by open sets
`U i`, there are finitely many smooth functions `χ k`, each supported in some `U (j k)`, whose sum
is one on `K`. -/
theorem IsCompact.exists_finite_smooth_sum_eq_one_subordinate [IsManifold I ∞ M] {ι : Type*}
    {K : Set M} (hK : IsCompact K) {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hKU : K ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (χ : Fin n → C^∞⟮I, M; ℝ⟯) (j : Fin n → ι),
      (∀ k, tsupport (χ k) ⊆ U (j k)) ∧ ∀ x ∈ K, ∑ k, χ k x = 1 := by
  obtain ⟨s, ρ, hρ_sub, -, -, -, hρ_sum⟩ :=
    hK.exists_finset_contMDiff_sum_eq_one I (n := (∞ : ℕ∞ω)) le_rfl hU
      fun x hx ↦ mem_iUnion.1 (hKU hx)
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun k ↦ ρ (e.symm k), fun k ↦ (e.symm k).val,
    fun k ↦ hρ_sub (e.symm k).val, fun x hx ↦ ?_⟩
  rw [← hρ_sum x hx, ← Finset.sum_coe_sort s fun i ↦ ρ i x]
  exact e.symm.sum_comp fun i : s ↦ ρ i.val x

/-- **Splitting a cutoff near a fibre.** Let `χ` be a compactly supported smooth function on a
Hausdorff manifold `M` modelled on a finite-dimensional space, `f : M → Y` continuous, `y` a point
of an open set `O ⊆ Y`, and `U x` a neighbourhood of each `x ∈ f⁻¹(O)`. Then there are finitely
many smooth functions `ρ i`, each supported in `U (c i)` for some `c i ∈ f⁻¹(O)`, such that `f`
maps the support of the remainder `(1 - ∑ ρ i) χ` away from `y`. The cutoff
`χ = ∑ ρ i χ + (1 - ∑ ρ i) χ` thus splits into pieces supported in the sets `U (c i)` and a piece
vanishing near the points of `supp χ` over `y`. -/
theorem HasCompactSupport.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul
    [IsManifold I ∞ M] {χ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ) {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {f : M → Y} (hf : Continuous f) {y : Y} {O : Set Y}
    (hO : IsOpen O) (hyO : y ∈ O) {U : M → Set M} (hU : ∀ x ∈ f ⁻¹' O, U x ∈ 𝓝 x) :
    ∃ (n : ℕ) (c : Fin n → M) (ρ : Fin n → C^∞⟮I, M; ℝ⟯),
      (∀ i, f (c i) ∈ O ∧ tsupport (ρ i) ⊆ U (c i)) ∧
        y ∉ f '' tsupport ⇑((1 - ∑ i, ρ i) * χ) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  -- The points of `supp χ` over `y` lie in the interior of a compact subset `L` of `f⁻¹(O)`, on
  -- which finitely many smooth functions `ρ` subordinate to `U` sum to one.
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between
    (hχ.inter_right (isClosed_singleton.preimage hf)) (hO.preimage hf)
    fun x hx ↦ by rwa [mem_preimage, mem_singleton_iff.1 hx.2]
  obtain ⟨n, ρ, c, hρ, h1⟩ := hL.exists_finite_smooth_sum_eq_one_subordinate I
    (U := fun x : f ⁻¹' O ↦ interior (U x)) (fun _ ↦ isOpen_interior)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hLO hx⟩, mem_interior_iff_mem_nhds.2 (hU x (hLO hx))⟩
  refine ⟨n, fun k ↦ c k, ρ, fun k ↦ ⟨(c k).property, (hρ k).trans interior_subset⟩, ?_⟩
  -- The remainder `(1 - ∑ ρ) χ` vanishes on the interior of `L`.
  rintro ⟨x, hx, hxy⟩
  rw [ContMDiffMap.coe_mul] at hx
  have hxL : x ∈ interior L := hKL ⟨tsupport_mul_subset_right hx, hxy⟩
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) (tsupport_mul_subset_left hx)
  filter_upwards [isOpen_interior.mem_nhds hxL] with w hw
  simp [ContMDiffMap.coe_sum, Finset.sum_apply, h1 w (interior_subset hw)]

variable (I) in
/-- Decompose a compactly supported `C^k` vector field `X` into a finite sum of compactly
supported `C^k` vector fields `Y i`, each supported in `U (c i)`, for any family of neighbourhoods
`U x ∈ 𝓝 x` covering `tsupport X`. -/
theorem HasCompactSupport.exists_subordinate_vectorField_sum
    {k : ℕ∞ω} [ENat.LEInfty k] [IsManifold I 1 M] [IsManifold I (k + 1) M]
    {X : (x : M) → TangentSpace I x} (hc : HasCompactSupport (β := E) X)
    (hX : ContMDiff I I.tangent k (T% X)) {U : M → Set M}
    (hU : ∀ x ∈ tsupport (α := E) X, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (Y : ι → (x : M) → TangentSpace I x),
      (∀ i, ContMDiff I I.tangent k (T% (Y i))) ∧
      (∀ i, HasCompactSupport (β := E) (Y i)) ∧
      (∀ i, tsupport (α := E) (Y i) ⊆ U (c i)) ∧
      (∀ x, X x = ∑ i, Y i x) := by
  classical
  have : IsManifold I k M := IsManifold.of_le (n := k + 1) le_self_add
  obtain ⟨ι, _, bc, hbc⟩ := hc.exists_smoothBumpCovering_isSubordinate I hU
  let bc' := bc.toBumpCoveringOfIsManifold k
  let ρ := bc'.toPartitionOfUnity
  have hρ_diff (i : ι) : ContMDiff I 𝓘(ℝ) k (ρ i) :=
    bc'.contMDiff_toPartitionOfUnity_of_contMDiff
      (fun j ↦ (bc j).contMDiff_of_isManifold) i
  let Y : ι → (x : M) → TangentSpace I x := fun i x ↦ ρ i x • X x
  have hY (i : ι) : ContMDiff I I.tangent k (T% (Y i)) := (hρ_diff i).smul_section hX
  have hsum (x : M) : X x = ∑ i, Y i x := by
    by_cases hx : x ∈ tsupport (α := E) X
    · have h1 : ∑ i, ρ i x = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one hx
      rw [← Finset.sum_smul, h1, one_smul]
    · have hx0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
      simp [Y, hx0]
  exact ⟨ι, inferInstance, bc.c, Y, hY,
    fun i ↦ hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _),
    fun i ↦ (tsupport_smul_subset_left _ _).trans <|
      (closure_mono (bc'.support_toPartitionOfUnity_subset i)).trans (hbc i),
    hsum⟩
