/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# Sections into a vector bundle supported in a fixed set

Let `M` be a manifold modelled on `I` and `V` a vector bundle over `M` with model fiber `F`. A
`C^n` map `S : M → TotalSpace F V` is the graph of a section when it lies over the identity of
`M`, and it has support in a set `K ⊆ M` when the closed support of that section lies in `K`
(for closed `K`, equivalently when it agrees with the zero section outside `K`). Near the
identity, the Weinstein chart of the diagonal (`Diffeomorph.diagonalChart`) of a diffeomorphism
equal to the identity outside a fixed compact set `K` is a supported section of `T*M`
(`Diffeomorph.diagonalChartFixing`), and `ContMDiffSection.SupportedSection I F n V K` bundles
such sections as a subtype of the `C^n` maps. The support-stage chart takes the zero supported
section whenever the diagonal chart is not supported in `K`, and the zero section itself is
`ContMDiffSection.zeroSupportedSection I F n V K`.

## Main definitions

* `ContMDiffSection.supportedSections`: the graphs of the `C^n` sections of `V` supported in `K`,
  as a set of `C^n` maps `M → TotalSpace F V`.
* `ContMDiffSection.SupportedSection`: the subtype of supported sections represented by their
  graphs.
* `ContMDiffSection.supportedSectionEquiv`: the canonical equivalence between the submodule of
  sections supported in `K` and the subtype of supported graph maps.
* `ContMDiffSection.zeroSupportedSection`: the zero section as a supported section.

## Main results

* `ContMDiffSection.mem_supportedSections`: membership means that the map is the graph of a
  section whose closed support lies in `K`.
* `ContMDiffSection.mem_supportedSections_iff_of_isClosed`: for closed `K`, membership is the
  pointwise condition of lying over the identity and vanishing outside `K`.
* `ContMDiffSection.supportedSections_mono`: supported sections increase with the supporting set.
* `ContMDiffSection.supportedSection_proj`: a supported section lies over the identity of `M`.
* `ContMDiffSection.supportedSection_apply_eq_zeroSection`: a supported section equals the zero
  section off `K`.
* `ContMDiffSection.toContMDiffMap_mem_supportedSections_iff`: the graph of a section is a
  supported section exactly when the section has closed support in `K`.
* `ContMDiffSection.coe_zeroSupportedSection`: the underlying map of the zero supported section
  is the zero section.
* `ContMDiffSection.tendsto_supportedSection_val`: the underlying map of a supported section
  tends to it within the maps vanishing off `K`.
* `ContMDiffSection.eventually_nhds_zeroSupportedSection_of_eventually`: an eventual property on
  the maps vanishing off `K` near the zero section transfers to the subtype of supported
  sections.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 10 (sections of vector bundles, the zero section and supports).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

section Bundle

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- **Supported sections into a vector bundle.** The graphs of the `C^n` sections of `V` whose
closed support lies in a set `K ⊆ M`, as a set of `C^n` maps `M → TotalSpace F V`. -/
def supportedSections (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] (K : Set M) :
    Set C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ :=
  ContMDiffSection.toContMDiffMap ''
    (ContMDiffSection.supportedIn I F n V K)

/-- Supported sections of a vector bundle in a set `K`, bundled as a subtype of their graphs in
the `C^n` maps `M → TotalSpace F V`; a supported section lies over the identity of `M` and its
section has closed support in `K` (`ContMDiffSection.supportedSections`). -/
abbrev SupportedSection (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] (K : Set M) :=
  {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ //
    S ∈ supportedSections I F n V K}

/-- The canonical equivalence between the submodule of sections supported in `K` and the subtype
of supported sections represented by their graphs. -/
noncomputable def supportedSectionEquiv (K : Set M) :
    supportedIn I F n V K ≃ SupportedSection I F n V K :=
  Equiv.Set.image (toContMDiffMap : Cₛ^n⟮I; F, V⟯ → _)
    (supportedIn I F n V K) toContMDiffMap_injective

/-- The equivalence sends a section supported in `K` to its graph. -/
@[simp]
theorem supportedSectionEquiv_apply_val (K : Set M) (s : supportedIn I F n V K) :
    (supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K s).val =
      (s : Cₛ^n⟮I; F, V⟯).toContMDiffMap :=
  (rfl)

/-- The inverse equivalence recovers the section from its graph. -/
@[simp]
theorem supportedSectionEquiv_symm_toContMDiffMap (K : Set M)
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) :
    (((supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K).symm S :
        supportedIn I F n V K) : Cₛ^n⟮I; F, V⟯).toContMDiffMap = S.val := by
  have h := congrArg Subtype.val
    ((supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K).apply_symm_apply S)
  simpa only [supportedSectionEquiv_apply_val] using h

/-- Membership in `supportedSections` means that the map is the graph of a section whose closed
support lies in `K`. -/
@[simp]
theorem mem_supportedSections {K : Set M}
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      ∃ s : supportedIn I F n V K,
        (supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K s).val = S := by
  simp only [supportedSections, Set.image_eq_range, Set.mem_range, SetLike.coe_sort_coe,
    supportedSectionEquiv_apply_val]

/-- A supported section lies over the identity of `M`. -/
@[simp]
theorem supportedSection_proj {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) (x : M) :
    (S.val x).proj = x := by
  let s : supportedIn I F n V K :=
    (supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K).symm S
  have hs : s.val.toContMDiffMap = S.val :=
    supportedSectionEquiv_symm_toContMDiffMap (I := I) (n := n) (F := F) (V := V) K S
  rw [← hs, ContMDiffSection.toContMDiffMap_apply]

/-- A supported section equals the zero section outside `K`. -/
@[simp]
theorem supportedSection_apply_eq_zeroSection {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) {x : M} (hx : x ∉ K) :
    S.val x = zeroSection F V x := by
  let s : supportedIn I F n V K :=
    (supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K).symm S
  have hs : s.val.toContMDiffMap = S.val :=
    supportedSectionEquiv_symm_toContMDiffMap (I := I) (n := n) (F := F) (V := V) K S
  rw [← hs, ContMDiffSection.toContMDiffMap_apply_eq_zeroSection_iff]
  exact s.val.eq_zero_of_notMem_tsupport fun h ↦ hx ((mem_supportedIn.1 s.property) h)

/-- For closed `K`, a `C^n` map into the total space is a supported section in `K` exactly when it
lies over the identity of `M` and vanishes outside `K`. -/
theorem mem_supportedSections_iff_of_isClosed {K : Set M} (hK : IsClosed K)
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      (∀ x, (S x).proj = x) ∧ ∀ x ∉ K, S x = zeroSection F V x := by
  constructor
  · intro hS
    exact ⟨supportedSection_proj ⟨S, hS⟩,
      fun x hx ↦ supportedSection_apply_eq_zeroSection ⟨S, hS⟩ hx⟩
  · rintro ⟨hproj, hzero⟩
    obtain ⟨s, hs⟩ := mem_range_toContMDiffMap_iff.2 hproj
    have hsubset : s.tsupport ⊆ K := (tsupport_subset_iff hK).2 fun x hx ↦ by
      have hval : s.toContMDiffMap x = zeroSection F V x := by
        rw [hs]
        exact hzero x hx
      exact (ContMDiffSection.toContMDiffMap_apply_eq_zeroSection_iff s x).1 hval
    rw [mem_supportedSections]
    exact ⟨⟨s, mem_supportedIn.2 hsubset⟩,
      by simpa only [supportedSectionEquiv_apply_val] using hs⟩

/-- Supported sections increase with the supporting set. -/
theorem supportedSections_mono {K K' : Set M} (h : K ⊆ K') :
    supportedSections (I := I) (n := n) (F := F) (V := V) K ⊆
      supportedSections (I := I) (n := n) (F := F) (V := V) K' :=
  image_mono (ContMDiffSection.supportedIn_mono h)

/-- The graph of a section is a supported section exactly when the section has closed support in
`K`. -/
@[simp 1100]
theorem toContMDiffMap_mem_supportedSections_iff
    {K : Set M} {s : Cₛ^n⟮I; F, V⟯} :
    s.toContMDiffMap ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      s.tsupport ⊆ K := by
  rw [supportedSections, toContMDiffMap_injective.mem_set_image]
  exact mem_supportedIn

/-- The zero section of a vector bundle, as a supported section. -/
def zeroSupportedSection (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] (K : Set M) :
    SupportedSection I F n V K :=
  ⟨(0 : ContMDiffSection I F n V).toContMDiffMap,
    ⟨0, (ContMDiffSection.supportedIn I F n V K).zero_mem, rfl⟩⟩

/-- The underlying map of the zero supported section is the zero section. -/
@[simp]
theorem coe_zeroSupportedSection (K : Set M) :
    (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K).val =
      (0 : ContMDiffSection I F n V).toContMDiffMap := by
  rw [zeroSupportedSection.eq_1]

/-- The equivalence sends the zero element of `supportedIn` to the zero supported section. -/
@[simp]
theorem supportedSectionEquiv_zero (K : Set M) :
    supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K
        (0 : supportedIn I F n V K) =
      zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K := by
  apply Subtype.ext
  rw [supportedSectionEquiv_apply_val, coe_zeroSupportedSection]
  rfl

/-- The inverse equivalence sends the zero supported section to the zero element of
`supportedIn`. -/
@[simp]
theorem supportedSectionEquiv_symm_zero (K : Set M) :
    (supportedSectionEquiv (I := I) (n := n) (F := F) (V := V) K).symm
        (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K) =
      (0 : supportedIn I F n V K) := by
  rw [Equiv.symm_apply_eq, supportedSectionEquiv_zero]

section Topology

variable [IsManifold I n M] [IsManifold (I.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

open scoped TauCeti.ManifoldWeakWhitney

/-- The underlying map of a supported section tends to it within the maps vanishing off `K`. -/
theorem tendsto_supportedSection_val {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) :
    Filter.Tendsto Subtype.val (𝓝 S)
      (𝓝[{T : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ |
        ∀ x ∉ K, T x = zeroSection F V x}] S.val) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨continuousAt_subtypeVal,
    Filter.Eventually.of_forall fun T x hx ↦ supportedSection_apply_eq_zeroSection T hx⟩

/-- An eventual property on the `C^n` maps into `TotalSpace F V` that vanish off a set `K` near
the zero section transfers to the subtype of supported sections near the zero supported
section. -/
theorem eventually_nhds_zeroSupportedSection_of_eventually {K : Set M}
    {P : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ → Prop}
    (h : ∀ᶠ S in 𝓝[{S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ |
        ∀ x ∉ K, S x = zeroSection F V x}]
      (0 : ContMDiffSection I F n V).toContMDiffMap, P S) :
    ∀ᶠ S : SupportedSection (I := I) (n := n) (F := F) (V := V) K in
      𝓝 (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K), P S.val := by
  have ht := tendsto_supportedSection_val (I := I) (n := n) (F := F) (V := V) (K := K)
    (zeroSupportedSection I F n V K)
  rw [coe_zeroSupportedSection] at ht
  exact ht.eventually h

end Topology

end Bundle

end ContMDiffSection
