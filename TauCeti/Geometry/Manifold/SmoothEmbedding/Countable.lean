/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.SecondCountable
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Topology.Sequences.Countable
import TauCeti.Topology.Sets.Opens

/-!
# Countability of isolated compact submanifolds

Let `f i : M i → X` be a family of smooth embeddings of compact manifolds into a second-countable
manifold `X`. The sources `M i` need not be diffeomorphic to each other. Suppose that each `f i` is
isolated in the following sense: for every `w : M i → X` close enough to `f i` in the weak Whitney
`C^m` topology, if `w` maps into the image of some `f j` and fixes the points of the image of `f i`
which lie on that of `f j`, then `j = i`. Then the family is countable
(`TauCeti.SmoothEmbedding.countable_of_forall_eventually_range_subset`).

The proof needs neither a classification of the sources nor a topology on the set of submanifolds.
Restrict to the members inside a compact set `K`, and choose a smooth map `Φ` of `X` into a
Euclidean space `V` with a smooth left inverse `R` near `Φ(K)`. A tubular neighbourhood of the
image `S` of `f i` gives a smooth map `ρ i : X → V` which agrees with `Φ` on `S` and maps a
neighbourhood `B i` of `S` into `Φ(S)`; one may take `B i` to be a finite union of members of a
fixed countable basis of `X`. The pairs `(ρ i, B i)` lie in a second-countable space. If the pairs
of a sequence `s n` converge to that of `i`, then `B (s n) = B i` for large `n`, so
`w n = R ∘ ρ (s n) ∘ f i` maps `M i` into the image of `f (s n)` and fixes the common points of the
two images, while `w n → R ∘ Φ ∘ f i = f i`. So `s n = i` for large `n`, and a set of
sequentially isolated points of a second-countable space is countable.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, Section 1 (the weak topology) and Chapter 4, Section 5 (tubular neighbourhoods).
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothEmbedding

section Collapse

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ∞ω}

/-- Let `R` be a left inverse of `Φ` on `K`, defined on an open set `O ⊇ Φ(K)`, and let `S ⊆ K`. If
`ρ ∘ g` has values in `Φ(S)`, then `R ∘ ρ ∘ g` has values in `S`, and it agrees with `g` at the
points `y` with `g y ∈ K` at which `ρ` and `Φ` agree. -/
private theorem compOpens_comp_apply {O : Opens V} {K S : Set X} {Φ : X → V}
    (hΦO : ∀ x ∈ K, Φ x ∈ O) (R : C^m⟮𝓘(ℝ, V), O; I, X⟯)
    (hRΦ : ∀ x (hx : x ∈ K), R ⟨Φ x, hΦO x hx⟩ = x) (hS : S ⊆ K) (g : C^m⟮I', N; I, X⟯)
    (ρ : C^m⟮I, X; 𝓘(ℝ, V), V⟯) (hρ : ∀ y, ρ (g y) ∈ Φ '' S) :
    (∀ y, R.compOpens g (ρ.comp g) y ∈ S) ∧
      ∀ y, g y ∈ K → ρ (g y) = Φ (g y) → R.compOpens g (ρ.comp g) y = g y := by
  have hO (y : N) : ρ.comp g y ∈ O := by
    obtain ⟨x, hx, hxy⟩ := hρ y
    rw [ContMDiffMap.comp_apply, ← hxy]
    exact hΦO x (hS hx)
  have hval (y : N) (x : X) (hx : x ∈ K) (hxy : ρ (g y) = Φ x) :
      R.compOpens g (ρ.comp g) y = x := by
    rw [ContMDiffMap.compOpens_apply R g hO, ← hRΦ x hx]
    exact congrArg R (Subtype.ext (by simpa using hxy))
  refine ⟨fun y ↦ ?_, fun y hy hρy ↦ hval y _ hy hρy⟩
  obtain ⟨x, hx, hxy⟩ := hρ y
  rwa [hval y x (hS hx) hxy.symm]

end Collapse

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- A smooth map `Φ` on the ambient manifold can be changed, away from a compact embedded
submanifold, to one which collapses a neighbourhood of the submanifold onto its image. -/
private theorem exists_contMDiffMap_eqOn_range_forall_mem_image {N V : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N] [Nonempty N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : SmoothEmbedding I' I ∞ N X) {Φ : X → V}
    (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ) :
    ∃ (ρ : C^∞⟮I, X; 𝓘(ℝ, V), V⟯) (U : Set X), IsOpen U ∧ range f ⊆ U ∧
      (∀ x ∈ U, ρ x ∈ Φ '' range f) ∧ ∀ y, ρ (f y) = Φ (f y) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  obtain ⟨W, hW, hfW, -, r, hr, hrf⟩ := f.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  -- Extend `Φ ∘ f ∘ r` from a compact neighbourhood of the submanifold inside `W`.
  obtain ⟨L, hL, hfL, hLW⟩ :=
    exists_compact_between (isCompact_range f.contMDiff.continuous) hW hfW
  obtain ⟨ρ, hρ, -⟩ := hL.isClosed.exists_contMDiffMap_eqOn (I := I) (n := (⊤ : ℕ∞))
    (g := Φ ∘ f ∘ r) isOpen_univ (subset_univ L) fun x hx ↦
      ⟨W, hW.mem_nhds (hLW hx), Φ ∘ f ∘ r,
        hΦ.comp_contMDiffOn (f.contMDiff.comp_contMDiffOn hr), fun _ _ ↦ rfl⟩
  refine ⟨ρ, interior L, isOpen_interior, hfL, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [hρ (interior_subset hx)]
    exact mem_image_of_mem Φ (mem_range_self (r x))
  · rw [hρ (interior_subset (hfL (mem_range_self y)))]
    simp only [comp_apply, hrf]

/-- A compact submanifold `S`, relative to a smooth map `Φ` on the ambient manifold, is recorded by
a `C^m` map `ρ` agreeing with `Φ` on `S` and a finite set of basic open sets whose union contains
`S` and is mapped into `Φ(S)` by `ρ`. -/
private theorem exists_contMDiffMap_finset_opens {𝓑 : Set (Opens X)} (h𝓑 : Opens.IsBasis 𝓑)
    {N V : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
    [Nonempty N] [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ∞ω} [ENat.LEInfty m]
    (f : SmoothEmbedding I' I ∞ N X) {Φ : X → V} (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ) :
    ∃ (ρ : C^m⟮I, X; 𝓘(ℝ, V), V⟯) (B : Finset 𝓑), range f ⊆ (B.sup Subtype.val : Opens X) ∧
      (∀ x ∈ B.sup Subtype.val, ρ x ∈ Φ '' range f) ∧ ∀ y, ρ (f y) = Φ (f y) := by
  classical
  obtain ⟨ρ, U, hU, hfU, hρU, hρf⟩ := f.exists_contMDiffMap_eqOn_range_forall_mem_image hΦ
  obtain ⟨s, hs, hfs, hsU⟩ := h𝓑.exists_finset_sup_le_of_isCompact
    (isCompact_range f.contMDiff.continuous) (U := ⟨U, hU⟩) hfU
  have hsup : (s.subtype (· ∈ 𝓑)).sup Subtype.val = s.sup _root_.id := by
    conv_rhs => rw [← Finset.subtype_map_of_mem hs, Finset.sup_map]
    rfl
  refine ⟨⟨ρ, ρ.contMDiff.of_le ENat.LEInfty.out⟩, s.subtype (· ∈ 𝓑), ?_, fun x hx ↦ ?_, hρf⟩
  · rwa [hsup]
  · exact hρU x (hsU (hsup ▸ hx))

variable (X) in
omit [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X] in
/-- A second-countable space has a countable basis of bundled open sets. -/
private theorem exists_countable_isBasis_opens :
    ∃ 𝓑 : Set (Opens X), 𝓑.Countable ∧ Opens.IsBasis 𝓑 := by
  refine ⟨(↑) ⁻¹' countableBasis X, (countable_countableBasis X).preimage SetLike.coe_injective, ?_⟩
  rw [Opens.IsBasis, image_preimage_eq_of_subset fun U hU ↦
    ⟨⟨U, isOpen_of_mem_countableBasis hU⟩, rfl⟩]
  exact isBasis_countableBasis X

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H' (M i)]
  [∀ i, IsManifold I' ∞ (M i)] [∀ i, CompactSpace (M i)] {m : ℕ∞ω} [ENat.LEInfty m]

/-- The members of a family of isolated compact submanifolds inside a compact set are countable. -/
private theorem countable_setOf_range_subset [∀ i, Nonempty (M i)]
    (f : ∀ i, SmoothEmbedding I' I ∞ (M i) X)
    (h : ∀ i, ∀ᶠ w : C^m⟮I', M i; I, X⟯ in 𝓝 ⟨f i, (f i).contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ j, range w ⊆ range (f j) → (∀ y, f i y ∈ range (f j) → w y = f i y) → j = i)
    {K : Set X} (hK : IsCompact K) : {i | range (f i) ⊆ K}.Countable := by
  have : IsManifold I m X := .of_le ENat.LEInfty.out
  have (i : ι) : IsManifold I' m (M i) := .of_le ENat.LEInfty.out
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  obtain rfl | hKne := K.eq_empty_or_nonempty
  · exact countable_empty.mono fun i hi ↦ (range_nonempty (f i)).ne_empty (subset_empty_iff.1 hi)
  obtain ⟨W, -, hKW, k, Φ, hΦ, O, hO, hΦO, R, hR, -, hRΦ⟩ :=
    hK.exists_euclidean_retraction (I := I) hKne
  -- Encode each submanifold by a map collapsing a neighbourhood onto it, and the neighbourhood.
  obtain ⟨𝓑, h𝓑c, h𝓑⟩ := exists_countable_isBasis_opens X
  have := h𝓑c.to_subtype
  choose ρ B hfB hρB hρf using fun i ↦ (f i).exists_contMDiffMap_finset_opens h𝓑 (m := m) hΦ
  let : TopologicalSpace (Finset 𝓑) := ⊥
  have : DiscreteTopology (Finset 𝓑) := ⟨rfl⟩
  refine countable_coe_iff.1 (countable_of_forall_seq_eventually_eq
    (fun i : {i | range (f i) ⊆ K} ↦ (ρ i, B i)) fun ⟨i, hi⟩ s hs ↦ ?_)
  obtain ⟨hsρ, hsB⟩ := (Prod.tendsto_iff _ _).1 hs
  -- The composite of `f i` with the collapse of `s n`, read back in `X`, tends to `f i`.
  let R' : C^m⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)), (⟨O, hO⟩ : Opens _); I, X⟯ :=
    ⟨fun v ↦ R v, (hR.comp_contMDiff contMDiff_subtypeVal Subtype.property).of_le ENat.LEInfty.out⟩
  let g : C^m⟮I', M i; I, X⟯ := ⟨f i, (f i).contMDiff.of_le ENat.LEInfty.out⟩
  have hO' (x : X) (hx : x ∈ K) : Φ x ∈ (⟨O, hO⟩ : Opens _) := hΦO (mem_image_of_mem Φ (hKW hx))
  have key {j : ι} (hj : range (f j) ⊆ K) (hρ : ∀ y, ρ j (g y) ∈ Φ '' range (f j)) :=
    compOpens_comp_apply hO' R' (fun x hx ↦ hRΦ x (hKW hx)) hj g (ρ j) hρ
  have hgK (y : M i) : g y ∈ K := hi (mem_range_self y)
  have hρg (y : M i) : ρ i (g y) = Φ (g y) := hρf i y
  have hlim : R'.compOpens g ((ρ i).comp g) = g := ContMDiffMap.ext fun y ↦
    (key hi fun y ↦ hρg y ▸ mem_image_of_mem Φ (mem_range_self y)).2 y (hgK y) (hρg y)
  have hw : Tendsto (fun n ↦ R'.compOpens g ((ρ (s n)).comp g)) atTop (𝓝 g) := by
    have h₁ := ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney R' g
      (f := (ρ i).comp g) fun y ↦ by
        rw [ContMDiffMap.comp_apply, hρg]
        exact hO' _ (hgK y)
    rw [ContinuousAt, hlim] at h₁
    exact h₁.comp ((ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (Continuous.prodMk_left g)).continuousAt.tendsto.comp hsρ)
  filter_upwards [hw.eventually (h i), hsB (mem_nhds_discrete.2 (mem_singleton (B i)))]
    with n hn hBn
  -- For large `n` the neighbourhood of `s n` contains the image of `f i`.
  have hB : B (s n) = B i := hBn
  obtain ⟨hmem, hfix⟩ := key (s n).property
    fun y ↦ hρB (s n) (f i y) (hB ▸ hfB i (mem_range_self y))
  refine Subtype.ext (hn (s n) (range_subset_iff.2 hmem) fun y hy ↦ hfix y (hgK y) ?_)
  obtain ⟨z, hz⟩ := hy
  exact hz ▸ hρf (s n) z

/-- **A family of isolated compact submanifolds is countable.** Let `f i : M i → X` be smooth
embeddings of compact boundaryless manifolds into a second-countable Hausdorff boundaryless
manifold, and let `m ≤ ∞`. Suppose that for each `i` every `C^m` map `w : M i → X` close enough to
`f i` in the weak Whitney topology has the following property: if `w` maps into the image of a
member `f j` of the family, and fixes the points of the image of `f i` which lie on that of `f j`,
then `j = i`. Then the family is countable. The sources `M i` need not be diffeomorphic. -/
theorem countable_of_forall_eventually_range_subset (f : ∀ i, SmoothEmbedding I' I ∞ (M i) X)
    (h : ∀ i, ∀ᶠ w : C^m⟮I', M i; I, X⟯ in 𝓝 ⟨f i, (f i).contMDiff.of_le ENat.LEInfty.out⟩,
      ∀ j, range w ⊆ range (f j) → (∀ y, f i y ∈ range (f j) → w y = f i y) → j = i) :
    Countable ι := by
  by_cases hM : ∃ i, IsEmpty (M i)
  · -- The image of a member with empty source lies in every image, so it is the only member.
    obtain ⟨i, hi⟩ := hM
    have : Subsingleton ι := subsingleton_of_forall_eq i fun j ↦ (h i).self_of_nhds j
      (by simp only [range_eq_empty, empty_subset]) isEmptyElim
    infer_instance
  have (i : ι) : Nonempty (M i) := not_isEmpty_iff.1 (not_exists.1 hM i)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  let K : CompactExhaustion X := default
  refine countable_univ_iff.1 ((countable_iUnion fun l ↦
    countable_setOf_range_subset f h (K.isCompact l)).mono fun i _ ↦ mem_iUnion.2 ?_)
  exact K.exists_superset_of_isCompact (isCompact_range (f i).contMDiff.continuous)

end TauCeti.SmoothEmbedding
