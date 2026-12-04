/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Transversals of a foliation

A transversal of a foliation `F` of `M` is a `C^m` embedding `ι : N → M` whose differential at
every point `z` of `N` has image complementary to the tangent space of `F` at `ι z`:
`T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. A transversal is identified with its image, a submanifold
of `M` crossing every leaf it meets transversally, and it is *complete* when it meets every
leaf.

Transversals are where the transverse structure of a foliation is read: holonomy is a germ of a
map between two transversals, obtained by sliding a leafwise path along the leaves, the holonomy
pseudogroup of a foliation acts on a transversal, and a complete transversal is a model for the
space of leaves. This file sets up the notion and its basic properties. Transversality makes sense
for a foliation of a manifold over any nontrivially normed field; completeness refers to the leaves,
which are defined for real manifolds.

* A transversal has injective differential (`TauCeti.Foliation.IsTransversal.mfderiv_injective`),
  and a nonzero tangent vector of it is never tangent to the foliation
  (`TauCeti.Foliation.IsTransversal.mfderiv_mem_distribution_iff`).
* A transversal of a foliation of rank `k` of a manifold modelled on a finite-dimensional space
  `E` has the complementary dimension: its model space `G` has `finrank G + k = finrank E`
  (`TauCeti.Foliation.IsTransversal.finrank_add_eq`). Conversely, an embedding of that dimension
  whose differential meets the tangent spaces of `F` only in `0` is a transversal
  (`TauCeti.Foliation.isTransversal_iff_disjoint`).
* Precomposing a transversal with a local diffeomorphism that is a topological embedding gives a
  transversal (`TauCeti.Foliation.IsTransversal.comp_isLocalDiffeomorph`); in particular so does
  restricting it to an open subset (`TauCeti.Foliation.IsTransversal.comp_subtypeVal`).
* For the foliation of a finite-dimensional space `E` by the translates of a subspace `S`, an
  injective linear map `L` whose range is complementary to `S` is a complete transversal, each
  leaf meeting it exactly once (`TauCeti.Foliation.existsUnique_apply_mem_leaf_ofSubmodule`), and
  its restriction to an open set `U` is complete only if `U` is everything
  (`TauCeti.Foliation.isCompleteTransversal_ofSubmodule_comp_subtypeVal_iff`). For the horizontal
  lines of `ℝ²`, the vertical axis is thus a complete transversal and the segment `{0} × (0, 1)` a
  transversal that is not complete.

## Main definitions

* `TauCeti.Foliation.IsTransversal F J m ι`: `ι` is a `C^m` transversal of `F`.
* `TauCeti.Foliation.IsCompleteTransversal F J m ι`: `ι` is a `C^m` transversal of `F` meeting
  every leaf.

## References

* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1.
* Y. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), Section 2.
* M. Hilsum, G. Skandalis, *Stabilité des C*-algèbres de feuilletages*, Ann. Inst. Fourier 33
  (1983), 201–208.
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners 𝕜 G HN) (m : ℕ∞ω)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The map `ι : N → M` is a `C^m` transversal of the foliation `F`: a `C^m` embedding whose
differential at every point `z` has range complementary to the tangent space of `F` at `ι z`, so
that `T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. -/
structure IsTransversal (ι : N → M) : Prop where
  /-- A transversal is a `C^m` embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding J I m ι
  /-- At every point, the differential of a transversal has range complementary to the tangent
  space of the foliation. -/
  isCompl (z : N) : IsCompl (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z))

variable {F J m} {ι : N → M}

/-- A `C^m` transversal is a `C^m'` transversal for every `m' ≤ m`. -/
theorem IsTransversal.of_le {m' : ℕ∞ω} (h : F.IsTransversal J m ι) (hm : m' ≤ m) :
    F.IsTransversal J m' ι :=
  ⟨h.isSmoothEmbedding.of_le hm, h.isCompl⟩

/-- The differential of a transversal meets the tangent space of the foliation only in `0`. -/
theorem IsTransversal.disjoint (h : F.IsTransversal J m ι) (z : N) :
    Disjoint (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z)) :=
  (h.isCompl z).disjoint

/-- A `C^m` transversal, `m ≠ 0`, has injective differential. -/
theorem IsTransversal.mfderiv_injective (h : F.IsTransversal J m ι) (hm : m ≠ 0) (z : N) :
    Injective (mfderiv J I ι z) :=
  h.isSmoothEmbedding.isImmersion.mfderiv_injective hm z

/-- A tangent vector of a `C^m` transversal, `m ≠ 0`, is tangent to the foliation only if it is
`0`. -/
theorem IsTransversal.mfderiv_mem_distribution_iff (h : F.IsTransversal J m ι) (hm : m ≠ 0)
    {z : N} {v : TangentSpace J z} : mfderiv J I ι z v ∈ F.distribution (ι z) ↔ v = 0 := by
  refine ⟨fun hv ↦ h.mfderiv_injective hm z ?_, fun hv ↦ by simp [hv]⟩
  rw [map_zero]
  exact (Submodule.disjoint_def.mp (h.disjoint z)) _ (LinearMap.mem_range_self _ v) hv

/-- **The dimension of a transversal is the codimension of the foliation.** If `M` is modelled on a
finite-dimensional space `E` and `F` has rank `k`, the model space `G` of a `C^m` transversal,
`m ≠ 0`, with nonempty source has `finrank G + k = finrank E`. -/
theorem IsTransversal.finrank_add_eq [FiniteDimensional 𝕜 E] (h : F.IsTransversal J m ι)
    (hm : m ≠ 0) (z : N) : finrank 𝕜 G + k = finrank 𝕜 E := by
  have hrange := LinearMap.finrank_range_of_inj (h.mfderiv_injective hm z)
  have hsum := Submodule.finrank_add_eq_of_isCompl (h.isCompl z)
  rw [hrange, F.finrank_distribution] at hsum
  -- The tangent spaces `TangentSpace J z` and `TangentSpace I (ι z)` are `G` and `E` by
  -- definition.
  exact hsum

/-- **Transversality is a disjointness condition in the complementary dimension.** On a
manifold modelled on a finite-dimensional space `E`, a `C^m` embedding `ι`, `m ≠ 0`, of a
manifold modelled on `G` with `finrank G + k = finrank E` is a transversal of the foliation `F` of
rank `k` exactly when the range of its differential at every point meets the tangent space of `F`
only in `0`. -/
theorem isTransversal_iff_disjoint [FiniteDimensional 𝕜 E]
    (hι : Manifold.IsSmoothEmbedding J I m ι) (hm : m ≠ 0)
    (hdim : finrank 𝕜 G + k = finrank 𝕜 E) :
    F.IsTransversal J m ι ↔
      ∀ z, Disjoint (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z)) := by
  refine ⟨IsTransversal.disjoint, fun hdisj ↦ ⟨hι, fun z ↦ ?_⟩⟩
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr (hdisj z)
  rw [LinearMap.finrank_range_of_inj (hι.isImmersion.mfderiv_injective hm z),
    F.finrank_distribution]
  -- The tangent spaces `TangentSpace J z` and `TangentSpace I (ι z)` are `G` and `E` by
  -- definition.
  exact hdim.ge

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace HN N']

/-- Precomposing a `C^m` transversal, `m ≠ 0`, with a `C^m` local diffeomorphism which is a
topological embedding gives a `C^m` transversal: the differential of the local diffeomorphism is
onto, so the composite has the same tangent spaces. -/
theorem IsTransversal.comp_isLocalDiffeomorph [IsManifold J m N'] {e : N' → N}
    (h : F.IsTransversal J m ι) (hm : m ≠ 0) (he : IsLocalDiffeomorph J J m e)
    (hee : Topology.IsEmbedding e) : F.IsTransversal J m (ι ∘ e) := by
  refine ⟨isSmoothEmbedding_comp_isLocalDiffeomorph he hee h.isSmoothEmbedding, fun z ↦ ?_⟩
  rw [mfderiv_comp z (h.isSmoothEmbedding.contMDiff.mdifferentiableAt hm)
    (he.contMDiff.mdifferentiableAt hm), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (he.isInvertible_mfderiv hm z).surjective)]
  exact h.isCompl (e z)

/-- Restricting a `C^m` transversal, `m ≠ 0`, to an open subset of its source gives a `C^m`
transversal. -/
theorem IsTransversal.comp_subtypeVal [IsManifold J m N] (h : F.IsTransversal J m ι) (hm : m ≠ 0)
    (U : TopologicalSpace.Opens N) : F.IsTransversal J m (ι ∘ (Subtype.val : U → N)) :=
  h.comp_isLocalDiffeomorph hm isLocalDiffeomorph_subtype_val Topology.IsEmbedding.subtypeVal

end NormedField

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners ℝ G HN) (m : ℕ∞ω)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The map `ι : N → M` is a complete `C^m` transversal of the foliation `F`: a `C^m` transversal
meeting every leaf of `F`. -/
structure IsCompleteTransversal (ι : N → M) : Prop extends F.IsTransversal J m ι where
  /-- A complete transversal meets every leaf. -/
  exists_mem_leaf (x : M) : ∃ z, ι z ∈ F.leaf x

variable {F J m} {ι : N → M}

/-- A complete transversal is a transversal meeting every leaf. -/
theorem isCompleteTransversal_iff :
    F.IsCompleteTransversal J m ι ↔ F.IsTransversal J m ι ∧ ∀ x, ∃ z, ι z ∈ F.leaf x :=
  ⟨fun h ↦ ⟨h.toIsTransversal, h.exists_mem_leaf⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A transversal is complete exactly when the leaves through its points cover `M`. -/
theorem IsTransversal.isCompleteTransversal_iff_iUnion_leaf_eq_univ
    (h : F.IsTransversal J m ι) :
    F.IsCompleteTransversal J m ι ↔ ⋃ z, F.leaf (ι z) = univ := by
  simp only [isCompleteTransversal_iff, h, true_and, eq_univ_iff_forall, mem_iUnion, mem_leaf]
  exact forall_congr' fun x ↦ exists_congr fun z ↦ sameLeaf_comm

/-- A complete `C^m` transversal is a complete `C^m'` transversal for every `m' ≤ m`. -/
theorem IsCompleteTransversal.of_le {m' : ℕ∞ω} (h : F.IsCompleteTransversal J m ι)
    (hm : m' ≤ m) : F.IsCompleteTransversal J m' ι :=
  ⟨h.toIsTransversal.of_le hm, h.exists_mem_leaf⟩

section ofSubmodule

variable (S : Submodule ℝ E) (hn : 1 ≤ n) {L : G →L[ℝ] E}

/-- For the foliation of `E` by the translates of a finite-dimensional subspace `S`, the leaf
through any point meets the range of an injective linear map `L` complementary to `S` exactly
once. -/
theorem existsUnique_apply_mem_leaf_ofSubmodule [FiniteDimensional ℝ S] (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) (x : E) :
    ∃! z, L z ∈ (ofSubmodule S hn).leaf x := by
  simp only [leaf_ofSubmodule]
  obtain ⟨_, ⟨z, rfl⟩, s, hs, rfl⟩ :=
    Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  refine ⟨z, by simpa using S.neg_mem hs, fun z' hz' ↦ hL ?_⟩
  have hmem : L (z' - z) ∈ S := by
    rw [map_sub, show L z' - L z = L z' - (L z + s) + s by abel]
    exact S.add_mem hz' hs
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.disjoint_def.mp hc.disjoint) _ (LinearMap.mem_range_self _ _) hmem

variable [FiniteDimensional ℝ E]

/-- **Linear complete transversals.** For the foliation of a finite-dimensional space `E` by the
translates of a subspace `S`, an injective linear map `L : G → E` whose range is complementary to
`S` is a complete transversal, of every order of smoothness. -/
theorem isCompleteTransversal_ofSubmodule (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) :
    (ofSubmodule S hn).IsCompleteTransversal 𝓘(ℝ, G) m L :=
  ⟨⟨L.isSmoothEmbedding_of_injective hL, fun z ↦ by
      rw [ContinuousLinearMap.mfderiv_eq, ofSubmodule_distribution]
      exact hc⟩,
    fun x ↦ (existsUnique_apply_mem_leaf_ofSubmodule S hn hL hc x).exists⟩

/-- For the foliation of a finite-dimensional space `E` by the translates of a subspace `S`, and
an injective linear map `L : G → E` whose range is complementary to `S`, the restriction of `L`
to an open subset `U` of `G` is a complete transversal only when `U` is all of `G`: every leaf
meets the range of `L` in a single point. -/
theorem isCompleteTransversal_ofSubmodule_comp_subtypeVal_iff (hm : m ≠ 0) (hL : Injective L)
    (hc : IsCompl (LinearMap.range L.toLinearMap) S) (U : TopologicalSpace.Opens G) :
    (ofSubmodule S hn).IsCompleteTransversal 𝓘(ℝ, G) m (L ∘ (Subtype.val : U → G)) ↔
      U = ⊤ := by
  have hL' := isCompleteTransversal_ofSubmodule (m := m) S hn hL hc
  rw [isCompleteTransversal_iff, and_iff_right (hL'.toIsTransversal.comp_subtypeVal hm U)]
  constructor
  · -- The leaf through `L g` meets the range of `L` only at `L g`, so `g` lies in `U`.
    refine fun h ↦ eq_top_iff.mpr fun g _ ↦ ?_
    obtain ⟨z, hz⟩ := h (L g)
    obtain ⟨w, -, hw⟩ := existsUnique_apply_mem_leaf_ofSubmodule S hn hL hc (L g)
    have hzg : (z : G) = g := (hw z hz).trans (hw g (mem_leaf_self _ _)).symm
    exact hzg ▸ z.property
  · rintro rfl x
    obtain ⟨z, hz⟩ := hL'.exists_mem_leaf x
    exact ⟨⟨z, TopologicalSpace.Opens.mem_top z⟩, hz⟩

end ofSubmodule

end Real

end Foliation

end TauCeti
