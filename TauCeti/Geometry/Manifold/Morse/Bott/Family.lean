/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Morse.Bott.Basic
public import TauCeti.Topology.Connected.Component.Family
public import TauCeti.Topology.ConnectedComponents
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.Geometry.Manifold.Morse.Bott.Lemma
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Topology.Connected.Basic

/-!
# Morse–Bott functions

A function `f` on a manifold `M` is **Morse–Bott** when its critical set is a disjoint union of
nondegenerate critical submanifolds. Different components of the critical set may have different
dimensions, so the critical set is presented by a family of smooth embeddings `i a : S a → M`,
each modelled on its own space. The family **exhibits `f` as a Morse–Bott function**
(`TauCeti.IsMorseBottFamily`) when

* `f` is smooth, as for Morse functions (`TauCeti.IsMorse`);
* each `i a` is a nondegenerate critical submanifold of `f`
  (`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`): along its image the kernel of
  the critical Hessian is exactly the tangent space of the image;
* each piece `S a` is a nonempty manifold without boundary, as in Bott's definition; a critical
  half-line, say, is not a Morse–Bott critical submanifold;
* the images `range (i a)` are exactly the connected components of the critical set, each
  occurring for exactly one index;
* the family of images is locally finite.

The index set is what the Morse–Bott inequalities sum over: each critical component contributes
the Poincaré polynomial of its piece, with coefficients twisted by the orientation of its negative
normal bundle, multiplied by `t` to the power of its index.

So the images of the pieces are the family of connected components of the critical set
(`TauCeti.IsMorseBottFamily.isComponentFamily`, see `TauCeti.IsComponentFamily`): the pieces are
pairwise disjoint and cover the critical set
(`TauCeti.IsMorseBottFamily.pairwise_disjoint_range`, `TauCeti.IsMorseBottFamily.iUnion_range`),
each critical point lies on exactly one of them
(`TauCeti.IsMorseBottFamily.existsUnique_mem_range`), so pieces through a common point have the
same index (`TauCeti.IsMorseBottFamily.eq_of_apply_eq`), only finitely many of them meet a compact
set (by `LocallyFinite.finite_nonempty_inter_compact`), so only finitely many lie in it
(`TauCeti.IsMorseBottFamily.finite_setOf_range_subset`), and on a compact manifold there are
finitely many (`TauCeti.IsMorseBottFamily.finite`). Each piece is closed
(`TauCeti.IsMorseBottFamily.isClosed_range`) and preconnected
(`TauCeti.IsMorseBottFamily.preconnectedSpace`), so a piece lying in a compact set is compact
(`TauCeti.IsMorseBottFamily.compactSpace_of_range_subset`). In particular the pieces on a level
`f = c` inside a compact band `f⁻¹[a, b]` are finitely many
(`TauCeti.IsMorseBottFamily.finite_subtype_of_forall_apply_eq`) and compact
(`TauCeti.IsMorseBottFamily.compactSpace_of_forall_apply_eq`), on a manifold which need not be
compact; this is what lets a band of a Morse–Bott function be crossed with finitely many
attachments. The function takes a single value on
each piece (`TauCeti.IsMorseBottFamily.subsingleton_image_range`), so each piece lies wholly on
one side of every level (`TauCeti.IsMorseBottFamily.forall_le_or_forall_lt`), a critical point on a
level lies on a piece on that level
(`TauCeti.IsMorseBottFamily.mem_iUnion_range_of_apply_eq`), it takes finitely many critical values
on a compact set
(`TauCeti.IsMorseBottFamily.finite_image_criticalPoints_inter`), and on a compact manifold it has
finitely many critical values
(`TauCeti.IsMorseBottFamily.finite_image_criticalPoints`). The same family
exhibits `-f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily.neg`). The conditions only
involve the underlying maps of the embeddings, so a family with the same maps and possibly another
order of smoothness is again Morse–Bott (`TauCeti.IsMorseBottFamily.congr`).

Conversely, the last two conditions follow from the first three once the pieces are known to
partition the critical set. A Morse–Bott critical submanifold is isolated in the critical set, so
if `f` is smooth and the images of `C²` nondegenerate critical submanifolds with nonempty
preconnected sources are pairwise disjoint and cover the critical set, each image is closed, hence
a connected component of the critical set, and the family is locally finite
(`TauCeti.IsMorseBottFamily.of_pairwise_disjoint`). This is how a Morse–Bott family is built from
a description of the critical set as a disjoint union of nondegenerate critical submanifolds.
When the pieces are the orbits of a connected group, distinct orbits are disjoint and each orbit is
connected, so it suffices that distinct indices give distinct orbits and that the orbits cover the
critical set (`TauCeti.IsMorseBottFamily.of_forall_eq_orbit`); this is the case of the critical
orbits of a height on a coadjoint orbit under the adjoint stabilizer of the height.

Morse functions are the zero-dimensional case. On a boundaryless finite-dimensional manifold, a
critical point is nondegenerate exactly when the piece through it is modelled on a trivial space
(`TauCeti.IsMorseBottFamily.isManifoldNondegenerateCriticalPoint_iff`); so a function with a
Morse–Bott family of zero-dimensional pieces is Morse
(`TauCeti.IsMorseBottFamily.isMorse_of_subsingleton`), and conversely the critical points of a
Morse function, each included as a point, form a Morse–Bott family
(`TauCeti.IsMorse.exists_isMorseBottFamily`). For a Morse function, every piece of every Morse–Bott
family is a single point (`TauCeti.IsMorseBottFamily.range_eq_singleton_of_isMorse`,
`TauCeti.IsMorseBottFamily.subsingleton_of_isMorse`), since its critical points are isolated.
At the other extreme, a constant function on a nonempty connected manifold without boundary is
Morse–Bott with the whole manifold as its only critical submanifold
(`TauCeti.isMorseBottFamily_const`). Without connectedness, on a locally connected manifold without
boundary, a constant function is Morse–Bott with one critical submanifold for each connected
component, embedded as an open subset (`TauCeti.isMorseBottFamily_ofOpens_const`). Each of these
pieces has full dimension, so its normal spaces are zero
(`TauCeti.SmoothEmbedding.subsingleton_normalSpace_ofOpens`).

On a product `M × V`, with `M` nonempty, preconnected and boundaryless, a function `(x, v) ↦ q v`
whose fibre function `q` has `0` as its only critical point, a nondegenerate one, is Morse–Bott with
the slice `M × {0}` as its only critical submanifold (`TauCeti.isMorseBottFamily_comp_snd`). If
instead `q` has an isolated degenerate critical point, no family exhibits `(x, v) ↦ q v` as a
Morse–Bott function (`TauCeti.not_isMorseBottFamily_comp_snd`): the critical set alone does not
decide the Morse–Bott property, which is a condition on the Hessian along it.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* A. Banyaga and D. E. Hurtubise, *A proof of the Morse–Bott lemma*, Expositiones Mathematicae 22
  (2004), 365–373.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : ι → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {f : M → ℝ} {x : M}

/-- A family of smooth embeddings `i a : S a → M`, each modelled on its own space, **exhibits `f`
as a Morse–Bott function** when `f` is smooth, each `i a` is a nondegenerate critical submanifold
of `f` whose source is a nonempty manifold without boundary, the images of the `i a` are exactly
the connected components of the critical set of `f`, each occurring for exactly one index, and the
family of images is locally finite. -/
structure IsMorseBottFamily (i : ∀ a, SmoothEmbedding (J a) I n (S a) M) (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Each piece is a nondegenerate critical submanifold. -/
  isNondegenerateCriticalSubmanifold (a : ι) : (i a).IsNondegenerateCriticalSubmanifold f
  /-- Each piece is nonempty. -/
  nonempty (a : ι) : Nonempty (S a)
  /-- Each piece is a manifold without boundary. -/
  boundarylessManifold (a : ι) : BoundarylessManifold (J a) (S a)
  /-- The image of each piece is the connected component of the critical set through any of its
  points. -/
  range_eq_connectedComponentIn (a : ι) (s : S a) :
    range (i a) = connectedComponentIn (criticalPoints I f) (i a s)
  /-- Distinct indices give distinct pieces. -/
  range_injective : Injective fun a ↦ range (i a)
  /-- Every critical point lies on some piece. -/
  criticalPoints_subset_iUnion_range : criticalPoints I f ⊆ ⋃ a, range (i a)
  /-- The family of pieces is locally finite. -/
  locallyFinite_range : LocallyFinite fun a ↦ range (i a)

namespace IsMorseBottFamily

variable (h : IsMorseBottFamily i f)
include h

/-- Each piece of a Morse–Bott family in a finite-dimensional manifold has finite-dimensional
model space. An immersion chart at any point exhibits it as a summand of the ambient model. -/
theorem finiteDimensional_pieceModel [FiniteDimensional ℝ E] (a : ι) :
    FiniteDimensional ℝ (E' a) := by
  have hi := (i a).isImmersion.isImmersionAt (h.nonempty a).some
  have := hi.equiv.symm.toLinearEquiv.finiteDimensional
  exact Module.Finite.of_surjective (LinearMap.fst ℝ (E' a) hi.complement) LinearMap.fst_surjective

/-- Every point of a piece is a critical point. -/
theorem range_subset_criticalPoints (a : ι) : range (i a) ⊆ criticalPoints I f := by
  rintro _ ⟨s, rfl⟩
  exact (h.isNondegenerateCriticalSubmanifold a).mem_criticalPoints s

/-- The image of a piece is the connected component of the critical set through any of its
points. -/
theorem range_eq_connectedComponentIn_of_mem (a : ι) (hx : x ∈ range (i a)) :
    range (i a) = connectedComponentIn (criticalPoints I f) x := by
  obtain ⟨s, rfl⟩ := hx
  exact h.range_eq_connectedComponentIn a s

/-- The images of the pieces are the family of connected components of the critical set. -/
theorem isComponentFamily : IsComponentFamily (criticalPoints I f) fun a ↦ range (i a) where
  nonempty a := have := h.nonempty a; range_nonempty (i a)
  eq_connectedComponentIn a _ hx := h.range_eq_connectedComponentIn_of_mem a hx
  injective := h.range_injective
  subset_iUnion := h.criticalPoints_subset_iUnion_range

/-- The pieces cover exactly the critical set. -/
theorem iUnion_range : ⋃ a, range (i a) = criticalPoints I f :=
  h.isComponentFamily.iUnion_eq

/-- A point is critical exactly when it lies on some piece. -/
theorem mem_criticalPoints_iff : x ∈ criticalPoints I f ↔ ∃ a, x ∈ range (i a) := by
  rw [← h.iUnion_range, mem_iUnion]

/-- Every connected component of the critical set is the image of a piece. -/
theorem exists_range_eq_connectedComponentIn (hx : x ∈ criticalPoints I f) :
    ∃ a, range (i a) = connectedComponentIn (criticalPoints I f) x := by
  obtain ⟨a, ha⟩ := h.mem_criticalPoints_iff.1 hx
  exact ⟨a, h.range_eq_connectedComponentIn_of_mem a ha⟩

/-- Distinct pieces are disjoint. -/
theorem pairwise_disjoint_range : Pairwise (Disjoint on fun a ↦ range (i a)) :=
  h.isComponentFamily.pairwise_disjoint

/-- Each critical point lies on exactly one piece. -/
theorem existsUnique_mem_range (hx : x ∈ criticalPoints I f) : ∃! a, x ∈ range (i a) :=
  h.isComponentFamily.existsUnique_mem hx

/-- Two pieces passing through the same point have the same index. -/
theorem eq_of_apply_eq {a b : ι} {s : S a} {s' : S b} (hss' : i a s = i b s') : a = b :=
  h.isComponentFamily.eq_of_mem (mem_range_self s) ⟨s', hss'.symm⟩

/-- On a compact manifold a Morse–Bott family has finitely many pieces. -/
theorem finite [CompactSpace M] : Finite ι :=
  finite_univ_iff.1 <| h.locallyFinite_range.finite_of_compact fun a ↦
    have := h.nonempty a
    range_nonempty (i a)

/-- Each piece is closed, as a connected component of the closed critical set. -/
theorem isClosed_range [IsManifold I 1 M] (a : ι) : IsClosed (range (i a)) :=
  h.isComponentFamily.isClosed (isClosed_criticalPoints (h.contMDiff.of_le (by simp))) a

/-- Each piece is preconnected, since its image is a connected component of the critical set. -/
theorem preconnectedSpace (a : ι) : PreconnectedSpace (S a) := by
  obtain ⟨s₀⟩ := h.nonempty a
  refine ⟨(i a).isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ, h.range_eq_connectedComponentIn a s₀]
  exact isPreconnected_connectedComponentIn

/-- A piece lying in a compact set is compact, since its image is closed. -/
theorem compactSpace_of_range_subset [IsManifold I 1 M] {K : Set M} (hK : IsCompact K) {a : ι}
    (ha : range (i a) ⊆ K) : CompactSpace (S a) :=
  isCompact_univ_iff.1 <| (i a).isEmbedding.isInducing.isCompact_iff.2 <| by
    rw [image_univ]
    exact hK.of_isClosed_subset (h.isClosed_range a) ha

/-- Only finitely many pieces lie in a compact set, since only finitely many meet it. -/
theorem finite_setOf_range_subset {K : Set M} (hK : IsCompact K) :
    {a | range (i a) ⊆ K}.Finite :=
  (h.locallyFinite_range.finite_nonempty_inter_compact hK).subset fun a ha ↦
    have := h.nonempty a
    (range_nonempty (i a)).mono (subset_inter subset_rfl ha)

/-- Only finitely many pieces lie inside a compact band `f⁻¹[a, b]`. So only finitely many indices
satisfy a condition `p` which puts the piece in that band. -/
theorem finite_subtype_of_forall_mem_Icc {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b))
    {p : ι → Prop} (hp : ∀ j, p j → ∀ s, f (i j s) ∈ Icc a b) : Finite {j // p j} :=
  ((h.finite_setOf_range_subset hK).subset (t := {j | p j}) fun j hj ↦
    range_subset_iff.2 (hp j hj)).to_subtype

/-- Only finitely many pieces lie on a level `f = c` inside a compact band `f⁻¹[a, b]`, since they
all lie in the band. So only finitely many indices satisfy a condition `p` which puts the piece on
that level. -/
theorem finite_subtype_of_forall_apply_eq {a b c : ℝ} (hK : IsCompact (f ⁻¹' Icc a b))
    (hc : c ∈ Icc a b) {p : ι → Prop} (hp : ∀ j, p j → ∀ s, f (i j s) = c) : Finite {j // p j} :=
  h.finite_subtype_of_forall_mem_Icc hK fun j hj s ↦ hp j hj s ▸ hc

/-- A piece on a level `f = c` inside a compact band `f⁻¹[a, b]` is compact, since it lies in the
band. -/
theorem compactSpace_of_forall_apply_eq [IsManifold I 1 M] {a b c : ℝ}
    (hK : IsCompact (f ⁻¹' Icc a b)) (hc : c ∈ Icc a b) {j : ι} (hj : ∀ s, f (i j s) = c) :
    CompactSpace (S j) :=
  h.compactSpace_of_range_subset hK <| range_subset_iff.2 fun s ↦ by
    rw [mem_preimage, hj s]
    exact hc

/-- **A Morse–Bott function takes a single value on each piece**, its critical value: `f ∘ i a` is
locally constant, and the piece is connected because its image is a connected component of the
critical set. -/
theorem subsingleton_image_range [∀ a, IsManifold (J a) 1 (S a)] (hn : n ≠ 0) (a : ι) :
    (f '' range (i a)).Subsingleton := by
  have := h.preconnectedSpace a
  have hloc :=
    (h.isNondegenerateCriticalSubmanifold a).toIsCriticalSubmanifold.isLocallyConstant_comp hn
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨s', rfl⟩, rfl⟩
  exact hloc.apply_eq_of_preconnectedSpace s s'

/-- A piece lies wholly on one side of every level `c`: either `f ≤ c` or `c < f` on all of it,
since a Morse–Bott function takes a single value on each piece. -/
theorem forall_le_or_forall_lt [∀ a, IsManifold (J a) 1 (S a)] (hn : n ≠ 0) (a : ι) (c : ℝ) :
    (∀ s, f (i a s) ≤ c) ∨ ∀ s, c < f (i a s) := by
  obtain ⟨s₀⟩ := h.nonempty a
  have hconst (s : S a) : f (i a s) = f (i a s₀) := h.subsingleton_image_range hn a
    (mem_image_of_mem f (mem_range_self s)) (mem_image_of_mem f (mem_range_self s₀))
  rcases le_or_gt (f (i a s₀)) c with hc | hc
  · exact Or.inl fun s ↦ (hconst s).trans_le hc
  · exact Or.inr fun s ↦ hc.trans_eq (hconst s).symm

/-- A critical point on the level `f = c` lies on a piece on that level, since a Morse–Bott
function takes a single value on each piece. -/
theorem mem_iUnion_range_of_apply_eq [∀ a, IsManifold (J a) 1 (S a)] (hn : n ≠ 0)
    (hx : x ∈ criticalPoints I f) {c : ℝ} (hfx : f x = c) :
    x ∈ ⋃ a : {a // ∀ s, f (i a s) = c}, range (i a) := by
  obtain ⟨a, s, rfl⟩ := mem_iUnion.1 (h.criticalPoints_subset_iUnion_range hx)
  exact mem_iUnion.2 ⟨⟨a, fun s' ↦ (h.subsingleton_image_range hn a (mem_image_of_mem f
    (mem_range_self s')) (mem_image_of_mem f (mem_range_self s))).trans hfx⟩, s, rfl⟩

/-- **A Morse–Bott function takes finitely many critical values on a compact set**: only finitely
many pieces meet the set, and the function takes a single value on each. -/
theorem finite_image_criticalPoints_inter [∀ a, IsManifold (J a) 1 (S a)] (hn : n ≠ 0)
    {K : Set M} (hK : IsCompact K) : (f '' (criticalPoints I f ∩ K)).Finite := by
  refine ((h.locallyFinite_range.finite_nonempty_inter_compact hK).biUnion
    fun a _ ↦ (h.subsingleton_image_range hn a).finite).subset ?_
  rintro _ ⟨x, ⟨hx, hxK⟩, rfl⟩
  obtain ⟨a, hxa⟩ := h.mem_criticalPoints_iff.1 hx
  exact mem_biUnion ⟨x, hxa, hxK⟩ (mem_image_of_mem f hxa)

/-- **A Morse–Bott function on a compact manifold has finitely many critical values**: it has
finitely many pieces and takes a single value on each. -/
theorem finite_image_criticalPoints [CompactSpace M] [∀ a, IsManifold (J a) 1 (S a)]
    (hn : n ≠ 0) : (f '' criticalPoints I f).Finite := by
  simpa using h.finite_image_criticalPoints_inter hn isCompact_univ

/-- A Morse–Bott family of `f` is also a Morse–Bott family of `-f`. -/
theorem neg : IsMorseBottFamily i (-f) where
  contMDiff := contDiff_neg.contMDiff.comp h.contMDiff
  isNondegenerateCriticalSubmanifold a := (h.isNondegenerateCriticalSubmanifold a).neg
  nonempty := h.nonempty
  boundarylessManifold := h.boundarylessManifold
  range_eq_connectedComponentIn a s := by
    rw [criticalPoints_neg]
    exact h.range_eq_connectedComponentIn a s
  range_injective := h.range_injective
  criticalPoints_subset_iUnion_range := by
    rw [criticalPoints_neg]
    exact h.criticalPoints_subset_iUnion_range
  locallyFinite_range := h.locallyFinite_range

/-- A Morse–Bott family depends on the embeddings only through their underlying maps, so it passes
to a family of embeddings with the same maps and possibly another order of smoothness. -/
theorem congr {n' : ℕ∞ω} {i' : ∀ a, SmoothEmbedding (J a) I n' (S a) M}
    (hi : ∀ a, ⇑(i' a) = ⇑(i a)) : IsMorseBottFamily i' f where
  contMDiff := h.contMDiff
  isNondegenerateCriticalSubmanifold a := (h.isNondegenerateCriticalSubmanifold a).congr (hi a)
  nonempty := h.nonempty
  boundarylessManifold := h.boundarylessManifold
  range_eq_connectedComponentIn a s := by
    rw [hi]
    exact h.range_eq_connectedComponentIn a s
  range_injective := by simpa only [hi] using h.range_injective
  criticalPoints_subset_iUnion_range := by
    simpa only [hi] using h.criticalPoints_subset_iUnion_range
  locallyFinite_range := by simpa only [hi] using h.locallyFinite_range

omit h in
/-- A family exhibits `-f` as a Morse–Bott function exactly when it exhibits `f` as one. -/
@[simp]
theorem _root_.TauCeti.isMorseBottFamily_neg_iff :
    IsMorseBottFamily i (-f) ↔ IsMorseBottFamily i f :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsMorseBottFamily.neg⟩

section Boundaryless

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- A critical point is nondegenerate exactly when the piece through it is modelled on a trivial
space, that is, is zero-dimensional. -/
theorem isManifoldNondegenerateCriticalPoint_iff (hn : n ≠ 0) {a : ι} (hx : x ∈ range (i a)) :
    IsManifoldNondegenerateCriticalPoint I f x ↔ Subsingleton (E' a) := by
  obtain ⟨s, rfl⟩ := hx
  refine ⟨fun hs ↦ ?_, fun _ ↦ ?_⟩
  · exact (h.isNondegenerateCriticalSubmanifold a).toIsCriticalSubmanifold
      |>.subsingleton_of_isManifoldNondegenerateCriticalPoint hn hs
  · exact SmoothEmbedding.isNondegenerateCriticalSubmanifold_iff_of_subsingleton.1
      (h.isNondegenerateCriticalSubmanifold a) s

/-- **Zero-dimensional Morse–Bott functions are Morse.** A function with a Morse–Bott family whose
pieces are all modelled on trivial spaces is a Morse function. -/
theorem isMorse_of_subsingleton [∀ a, Subsingleton (E' a)] (hn : n ≠ 0) : IsMorse I f := by
  refine isMorseOn_univ.1
    (isMorseOn_iff_criticalPoints.2 ⟨h.contMDiff.contMDiffOn, fun x _ hx ↦ ?_⟩)
  obtain ⟨a, ha⟩ := h.mem_criticalPoints_iff.1 hx
  exact (h.isManifoldNondegenerateCriticalPoint_iff hn ha).2 inferInstance

end Boundaryless

/-- For a Morse function the image of each piece of a Morse–Bott family is a single point, since
the critical points are isolated. -/
theorem range_eq_singleton_of_isMorse [IsManifold I 1 M] (hf : IsMorse I f) (a : ι) (s : S a) :
    range (i a) = {i a s} := by
  have : T1Space M := I.t1Space M
  rw [h.range_eq_connectedComponentIn a s]
  exact connectedComponentIn_eq_singleton (h.range_subset_criticalPoints a (mem_range_self s))
    (hf.eventually_eq_of_mem_criticalPoints _)

/-- For a Morse function each piece of a Morse–Bott family is a single point. -/
theorem subsingleton_of_isMorse [IsManifold I 1 M] (hf : IsMorse I f) (a : ι) :
    Subsingleton (S a) :=
  ⟨fun s t ↦ (i a).isEmbedding.injective <|
    (h.range_eq_singleton_of_isMorse hf a s).subset (mem_range_self t) |>.symm⟩

end IsMorseBottFamily

/-- **Morse–Bott critical submanifolds partitioning the critical set form a Morse–Bott family.**
Let `f` be smooth and let each `i a` be a `C²` nondegenerate critical submanifold of `f`, with a
nonempty preconnected source modelled without boundary. If the images of the `i a` are pairwise
disjoint and cover the critical set, then they are exactly the connected components of the
critical set and form a locally finite family, so the family exhibits `f` as a Morse–Bott
function. -/
theorem IsMorseBottFamily.of_pairwise_disjoint [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [∀ a, (J a).Boundaryless] [∀ a, Nonempty (S a)]
    [∀ a, PreconnectedSpace (S a)] (hn : 2 ≤ n) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hi : ∀ a, (i a).IsNondegenerateCriticalSubmanifold f)
    (hdisj : Pairwise (Disjoint on fun a ↦ range (i a)))
    (hcover : criticalPoints I f ⊆ ⋃ a, range (i a)) : IsMorseBottFamily i f := by
  choose U hUo hU using fun a ↦ (hi a).exists_isOpen_criticalPoints_inter_eq_range hn
  have hcrit : IsClosed (criticalPoints I f) := isClosed_criticalPoints (hf.of_le (by simp))
  have hrange (a : ι) : range (i a) ⊆ criticalPoints I f := by
    rintro _ ⟨s, rfl⟩
    exact (hi a).mem_criticalPoints s
  have hrangeU (a : ι) : range (i a) ⊆ U a := fun x hx ↦ by
    rw [← hU a] at hx
    exact hx.2
  -- A point of the `b`-th piece lying in `U a` forces `b = a`.
  have hindex {a b : ι} {x : M} (hxb : x ∈ range (i b)) (hxU : x ∈ U a) : b = a := by
    by_contra hba
    have hxa : x ∈ range (i a) := by
      rw [← hU a]
      exact ⟨hrange b hxb, hxU⟩
    exact disjoint_left.1 (hdisj hba : Disjoint (range (i b)) (range (i a))) hxb hxa
  -- Each piece is closed: within the closed critical set, it is the complement of the open sets
  -- `U b` cutting out the other pieces.
  have hclosed (a : ι) : IsClosed (range (i a)) := by
    have heq : range (i a) = criticalPoints I f ∩ (⋃ b, ⋃ (_ : b ≠ a), U b)ᶜ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx ↦ ⟨hrange a hx, fun b hba hxU ↦ hba (hindex hx hxU).symm⟩,
        fun ⟨hx, hxU⟩ ↦ ?_⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hcover hx)
      by_cases hba : b = a
      · exact hba ▸ hb
      · exact absurd (hrangeU b hb) (hxU b hba)
    rw [heq]
    exact hcrit.inter (isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hUo b).isClosed_compl
  refine
    { contMDiff := hf
      isNondegenerateCriticalSubmanifold := hi
      nonempty := inferInstance
      boundarylessManifold := fun _ ↦ inferInstance
      range_eq_connectedComponentIn := fun a s ↦
        (hi a).range_eq_connectedComponentIn hn (hclosed a) s
      range_injective := fun a b hab ↦ by_contra fun hba ↦ ?_
      criticalPoints_subset_iUnion_range := hcover
      locallyFinite_range := fun x ↦ ?_ }
  · have hab' : range (i a) = range (i b) := hab
    have hd : Disjoint (range (i a)) (range (i b)) := hdisj hba
    rw [hab'] at hd
    exact (range_nonempty (i b)).ne_empty (disjoint_self.1 hd)
  · -- Near a critical point only its own piece occurs; away from the critical set, none does.
    by_cases hx : x ∈ criticalPoints I f
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover hx)
      exact ⟨U a, (hUo a).mem_nhds (hrangeU a ha),
        (finite_singleton a).subset fun b ⟨_, hyb, hyU⟩ ↦ hindex hyb hyU⟩
    · exact ⟨(criticalPoints I f)ᶜ, hcrit.isOpen_compl.mem_nhds hx,
        finite_empty.subset fun b ⟨_, hyb, hy⟩ ↦ hy (hrange b hyb)⟩

/-- **Orbits of a connected group partitioning the critical set form a Morse–Bott family.** Let a
connected group `Z` act on `M` with continuous orbit maps `k ↦ k • x`, and let `f` be smooth. Let
each `ψ a` be the inclusion of a set `P a` that is the `Z`-orbit of a point `x a`, a `C²`
nondegenerate critical submanifold of `f` with source modelled without boundary. If distinct
indices give distinct orbits and the orbits cover the critical set, then the family exhibits `f` as
a Morse–Bott function: the orbits are connected and pairwise disjoint, so
`TauCeti.IsMorseBottFamily.of_pairwise_disjoint` applies. -/
theorem IsMorseBottFamily.of_forall_eq_orbit [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [∀ a, (J a).Boundaryless] {Z : Type*} [Group Z] [TopologicalSpace Z]
    [ConnectedSpace Z] [MulAction Z M] (hZ : ∀ x : M, Continuous fun k : Z ↦ k • x)
    {P : ι → Set M} [∀ a, ChartedSpace (H' a) (P a)]
    {ψ : ∀ a, SmoothEmbedding (J a) I n (P a) M} (hn : 2 ≤ n) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hψ : ∀ a, ⇑(ψ a) = Subtype.val) (hnd : ∀ a, (ψ a).IsNondegenerateCriticalSubmanifold f)
    (x : ι → M) (hP : ∀ a, P a = MulAction.orbit Z (x a)) (hinj : Injective P)
    (hcover : criticalPoints I f ⊆ ⋃ a, P a) : IsMorseBottFamily ψ f := by
  have hrange (a : ι) : range (ψ a) = P a := by rw [hψ, Subtype.range_coe]
  have (a : ι) : Nonempty (P a) := ⟨⟨x a, by rw [hP]; exact MulAction.mem_orbit_self (x a)⟩⟩
  have (a : ι) : PreconnectedSpace (P a) := by
    rw [← isPreconnected_iff_preconnectedSpace, hP]
    exact (isConnected_range (hZ (x a))).isPreconnected
  refine IsMorseBottFamily.of_pairwise_disjoint hn hf hnd (fun a b hab ↦ ?_)
    (by rwa [iUnion_congr hrange])
  simp only [onFun, hrange, hP]
  exact (MulAction.orbit.eq_or_disjoint (x a) (x b)).resolve_left fun h ↦
    hab (hinj (by rw [hP, hP, h]))

/-- **Morse functions are Morse–Bott.** On a boundaryless finite-dimensional manifold, the
critical points of a Morse function, each included as a point from a trivial model space, form a
Morse–Bott family. -/
theorem IsMorse.exists_isMorseBottFamily [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I n M] (hf : IsMorse I f) (hn : 1 ≤ n) (Z : Type*) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Subsingleton Z] :
    ∃ i : ∀ _ : criticalPoints I f, SmoothEmbedding 𝓘(ℝ, Z) I n Z M,
      (∀ a z, i a z = a) ∧ IsMorseBottFamily i f := by
  have : T1Space M := I.t1Space M
  have : IsManifold I 1 M := .of_le hn
  let i : ∀ _ : criticalPoints I f, SmoothEmbedding 𝓘(ℝ, Z) I n Z M := fun a ↦
    .ofIsSmoothEmbedding _ (isSmoothEmbedding_const_of_subsingleton hn (a : M))
  have hrange (a : criticalPoints I f) : range (i a) = {(a : M)} := by
    rw [SmoothEmbedding.coe_ofIsSmoothEmbedding]
    exact range_const
  have hi (a : criticalPoints I f) (z : Z) : i a z = a :=
    SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _
  refine ⟨i, hi, ⟨hf.contMDiff, fun a ↦ ?_, fun _ ↦ ⟨0⟩, fun _ ↦ inferInstance, fun a z ↦ ?_,
    fun a b hab ↦ ?_, ?_, ?_⟩⟩
  · exact SmoothEmbedding.isNondegenerateCriticalSubmanifold_iff_of_subsingleton.2 fun z ↦
      hi a z ▸ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints a.property
  · rw [hrange, hi]
    exact (connectedComponentIn_eq_singleton a.property
      (hf.eventually_eq_of_mem_criticalPoints a)).symm
  · simpa [hrange, Subtype.ext_iff] using hab
  · intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, by rw [hrange]; exact mem_singleton x⟩
  · intro x
    obtain ⟨t, ht, hxt⟩ := (hf.eventually_eq_of_mem_criticalPoints x).exists_mem
    refine ⟨t, ht, Set.Subsingleton.finite fun a ha b hb ↦ ?_⟩
    obtain ⟨y, hya, hyt⟩ := ha
    obtain ⟨z, hzb, hzt⟩ := hb
    simp only [hrange, mem_singleton_iff] at hya hzb
    subst hya hzb
    exact Subtype.ext ((hxt _ hyt a.property).trans (hxt _ hzt b.property).symm)

/-- **A constant function is Morse–Bott.** On a nonempty connected manifold without boundary, the
identity embedding exhibits a constant function as a Morse–Bott function, with the whole manifold
as its only critical submanifold. -/
theorem isMorseBottFamily_const [IsManifold I n M] [BoundarylessManifold I M] [ConnectedSpace M]
    (c : ℝ) :
    IsMorseBottFamily (fun _ : Unit ↦ SmoothEmbedding.id (I := I) (n := n) (M := M))
      (fun _ ↦ c) := by
  have hrange : range (SmoothEmbedding.id (I := I) (n := n) (M := M)) = univ := by
    rw [SmoothEmbedding.coe_id, range_id]
  refine ⟨contMDiff_const, fun _ ↦ SmoothEmbedding.isNondegenerateCriticalSubmanifold_id_const c,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ x ↦ ?_, fun _ _ _ ↦ rfl, ?_,
    (locallyFinite_of_finite _)⟩
  · rw [hrange, criticalPoints_const, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  · rw [criticalPoints_const]
    exact subset_iUnion_of_subset () hrange.ge

/-- **A constant function is Morse–Bott, with one piece for each connected component.** On a
locally connected manifold without boundary, the inclusions of the connected components, each an
open subset, exhibit a constant function as a Morse–Bott function. Every point is critical, so the
critical set is the whole manifold and its connected components are those of the manifold. No
compactness or connectedness is assumed. -/
theorem isMorseBottFamily_ofOpens_const [IsManifold I n M] [BoundarylessManifold I M]
    [LocallyConnectedSpace M] (hn : n ≠ 0) (c : ℝ) :
    IsMorseBottFamily
      (fun C : ConnectedComponents M ↦ SmoothEmbedding.ofOpens (I := I) (n := n) C.opens)
      (fun _ ↦ c) := by
  have hrange (C : ConnectedComponents M) :
      range (SmoothEmbedding.ofOpens (I := I) (n := n) C.opens) = C.opens := by
    rw [SmoothEmbedding.coe_ofOpens, Subtype.range_coe]
  have hmem (x : M) : x ∈ ((ConnectedComponents.mk x).opens : Set M) :=
    ConnectedComponents.mem_opens.2 rfl
  refine ⟨contMDiff_const,
    fun C ↦ SmoothEmbedding.isNondegenerateCriticalSubmanifold_ofOpens_const hn C.opens c,
    fun C ↦ ?_, fun _ ↦ inferInstance, fun C x ↦ ?_, fun C D h ↦ ?_, ?_, fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    exact ⟨⟨x, hmem x⟩⟩
  · have hx : ConnectedComponents.mk (x : M) = C := ConnectedComponents.mem_opens.1 x.property
    rw [hrange, criticalPoints_const, connectedComponentIn_univ, SmoothEmbedding.ofOpens_apply,
      ← ConnectedComponents.coe_opens_mk, hx]
  · -- A component is recovered from any of its points.
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    have h' : ((ConnectedComponents.mk x).opens : Set M) = D.opens := by
      simpa only [hrange] using h
    have hx : x ∈ (D.opens : Set M) := h' ▸ hmem x
    exact ConnectedComponents.mem_opens.1 hx
  · rw [criticalPoints_const]
    exact fun x _ ↦ mem_iUnion.2 ⟨ConnectedComponents.mk x, by rw [hrange]; exact hmem x⟩
  · -- The component of `x` is a neighbourhood of `x` meeting no other component.
    refine ⟨_, (ConnectedComponents.mk x).opens.isOpen.mem_nhds (hmem x),
      (finite_singleton (ConnectedComponents.mk x)).subset fun C ⟨y, hyC, hyx⟩ ↦ ?_⟩
    simp only [hrange, SetLike.mem_coe, ConnectedComponents.mem_opens] at hyC hyx
    exact hyC.symm.trans hyx

section Prod

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : V → ℝ}

/-- **The model Morse–Bott function on a product.** Let `M` be a nonempty preconnected manifold
without boundary and let `q` be a smooth function on a finite-dimensional space `V` whose only
critical point is `0`, where it is nondegenerate. Then the slice `M × {0}` alone exhibits
`(x, v) ↦ q v` as a Morse–Bott function on `M × V`. -/
theorem isMorseBottFamily_comp_snd [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I n M]
    [Nonempty M] [PreconnectedSpace M] (hn : 2 ≤ n) (hq : ContDiff ℝ ∞ q)
    (hcrit : criticalPoints 𝓘(ℝ, V) q = {0}) (h0 : IsNondegenerateCriticalPoint q 0) :
    IsMorseBottFamily (fun _ : Unit ↦ SmoothEmbedding.ofIsSmoothEmbedding _
      (isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero (I := I) (I' := 𝓘(ℝ, V)) (n := n)
        (M := M) (c := (0 : V)) (by simp))) (q ∘ Prod.snd) := by
  have : IsManifold I 2 M := .of_le hn
  refine .of_pairwise_disjoint hn (hq.contMDiff.comp contMDiff_snd)
    (fun _ ↦ SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp_snd h0 _)
    (Subsingleton.pairwise) ?_
  rw [criticalPoints_comp_snd, hcrit]
  rintro ⟨x, v⟩ ⟨-, rfl : v = 0⟩
  exact mem_iUnion.2 ⟨(), x, SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ x⟩

/-- **An isolated degenerate critical point of the fibre function obstructs Morse–Bott.** Let `q`
be a function on a finite-dimensional space `V` with an isolated critical point `y` at which it is
degenerate, that is, at which `q` is not a nondegenerate critical point. Then for nonempty `M` no
family of smooth embeddings exhibits `(x, v) ↦ q v` as a Morse–Bott function on `M × V`: along
the critical slice `M × {y}` the kernel of the critical Hessian is larger than the tangent space of
any piece through it. -/
theorem not_isMorseBottFamily_comp_snd [Nonempty M] {y : V}
    (hy : y ∈ criticalPoints 𝓘(ℝ, V) q)
    (hiso : ∀ᶠ z in 𝓝 y, z ∈ criticalPoints 𝓘(ℝ, V) q → z = y)
    (hdeg : ¬IsNondegenerateCriticalPoint q y)
    (i : ∀ a, SmoothEmbedding (J a) (I.prod 𝓘(ℝ, V)) n (S a) (M × V)) :
    ¬IsMorseBottFamily i (q ∘ Prod.snd) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have hxy : (x, y) ∈ criticalPoints (I.prod 𝓘(ℝ, V)) (q ∘ Prod.snd) := by
    rw [criticalPoints_comp_snd]
    exact ⟨mem_univ x, hy⟩
  obtain ⟨a, s, hs⟩ := h.mem_criticalPoints_iff.1 hxy
  -- The piece through `(x, y)` lies in the slice `M × {y}`: its image under `Prod.snd` is a
  -- preconnected set of critical points of `q` through the isolated critical point `y`.
  have hslice (t : S a) : (i a t).2 = y := by
    have hsub : Prod.snd '' connectedComponentIn (criticalPoints (I.prod 𝓘(ℝ, V))
        (q ∘ Prod.snd)) (x, y) ⊆ connectedComponentIn (criticalPoints 𝓘(ℝ, V) q) y := by
      refine (isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn)
        |>.subset_connectedComponentIn ⟨(x, y), mem_connectedComponentIn hxy, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp' := connectedComponentIn_subset _ _ hp
      rw [criticalPoints_comp_snd] at hp'
      exact hp'.2
    rw [connectedComponentIn_eq_singleton hy hiso] at hsub
    refine hsub ⟨i a t, ?_, rfl⟩
    rw [← hs, ← h.range_eq_connectedComponentIn a s]
    exact mem_range_self t
  -- A Morse–Bott piece inside the slice `M × {y}` forces `q` to be nondegenerate at `y`.
  have : Nonempty (S a) := ⟨s⟩
  exact hdeg <|
    (h.isNondegenerateCriticalSubmanifold a).isNondegenerateCriticalPoint_of_snd_eq hslice

end Prod

end TauCeti
