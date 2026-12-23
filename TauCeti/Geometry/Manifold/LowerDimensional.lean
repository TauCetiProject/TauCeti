/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.TangentCondition
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.Sard.Meagre

/-!
# Subsets covered by smooth images of lower-dimensional manifolds

A subset `C` of a manifold `M` is **lower-dimensional** for `d`
(`TauCeti.IsLowerDimensional I d C`) when it is contained in the image of a smooth map from a
second-countable manifold without boundary of dimension `< d`. The definition asks that `C` be
covered by the images of countably many smooth maps from Euclidean spaces of dimension `< d`. This
avoids quantifying over manifolds, and it is right for `d = 0`: there is no manifold of negative
dimension, so only the empty set is lower-dimensional for `0`. The two descriptions agree:

* `ContMDiff.isLowerDimensional_range`: the image of a smooth map from a Lindelöf manifold
  without boundary of dimension `< d` is lower-dimensional for `d`;
* `TauCeti.isLowerDimensional_succ_iff`: a set which is lower-dimensional for `d + 1` is contained
  in the image of a single smooth map from a countable disjoint union of copies of `ℝᵈ`.

No regularity of `C` is asked: a smooth map from a lower-dimensional manifold can have a wild
image. But if `d ≤ dim M` and the model of `M` has no boundary, then a lower-dimensional set for `d`
is meagre (`TauCeti.IsLowerDimensional.isMeagre`).

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7, where this is the condition on the subcritical part of a
  mostly Legendrian subset.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {d e : ℕ} {C C' : Set M}

variable (I d) in
/-- A subset `C` of a manifold `M` is **lower-dimensional** for `d` when it is covered by the images
of countably many smooth maps from Euclidean spaces of dimension `< d`. Equivalently, it is
contained in the image of a smooth map from a second-countable manifold without boundary of
dimension `< d`; for `d = 0` it is empty. -/
def IsLowerDimensional (C : Set M) : Prop :=
  ∃ s : Set (Σ k : Fin d, C^∞⟮𝓡 k, EuclideanSpace ℝ (Fin k); I, M⟯),
    s.Countable ∧ C ⊆ ⋃ g ∈ s, range g.2

/-- The defining property of a lower-dimensional set. -/
theorem isLowerDimensional_iff : IsLowerDimensional I d C ↔
    ∃ s : Set (Σ k : Fin d, C^∞⟮𝓡 k, EuclideanSpace ℝ (Fin k); I, M⟯),
      s.Countable ∧ C ⊆ ⋃ g ∈ s, range g.2 :=
  Iff.rfl

variable (I d) in
/-- The empty set is lower-dimensional. -/
@[simp]
theorem isLowerDimensional_empty : IsLowerDimensional I d (∅ : Set M) :=
  ⟨∅, countable_empty, empty_subset _⟩

/-- A subset of a lower-dimensional set is lower-dimensional. -/
theorem IsLowerDimensional.mono (h : IsLowerDimensional I d C) (hC : C' ⊆ C) :
    IsLowerDimensional I d C' :=
  let ⟨s, hs, hCs⟩ := h
  ⟨s, hs, hC.trans hCs⟩

/-- A lower-dimensional set for `d` is lower-dimensional for every `e ≥ d`. -/
theorem IsLowerDimensional.mono_dim (h : IsLowerDimensional I d C) (hde : d ≤ e) :
    IsLowerDimensional I e C := by
  obtain ⟨s, hs, hCs⟩ := h
  refine ⟨(fun g ↦ ⟨g.1.castLE hde, g.2⟩) '' s, hs.image _, ?_⟩
  rwa [biUnion_image]

/-- Only the empty set is lower-dimensional for `0`: a manifold of negative dimension is empty. -/
@[simp]
theorem isLowerDimensional_zero_iff : IsLowerDimensional I 0 C ↔ C = ∅ := by
  refine ⟨fun ⟨s, _, hCs⟩ ↦ subset_empty_iff.1 (hCs.trans ?_),
    fun h ↦ h ▸ isLowerDimensional_empty I 0⟩
  exact iUnion₂_subset fun g ↦ g.1.elim0

/-- A countable union is lower-dimensional exactly when each of its members is. -/
@[simp]
theorem isLowerDimensional_iUnion_iff {ι : Sort*} [Countable ι] {C : ι → Set M} :
    IsLowerDimensional I d (⋃ i, C i) ↔ ∀ i, IsLowerDimensional I d (C i) := by
  refine ⟨fun h i ↦ h.mono (subset_iUnion C i), fun h ↦ ?_⟩
  choose s hs hCs using h
  refine ⟨⋃ i, s i, countable_iUnion hs, iUnion_subset fun i ↦ (hCs i).trans ?_⟩
  exact biUnion_subset_biUnion_left (subset_iUnion s i)

/-- A union of two sets is lower-dimensional exactly when both of them are. -/
@[simp]
theorem isLowerDimensional_union_iff :
    IsLowerDimensional I d (C ∪ C') ↔ IsLowerDimensional I d C ∧ IsLowerDimensional I d C' := by
  simp only [union_eq_iUnion, isLowerDimensional_iUnion_iff, Bool.forall_bool, Bool.cond_true,
    Bool.cond_false, and_comm]

/-- **Images of smooth maps from lower-dimensional manifolds.** The image of a smooth map from a
Lindelöf (for instance second-countable) manifold without boundary of dimension `< d` is
lower-dimensional for `d`. -/
theorem _root_.ContMDiff.isLowerDimensional_range {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
    [LindelofSpace N] {g : N → M} (hg : ContMDiff J I ∞ g) (hd : finrank ℝ E' < d) :
    IsLowerDimensional I d (range g) := by
  have h (x : N) : ∃ p : C^∞⟮𝓡 (finrank ℝ E'), EuclideanSpace ℝ (Fin (finrank ℝ E')); J, N⟯,
      range p ∈ 𝓝 x := by
    obtain ⟨U, hxU, ⟨Φ⟩⟩ := exists_opens_diffeomorph_euclideanSpace (n := ⊤)
      (BoundarylessManifold.isInteriorPoint (I := J) (x := x))
    refine ⟨⟨Subtype.val ∘ Φ.symm, contMDiff_subtypeVal.comp Φ.symm.contMDiff⟩, ?_⟩
    rw [ContMDiffMap.coeFn_mk, EquivLike.range_comp, Subtype.range_coe]
    exact U.isOpen.mem_nhds hxU
  choose p hp using h
  obtain ⟨t, ht, htN⟩ := countable_cover_nhds hp
  refine ⟨(fun x ↦ ⟨⟨finrank ℝ E', hd⟩, ⟨g ∘ p x, hg.comp (p x).contMDiff⟩⟩) '' t, ht.image _, ?_⟩
  rw [biUnion_image]
  simp only [ContMDiffMap.coeFn_mk, range_comp, ← image_iUnion₂, htN, image_univ, subset_rfl]

/-- The image of a lower-dimensional set under a smooth map is lower-dimensional. -/
theorem IsLowerDimensional.image {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (h : IsLowerDimensional I d C) {f : M → N} (hf : ContMDiff I J ∞ f) :
    IsLowerDimensional J d (f '' C) := by
  obtain ⟨s, hs, hCs⟩ := h
  refine ⟨(fun g ↦ ⟨g.1, ⟨f ∘ g.2, hf.comp g.2.contMDiff⟩⟩) '' s, hs.image _, ?_⟩
  rw [biUnion_image]
  simpa only [ContMDiffMap.coeFn_mk, range_comp, image_iUnion₂] using image_mono hCs

/-- A countable set is lower-dimensional for every positive dimension. -/
theorem _root_.Set.Countable.isLowerDimensional (hC : C.Countable) (hd : 0 < d) :
    IsLowerDimensional I d C := by
  refine ⟨(fun x ↦ ⟨⟨0, hd⟩, ContMDiffMap.const x⟩) '' C, hC.image _, fun x hx ↦ ?_⟩
  rw [biUnion_image]
  exact mem_biUnion hx ⟨0, rfl⟩

/-- An embedded submanifold of dimension `< d` of a second-countable manifold is lower-dimensional
for `d`. -/
theorem IsEmbeddedSubmanifoldWith.isLowerDimensional [SecondCountableTopology M] {k : ℕ}
    {P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop} {S : Set M}
    (h : IsEmbeddedSubmanifoldWith I k P S) (hk : k < d) : IsLowerDimensional I d S := by
  have h' (x : S) : ∃ U : Set M, IsOpen U ∧ ↑x ∈ U ∧ IsLowerDimensional I d (S ∩ U) := by
    obtain ⟨-, U, hU, hxU, f, hf, hfU, -⟩ :=
      TauCeti.mem_submanifoldLocus.1 (h.mem_submanifoldLocus x.property)
    exact ⟨U, hU, hxU, hfU ▸ hf.contMDiff.isLowerDimensional_range (by simpa using hk)⟩
  choose U hU hxU hSU using h'
  obtain ⟨t, ht, hSt⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have := ht.to_subtype
  refine (isLowerDimensional_iUnion_iff.2 fun x : t ↦ hSU x).mono ?_
  rw [← inter_iUnion, iUnion_coe_set]
  exact subset_inter subset_rfl hSt

/-- **Lower-dimensional sets are images of lower-dimensional manifolds.** A set is
lower-dimensional for `d + 1` exactly when it is contained in the image of a smooth map from a
countable disjoint union of copies of `ℝᵈ`, a second-countable `d`-manifold. -/
theorem isLowerDimensional_succ_iff : IsLowerDimensional I (d + 1) C ↔
    ∃ (ι : Type) (_ : Countable ι) (g : (Σ _ : ι, EuclideanSpace ℝ (Fin d)) → M),
      ContMDiff (𝓡 d) I ∞ g ∧ C ⊆ range g := by
  refine ⟨fun ⟨s, hs, hCs⟩ ↦ ?_, fun ⟨ι, _, g, hg, hCg⟩ ↦
    (hg.isLowerDimensional_range (by simp)).mono hCg⟩
  have := hs.to_subtype
  -- A linear surjection from `ℝᵈ` raises the dimension of each parametrization to `d`.
  let L (k : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
      (LinearMap.funLeft ℝ ℝ (Fin.castLE k.is_le)).toContinuousLinearMap ∘L
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hL (k : Fin (d + 1)) : Surjective (L k) := by
    simp only [L, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap']
    exact (ContinuousLinearEquiv.surjective _).comp
      ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective _)).comp
        (ContinuousLinearEquiv.surjective _))
  -- Index the parametrizations by a set of natural numbers.
  obtain ⟨n, hn⟩ := exists_injective_nat s
  let φ := Equiv.ofInjective n hn
  let g (i : range n) := (φ.symm i).val
  refine ⟨range n, inferInstance, fun x ↦ (g x.1).2 (L _ x.2),
    contMDiff_sigma_iff.2 fun i ↦ (g i).2.contMDiff.comp (L _).contMDiff, fun x hx ↦ ?_⟩
  obtain ⟨h, hhs, y, rfl⟩ := mem_iUnion₂.1 (hCs hx)
  obtain ⟨z, rfl⟩ := hL h.1 y
  have hg : g (φ ⟨h, hhs⟩) = h := by simp only [g, Equiv.symm_apply_apply]
  exact ⟨⟨φ ⟨h, hhs⟩, z⟩, by dsimp only; rw [hg]⟩

/-- **Lower-dimensional sets are meagre.** In a manifold of dimension at least `d` whose model has
no boundary, a lower-dimensional set for `d` is meagre. -/
theorem IsLowerDimensional.isMeagre [I.Boundaryless] [IsManifold I ∞ M]
    (h : IsLowerDimensional I d C) (hd : d ≤ finrank ℝ E) : IsMeagre C := by
  obtain ⟨s, hs, hCs⟩ := h
  refine (isMeagre_biUnion hs fun g _ ↦ ?_).mono hCs
  refine g.2.contMDiff.isMeagre_range_of_finrank_mfderiv_lt le_rfl fun x ↦ ?_
  calc finrank ℝ (mfderiv (𝓡 g.1) I g.2 x).range
      ≤ finrank ℝ (TangentSpace (𝓡 g.1) x) := LinearMap.finrank_range_le _
    _ = g.1 := by rw [finrank_tangentSpace, finrank_euclideanSpace_fin]
    _ < finrank ℝ E := g.1.isLt.trans_le hd

end TauCeti
