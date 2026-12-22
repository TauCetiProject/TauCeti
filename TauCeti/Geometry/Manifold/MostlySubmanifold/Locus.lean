/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# The submanifold locus of a subset of a manifold

Let `S` be a subset of a manifold `M`, let `d` be a natural number and let `P` be a condition on
the subspaces of the tangent spaces of `M`, for instance being Lagrangian for a symplectic form or
lying in a hyperplane field. The **submanifold locus** `TauCeti.submanifoldLocus I d P S` is the
set of points of `S` near which `S` is an embedded `d`-dimensional submanifold whose tangent
spaces satisfy `P`. "Near `x`" means in some open neighbourhood `U` of `x` in `M`, and
the submanifold `S ∩ U` is presented as the image of a smooth embedding of `ℝᵈ`. This says of a
subset that it is a submanifold without putting a manifold structure on it.

A set is an embedded submanifold (`TauCeti.IsEmbeddedSubmanifold`) when it is equal to its
submanifold locus. Such a set need not be closed. An embedded submanifold of an open subset of `M`
is one of `M`, so for a closed set `C` the embedded submanifolds of `M ∖ C` are the
embedded submanifolds of `M` disjoint from `C`.

## Main declarations

* `TauCeti.submanifoldLocus`, `TauCeti.IsEmbeddedSubmanifold`.
* `Manifold.IsSmoothEmbedding.exists_euclideanSpace_comp`: a smooth embedding of a `d`-manifold
  restricts, near any point, to a smooth embedding of `ℝᵈ`.
* `Manifold.IsSmoothEmbedding.isEmbeddedSubmanifold_range`: the image of a smooth embedding of a
  `d`-manifold is an embedded submanifold.
* `TauCeti.submanifoldLocus_inter_of_isOpen`: the locus is local in the ambient manifold.
* `TauCeti.exists_isOpen_submanifoldLocus_eq_inter`: the locus of `S` is open in `S`.
* `TauCeti.isEmbeddedSubmanifold_submanifoldLocus`: the locus is an embedded submanifold.
* `Diffeomorph.submanifoldLocus_image`: the locus is transported by diffeomorphisms.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {d : ℕ}

namespace Manifold.IsSmoothEmbedding

/-- **Euclidean parametrizations of a smooth embedding.** Let `f` be a smooth embedding of a
`d`-manifold `N` without boundary, and let `s` be a neighbourhood of a point `x` of `N`. There is
an open embedding `p` of `ℝᵈ` into `N`, a local diffeomorphism whose image contains `x` and lies in
`s`, for which `f ∘ p` is a smooth embedding of `ℝᵈ`. -/
theorem exists_euclideanSpace_comp {f : N → M} (hf : IsSmoothEmbedding J I ∞ f)
    (hd : finrank ℝ E' = d) {x : N} {s : Set N} (hs : s ∈ 𝓝 x) :
    ∃ p : EuclideanSpace ℝ (Fin d) → N, IsOpenEmbedding p ∧ IsLocalDiffeomorph (𝓡 d) J ∞ p ∧
      x ∈ range p ∧ range p ⊆ s ∧ IsSmoothEmbedding (𝓡 d) I ∞ (f ∘ p) := by
  subst hd
  obtain ⟨U, hxU, hUs, ⟨Φ⟩⟩ := TauCeti.exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := J) (x := x)) hs
  have hp : IsOpenEmbedding (Subtype.val ∘ Φ.symm : _ → N) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp Φ.symm.toHomeomorph.isOpenEmbedding
  have hrange : range (Subtype.val ∘ Φ.symm : _ → N) = U := by
    rw [EquivLike.range_comp, Subtype.range_coe]
  have hpJ : IsLocalDiffeomorph (𝓡 (finrank ℝ E')) J ∞ (Subtype.val ∘ Φ.symm : _ → N) :=
    fun y ↦ (Φ.symm.isLocalDiffeomorph y).comp J N
      (TauCeti.isLocalDiffeomorph_subtype_val (Φ.symm y))
  have hfU := (hf.comp_subtypeVal U).isImmersion.isImmersionOfComplement_complement
  have hfp : IsImmersion (𝓡 (finrank ℝ E')) I ∞ ((f ∘ Subtype.val) ∘ Φ.symm) :=
    IsImmersionOfComplement.isImmersion fun y ↦
      TauCeti.isImmersionAtOfComplement_comp_diffeomorph_of_image_range_eq
        (toEuclidean (E := E')).symm (by simp [J.range_eq_univ]) Φ.symm le_rfl (hfU _)
  exact ⟨Subtype.val ∘ Φ.symm, hp, hpJ, hrange ▸ hxU, hrange ▸ hUs, hfp,
    hf.isEmbedding.comp hp.isEmbedding⟩

end Manifold.IsSmoothEmbedding

namespace TauCeti

/-! ### Definitions -/

variable (I d) in
/-- The **submanifold locus** of a subset `S` of a manifold `M`, for a dimension `d` and a
condition `P` on the subspaces of the tangent spaces: the set of points `x` of `S` with an open
neighbourhood `U` in `M` for which `S ∩ U` is the image of a smooth embedding of `ℝᵈ` whose
tangent images satisfy `P`. -/
def submanifoldLocus (P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop) (S : Set M) : Set M :=
  {x ∈ S | ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : EuclideanSpace ℝ (Fin d) → M,
    Manifold.IsSmoothEmbedding (𝓡 d) I ∞ f ∧ range f = S ∩ U ∧
      ∀ y, P (f y) (mfderiv (𝓡 d) I f y).range}

variable (I d) in
/-- A subset `S` of a manifold `M` is an **embedded submanifold** of dimension `d` with tangent
spaces satisfying `P` when every point of `S` has an open neighbourhood `U` in `M` for which
`S ∩ U` is the image of a smooth embedding of `ℝᵈ` whose tangent images satisfy `P`. The set `S`
need not be closed in `M`, and the empty set is an embedded submanifold of every dimension. -/
def IsEmbeddedSubmanifold (P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop) (S : Set M) :
    Prop :=
  S ⊆ submanifoldLocus I d P S

variable {P Q : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop} {S T U : Set M} {x : M}

/-- Membership in the submanifold locus. -/
theorem mem_submanifoldLocus : x ∈ submanifoldLocus I d P S ↔
    x ∈ S ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ f : EuclideanSpace ℝ (Fin d) → M,
      Manifold.IsSmoothEmbedding (𝓡 d) I ∞ f ∧ range f = S ∩ U ∧
        ∀ y, P (f y) (mfderiv (𝓡 d) I f y).range :=
  Iff.rfl

/-- The submanifold locus of `S` is contained in `S`. -/
theorem submanifoldLocus_subset : submanifoldLocus I d P S ⊆ S :=
  sep_subset _ _

/-- A set is an embedded submanifold exactly when it is contained in its submanifold locus. -/
theorem isEmbeddedSubmanifold_iff_subset :
    IsEmbeddedSubmanifold I d P S ↔ S ⊆ submanifoldLocus I d P S :=
  Iff.rfl

/-- Every point of an embedded submanifold lies in its submanifold locus. -/
theorem IsEmbeddedSubmanifold.mem_submanifoldLocus (h : IsEmbeddedSubmanifold I d P S)
    (hx : x ∈ S) : x ∈ submanifoldLocus I d P S :=
  h hx

/-- A set is an embedded submanifold exactly when it is its own submanifold locus. -/
theorem isEmbeddedSubmanifold_iff_eq :
    IsEmbeddedSubmanifold I d P S ↔ submanifoldLocus I d P S = S :=
  ⟨submanifoldLocus_subset.antisymm, fun h ↦ h.ge⟩

/-- The submanifold locus of an embedded submanifold is the whole set. -/
theorem IsEmbeddedSubmanifold.submanifoldLocus_eq (h : IsEmbeddedSubmanifold I d P S) :
    submanifoldLocus I d P S = S :=
  isEmbeddedSubmanifold_iff_eq.1 h

variable (I d P) in
/-- The empty set is an embedded submanifold of every dimension. -/
@[simp]
theorem isEmbeddedSubmanifold_empty : IsEmbeddedSubmanifold I d P (∅ : Set M) :=
  empty_subset _

/-- Weakening the condition on `d`-dimensional tangent spaces enlarges the submanifold locus. -/
theorem submanifoldLocus_mono_condition
    (h : ∀ x (L : Submodule ℝ (TangentSpace I x)), finrank ℝ L = d → P x L → Q x L) :
    submanifoldLocus I d P S ⊆ submanifoldLocus I d Q S := by
  rintro x ⟨hxS, U, hU, hxU, f, hf, hfU, hfP⟩
  refine ⟨hxS, U, hU, hxU, f, hf, hfU, fun y ↦ h _ _ ?_ (hfP y)⟩
  rw [LinearMap.finrank_range_of_inj (hf.isImmersion.mfderiv_injective (by simp) y),
    finrank_tangentSpace, finrank_euclideanSpace_fin]

/-- The submanifold locus depends only on the condition on `d`-dimensional tangent spaces. -/
theorem submanifoldLocus_congr
    (h : ∀ x (L : Submodule ℝ (TangentSpace I x)), finrank ℝ L = d → (P x L ↔ Q x L)) :
    submanifoldLocus I d P S = submanifoldLocus I d Q S :=
  (submanifoldLocus_mono_condition fun x L hL ↦ (h x L hL).1).antisymm
    (submanifoldLocus_mono_condition fun x L hL ↦ (h x L hL).2)

/-! ### Images of smooth embeddings, and locality -/

/-- If `S` agrees with the image of a smooth embedding `f` of a `d`-manifold on an open set
containing `f x`, and the tangent images of `f` satisfy `P`, then `f x` lies in the submanifold
locus of `S`. -/
theorem _root_.Manifold.IsSmoothEmbedding.mem_submanifoldLocus {f : N → M}
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) (hd : finrank ℝ E' = d)
    (hP : ∀ y, P (f y) (mfderiv J I f y).range) (hU : IsOpen U)
    (hfU : range f ∩ U = S ∩ U) {x : N} (hx : f x ∈ U) : f x ∈ submanifoldLocus I d P S := by
  obtain ⟨p, hp, hpJ, hxp, hpU, hfp⟩ :=
    hf.exists_euclideanSpace_comp hd (hf.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx))
  obtain ⟨W, hW, hWp⟩ := hf.isEmbedding.isOpen_iff.1 hp.isOpen_range
  have hxW : f x ∈ W := by rwa [← mem_preimage, hWp]
  refine ⟨((hfU.subset ⟨mem_range_self x, hx⟩).1), W ∩ U, hW.inter hU, ⟨hxW, hx⟩, f ∘ p, hfp, ?_,
    fun y ↦ ?_⟩
  · rw [range_comp, ← hWp, image_preimage_eq_range_inter, inter_comm W, ← inter_assoc, ← hfU,
      inter_assoc, inter_comm U, ← inter_assoc]
    refine (inter_eq_left.2 ?_).symm
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact hpU (hWp.subset hz)
  · rw [(hpJ y).range_mfderiv_comp (by simp)]
    exact hP (p y)

/-- **The image of a smooth embedding is an embedded submanifold.** -/
theorem _root_.Manifold.IsSmoothEmbedding.isEmbeddedSubmanifold_range {f : N → M}
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) (hd : finrank ℝ E' = d)
    (hP : ∀ y, P (f y) (mfderiv J I f y).range) : IsEmbeddedSubmanifold I d P (range f) := by
  rintro _ ⟨x, rfl⟩
  exact hf.mem_submanifoldLocus hd hP isOpen_univ rfl (mem_univ _)

/-- **The submanifold locus is local.** If `S` and `T` agree on an open set `U`, then so do their
submanifold loci. -/
theorem submanifoldLocus_inter_congr (hU : IsOpen U) (h : S ∩ U = T ∩ U) :
    submanifoldLocus I d P S ∩ U = submanifoldLocus I d P T ∩ U := by
  suffices ∀ {S T : Set M}, S ∩ U = T ∩ U →
      submanifoldLocus I d P S ∩ U ⊆ submanifoldLocus I d P T ∩ U from
    (this h).antisymm (this h.symm)
  rintro S T h x ⟨⟨hxS, V, hV, hxV, f, hf, hfV, hfP⟩, hxU⟩
  obtain ⟨y, rfl⟩ := hfV.superset ⟨hxS, hxV⟩
  refine ⟨hf.mem_submanifoldLocus finrank_euclideanSpace_fin hfP (hV.inter hU) ?_ ⟨hxV, hxU⟩, hxU⟩
  rw [hfV, inter_assoc, ← inter_assoc V, inter_self, inter_comm V, ← inter_assoc, h, inter_assoc]

/-- The submanifold locus of the intersection with an open set `U` is the part of the submanifold
locus in `U`. -/
theorem submanifoldLocus_inter_of_isOpen (hU : IsOpen U) :
    submanifoldLocus I d P (S ∩ U) = submanifoldLocus I d P S ∩ U := by
  rw [← submanifoldLocus_inter_congr hU (S := S ∩ U) (by rw [inter_assoc, inter_self])]
  exact (inter_eq_left.2 (submanifoldLocus_subset.trans inter_subset_right)).symm

/-- The intersection of an embedded submanifold with an open set is an embedded submanifold. -/
theorem IsEmbeddedSubmanifold.inter_of_isOpen (h : IsEmbeddedSubmanifold I d P S)
    (hU : IsOpen U) : IsEmbeddedSubmanifold I d P (S ∩ U) := by
  rw [isEmbeddedSubmanifold_iff_eq, submanifoldLocus_inter_of_isOpen hU, h.submanifoldLocus_eq]

/-- **The submanifold locus of `S` is open in `S`.** -/
theorem exists_isOpen_submanifoldLocus_eq_inter :
    ∃ U : Set M, IsOpen U ∧ submanifoldLocus I d P S = S ∩ U := by
  refine ⟨⋃₀ {U | IsOpen U ∧ S ∩ U ⊆ submanifoldLocus I d P S}, isOpen_sUnion fun U hU ↦ hU.1,
    Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, U, hU, hxU, f, hf, hfU, hfP⟩
    refine ⟨hxS, U, ⟨hU, fun z hz ↦ ?_⟩, hxU⟩
    exact ⟨hz.1, U, hU, hz.2, f, hf, hfU, hfP⟩
  · rintro x ⟨hxS, U, hU, hxU⟩
    exact hU.2 ⟨hxS, hxU⟩

/-- **The submanifold locus is an embedded submanifold.** -/
theorem isEmbeddedSubmanifold_submanifoldLocus :
    IsEmbeddedSubmanifold I d P (submanifoldLocus I d P S) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_submanifoldLocus_eq_inter (I := I) (d := d) (P := P) (S := S)
  rw [isEmbeddedSubmanifold_iff_eq, h, submanifoldLocus_inter_of_isOpen hU, h, inter_assoc,
    inter_self]

/-- The complement in a closed set of its submanifold locus is closed. -/
theorem _root_.IsClosed.sdiff_submanifoldLocus (hS : IsClosed S) :
    IsClosed (S \ submanifoldLocus I d P S) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_submanifoldLocus_eq_inter (I := I) (d := d) (P := P) (S := S)
  rw [h, sdiff_self_inter]
  exact hS.sdiff hU

/-- **The submanifold locus is the largest submanifold part.** If `C` is closed and `S \ C` is an
embedded submanifold, then `S \ C` is contained in the submanifold locus of `S`. -/
theorem IsEmbeddedSubmanifold.sdiff_subset_submanifoldLocus {C : Set M} (hC : IsClosed C)
    (h : IsEmbeddedSubmanifold I d P (S \ C)) : S \ C ⊆ submanifoldLocus I d P S := by
  rw [isEmbeddedSubmanifold_iff_subset, sdiff_eq, submanifoldLocus_inter_of_isOpen hC.isOpen_compl]
    at h
  exact h.trans inter_subset_left

/-! ### Transport by diffeomorphisms -/

section Transport

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M]
  [IsManifold I ∞ M₂] {P₂ : ∀ x : M₂, Submodule ℝ (TangentSpace I x) → Prop}

/-- **Transport of the submanifold locus.** If the differential of a diffeomorphism `Φ` matches the
condition `P` with the condition `P₂`, then `Φ x` lies in the submanifold locus of `Φ '' S` for
`P₂` exactly when `x` lies in the submanifold locus of `S` for `P`. -/
theorem _root_.Diffeomorph.apply_mem_submanifoldLocus_image_iff (Φ : M ≃ₘ⟮I, I⟯ M₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I Φ x).toLinearMap) ↔ P x L) :
    Φ x ∈ submanifoldLocus I d P₂ (Φ '' S) ↔ x ∈ submanifoldLocus I d P S := by
  have hrange (g : EuclideanSpace ℝ (Fin d) → M) (y) : P₂ ((Φ ∘ g) y)
      (mfderiv (𝓡 d) I (Φ ∘ g) y).range ↔ P (g y) (mfderiv (𝓡 d) I g y).range := by
    rw [Φ.range_mfderiv_diffeomorph_comp (by simp), Φ.mfderivToContinuousLinearEquiv_toLinearMap]
    exact hP _ _
  refine and_congr (EquivLike.injective Φ).mem_set_image ⟨?_, ?_⟩
  · rintro ⟨U, hU, hxU, f, hf, hfU, hfP⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = Φ ∘ g := ⟨Φ.symm ∘ f, funext fun y ↦ by simp⟩
    refine ⟨Φ ⁻¹' U, hU.preimage Φ.continuous, hxU, g,
      (isSmoothEmbedding_diffeomorph_comp_iff Φ).1 hf, (EquivLike.injective Φ).image_injective ?_,
      fun y ↦ (hrange g y).1 (hfP y)⟩
    rw [← range_comp, hfU, image_inter_preimage]
  · rintro ⟨U, hU, hxU, f, hf, hfU, hfP⟩
    refine ⟨Φ '' U, Φ.toHomeomorph.isOpenMap U hU, mem_image_of_mem Φ hxU, Φ ∘ f,
      (isSmoothEmbedding_diffeomorph_comp_iff Φ).2 hf, ?_, fun y ↦ (hrange f y).2 (hfP y)⟩
    rw [range_comp, hfU, image_inter (EquivLike.injective Φ)]

/-- If the differential of a diffeomorphism `Φ` matches the condition `P` with the condition `P₂`,
then the submanifold locus of `Φ '' S` for `P₂` is the image of the submanifold locus of `S` for
`P`. -/
theorem _root_.Diffeomorph.submanifoldLocus_image (Φ : M ≃ₘ⟮I, I⟯ M₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I Φ x).toLinearMap) ↔ P x L) :
    submanifoldLocus I d P₂ (Φ '' S) = Φ '' submanifoldLocus I d P S := by
  ext y
  obtain ⟨x, rfl⟩ := (EquivLike.surjective Φ) y
  rw [Φ.apply_mem_submanifoldLocus_image_iff hP, (EquivLike.injective Φ).mem_set_image]

end Transport

end TauCeti
