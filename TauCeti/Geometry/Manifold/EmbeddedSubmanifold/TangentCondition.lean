/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Embedding
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Parametrization

/-!
# Embedded submanifolds with a condition on their tangent spaces

Let `S` be a subset of a manifold `M`, let `d` be a natural number and let `P` be a condition on
the subspaces of the tangent spaces of `M`, for instance being Lagrangian for a symplectic form or
lying in a hyperplane field. The **submanifold locus** `TauCeti.submanifoldLocus I d P S` is the
set of points of `S` near which `S` is an embedded `d`-dimensional submanifold whose tangent
spaces satisfy `P`. "Near `x`" means in some open neighbourhood `U` of `x` in `M`, and
the submanifold `S ∩ U` is presented as the image of a smooth embedding of `ℝᵈ`. This says of a
subset that it is a submanifold without putting a manifold structure on it.

A set is an embedded submanifold (`TauCeti.IsEmbeddedSubmanifoldWith`) when it is equal to its
submanifold locus. Such a set need not be closed. An embedded submanifold of an open subset of `M`
is one of `M`, so for a closed set `C` the embedded submanifolds of `M ∖ C` are the
embedded submanifolds of `M` disjoint from `C`.

The regular locus `TauCeti.regularLocus I r d S` is defined by slice charts, for any class `C^r` and
any field, and has no condition on tangent spaces. In a real manifold whose model has no boundary,
the submanifold locus is contained in the `C^∞` regular locus, whatever `P` is
(`TauCeti.submanifoldLocus_subset_regularLocus`).

## Main declarations

* `TauCeti.submanifoldLocus`, `TauCeti.IsEmbeddedSubmanifoldWith`.
* `Manifold.IsSmoothEmbedding.isEmbeddedSubmanifoldWith_range`: the image of a smooth embedding of a
  `d`-manifold without boundary, whose tangent images satisfy `P`, is an embedded submanifold;
  `Manifold.IsSmoothEmbedding.isEmbeddedSubmanifoldWith_range_of_finiteDimensional` assumes that the
  ambient manifold, instead of the source, is finite-dimensional.
* `TauCeti.submanifoldLocus_subset_regularLocus`: if the model of `M` has no boundary, points of the
  locus are regular points.
* `TauCeti.submanifoldLocus_inter_of_isOpen`: the locus is local in the ambient manifold.
* `TauCeti.exists_isOpen_submanifoldLocus_eq_inter`: the locus of `S` is open in `S`.
* `TauCeti.isEmbeddedSubmanifoldWith_submanifoldLocus`: the locus is an embedded submanifold.
* `Diffeomorph.submanifoldLocus_image`, `Diffeomorph.isEmbeddedSubmanifoldWith_image_iff`: the
  locus and embedded submanifolds are transported by diffeomorphisms whose differential matches the
  conditions on tangent spaces.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {d : ℕ}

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
def IsEmbeddedSubmanifoldWith (P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop) (S : Set M) :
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
theorem isEmbeddedSubmanifoldWith_iff_subset :
    IsEmbeddedSubmanifoldWith I d P S ↔ S ⊆ submanifoldLocus I d P S :=
  Iff.rfl

/-- Every point of an embedded submanifold lies in its submanifold locus. -/
theorem IsEmbeddedSubmanifoldWith.mem_submanifoldLocus (h : IsEmbeddedSubmanifoldWith I d P S)
    (hx : x ∈ S) : x ∈ submanifoldLocus I d P S :=
  h hx

/-- A set is an embedded submanifold exactly when it is its own submanifold locus. -/
theorem isEmbeddedSubmanifoldWith_iff_eq :
    IsEmbeddedSubmanifoldWith I d P S ↔ submanifoldLocus I d P S = S :=
  ⟨submanifoldLocus_subset.antisymm, fun h ↦ h.ge⟩

/-- The submanifold locus of an embedded submanifold is the whole set. -/
theorem IsEmbeddedSubmanifoldWith.submanifoldLocus_eq (h : IsEmbeddedSubmanifoldWith I d P S) :
    submanifoldLocus I d P S = S :=
  isEmbeddedSubmanifoldWith_iff_eq.1 h

variable (I d P) in
/-- The submanifold locus of the empty set is empty. -/
@[simp]
theorem submanifoldLocus_empty : submanifoldLocus I d P (∅ : Set M) = ∅ :=
  subset_empty_iff.1 submanifoldLocus_subset

variable (I d P) in
/-- The empty set is an embedded submanifold of every dimension. -/
@[simp]
theorem isEmbeddedSubmanifoldWith_empty : IsEmbeddedSubmanifoldWith I d P (∅ : Set M) :=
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

/-- Weakening the condition on `d`-dimensional tangent spaces preserves embedded submanifolds. -/
theorem IsEmbeddedSubmanifoldWith.mono_condition (hS : IsEmbeddedSubmanifoldWith I d P S)
    (h : ∀ x (L : Submodule ℝ (TangentSpace I x)), finrank ℝ L = d → P x L → Q x L) :
    IsEmbeddedSubmanifoldWith I d Q S :=
  isEmbeddedSubmanifoldWith_iff_subset.2
    ((isEmbeddedSubmanifoldWith_iff_subset.1 hS).trans (submanifoldLocus_mono_condition h))

/-- Being an embedded submanifold depends only on the condition on `d`-dimensional tangent
spaces. -/
theorem isEmbeddedSubmanifoldWith_congr
    (h : ∀ x (L : Submodule ℝ (TangentSpace I x)), finrank ℝ L = d → (P x L ↔ Q x L)) :
    IsEmbeddedSubmanifoldWith I d P S ↔ IsEmbeddedSubmanifoldWith I d Q S := by
  rw [isEmbeddedSubmanifoldWith_iff_eq, isEmbeddedSubmanifoldWith_iff_eq, submanifoldLocus_congr h]

/-- In a manifold whose model has no boundary, points of the submanifold locus, for any condition on
the tangent spaces, are points near which the set is a `C^∞` embedded submanifold in the sense of
slice charts. -/
theorem submanifoldLocus_subset_regularLocus [I.Boundaryless] :
    submanifoldLocus I d P S ⊆ regularLocus I ∞ d S := by
  rintro x ⟨hxS, U, hU, hxU, f, hf, hfU, -⟩
  have h := hf.regularLocus_range (k := d)
    (by simp [rank_eq_card_basis (PiLp.basisFun 2 ℝ (Fin d))])
  rw [hfU, regularLocus_inter_of_isOpen hU] at h
  exact (h.superset ⟨hxS, hxU⟩).1

/-! ### Images of smooth embeddings, and locality -/

/-- If `S` agrees with the image of a smooth embedding `f` of a `d`-manifold without boundary on an
open set containing `f x`, and the tangent images of `f` satisfy `P`, then `f x` lies in the
submanifold locus of `S`. -/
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
  · have hWU : range f ∩ W ⊆ U := by
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      exact hpU (hWp.subset hz)
    rw [range_comp, ← hWp, image_preimage_eq_range_inter]
    ext z
    have hz := Set.ext_iff.1 hfU z
    have hzU := @hWU z
    simp only [mem_inter_iff] at hz hzU ⊢
    tauto
  · rw [(hpJ y).range_mfderiv_comp (by simp)]
    exact hP (p y)

/-- **The image of a smooth embedding is an embedded submanifold.** The source is a `d`-manifold
without boundary, and the tangent images of the embedding satisfy `P`. -/
theorem _root_.Manifold.IsSmoothEmbedding.isEmbeddedSubmanifoldWith_range {f : N → M}
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) (hd : finrank ℝ E' = d)
    (hP : ∀ y, P (f y) (mfderiv J I f y).range) : IsEmbeddedSubmanifoldWith I d P (range f) := by
  rintro _ ⟨x, rfl⟩
  exact hf.mem_submanifoldLocus hd hP isOpen_univ rfl (mem_univ _)

omit [FiniteDimensional ℝ E'] in
/-- **The image of a smooth embedding into a finite-dimensional manifold is an embedded
submanifold.** The source is a manifold without boundary, and the tangent images of the embedding
satisfy `P`. The model space of the source need not be assumed finite-dimensional, and its dimension
matters only when the source is nonempty. -/
theorem _root_.Manifold.IsSmoothEmbedding.isEmbeddedSubmanifoldWith_range_of_finiteDimensional
    [FiniteDimensional ℝ E] {f : N → M} (hf : Manifold.IsSmoothEmbedding J I ∞ f)
    (hd : Nonempty N → finrank ℝ E' = d) (hP : ∀ y, P (f y) (mfderiv J I f y).range) :
    IsEmbeddedSubmanifoldWith I d P (range f) := by
  obtain _ | hN := isEmpty_or_nonempty N
  · rw [range_eq_empty]
    exact isEmbeddedSubmanifoldWith_empty ..
  · have : FiniteDimensional ℝ E' :=
      hf.isImmersion.finiteDimensional_tangentSpace (Classical.arbitrary N) (by simp)
    exact hf.isEmbeddedSubmanifoldWith_range (hd hN) hP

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
  grind

/-- The submanifold locus of the intersection with an open set `U` is the part of the submanifold
locus in `U`. -/
theorem submanifoldLocus_inter_of_isOpen (hU : IsOpen U) :
    submanifoldLocus I d P (S ∩ U) = submanifoldLocus I d P S ∩ U := by
  rw [← submanifoldLocus_inter_congr hU (S := S ∩ U) (by rw [inter_assoc, inter_self])]
  exact (inter_eq_left.2 (submanifoldLocus_subset.trans inter_subset_right)).symm

/-- The intersection of an embedded submanifold with an open set is an embedded submanifold. -/
theorem IsEmbeddedSubmanifoldWith.inter_of_isOpen (h : IsEmbeddedSubmanifoldWith I d P S)
    (hU : IsOpen U) : IsEmbeddedSubmanifoldWith I d P (S ∩ U) := by
  rw [isEmbeddedSubmanifoldWith_iff_eq, submanifoldLocus_inter_of_isOpen hU, h.submanifoldLocus_eq]

/-- The preimage of a discrete set is an embedded submanifold if the map is continuous
on the preimage and each fibre is embedded with the same dimension and tangent condition.
Near each point the preimage agrees with just one fibre. -/
theorem _root_.ContinuousOn.isEmbeddedSubmanifoldWith_preimage_of_isDiscrete
    {Y : Type*} [TopologicalSpace Y]
    {f : M → Y} {s : Set Y} (hf : ContinuousOn f (f ⁻¹' s)) (hs : IsDiscrete s)
    (h : ∀ y ∈ s, IsEmbeddedSubmanifoldWith I d P (f ⁻¹' {y})) :
    IsEmbeddedSubmanifoldWith I d P (f ⁻¹' s) := by
  intro x hx
  obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hs (f x) hx
  obtain ⟨V, hV, hEq⟩ := continuousOn_iff'.mp hf U hU
  rw [← preimage_inter, he, inter_comm V] at hEq
  have hxV : x ∈ V := (hEq.subset (show x ∈ f ⁻¹' {f x} from rfl)).2
  have heq : f ⁻¹' s ∩ V = f ⁻¹' {f x} ∩ V := by
    rw [hEq, inter_assoc, inter_self]
  exact ((submanifoldLocus_inter_congr hV heq).superset
    ⟨(h (f x) hx).mem_submanifoldLocus rfl, hxV⟩).1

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
theorem isEmbeddedSubmanifoldWith_submanifoldLocus :
    IsEmbeddedSubmanifoldWith I d P (submanifoldLocus I d P S) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_submanifoldLocus_eq_inter (I := I) (d := d) (P := P) (S := S)
  rw [isEmbeddedSubmanifoldWith_iff_eq, h, submanifoldLocus_inter_of_isOpen hU, h, inter_assoc,
    inter_self]

/-- The complement in a closed set of its submanifold locus is closed. -/
theorem _root_.IsClosed.sdiff_submanifoldLocus (hS : IsClosed S) :
    IsClosed (S \ submanifoldLocus I d P S) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_submanifoldLocus_eq_inter (I := I) (d := d) (P := P) (S := S)
  rw [h, sdiff_self_inter]
  exact hS.sdiff hU

/-- **The submanifold locus is the largest submanifold part.** If `C` is closed and `S \ C` is an
embedded submanifold, then `S \ C` is contained in the submanifold locus of `S`. -/
theorem IsEmbeddedSubmanifoldWith.sdiff_subset_submanifoldLocus {C : Set M} (hC : IsClosed C)
    (h : IsEmbeddedSubmanifoldWith I d P (S \ C)) : S \ C ⊆ submanifoldLocus I d P S := by
  rw [isEmbeddedSubmanifoldWith_iff_subset, sdiff_eq,
    submanifoldLocus_inter_of_isOpen hC.isOpen_compl] at h
  exact h.trans inter_subset_left

/-- An embedded submanifold which is a member of a finite family, and which does not meet the
closures of the other members, is contained in the submanifold locus of the union of the family. -/
theorem IsEmbeddedSubmanifoldWith.subset_submanifoldLocus_iUnion {ι : Type*} [Finite ι]
    {S : ι → Set M} {i : ι}
    (h : IsEmbeddedSubmanifoldWith I d P (S i)) (hi : ∀ j ≠ i, Disjoint (closure (S j)) (S i)) :
    S i ⊆ submanifoldLocus I d P (⋃ j, S j) := by
  intro x hx
  have hU : IsOpen (⋂ j : {j // j ≠ i}, (closure (S j))ᶜ) :=
    isOpen_iInter_of_finite fun j ↦ isClosed_closure.isOpen_compl
  refine ((submanifoldLocus_inter_congr hU ?_).subset ⟨h.mem_submanifoldLocus hx,
    mem_iInter.2 fun j hxj ↦ disjoint_left.1 (hi j j.property) hxj hx⟩).1
  rw [iUnion_inter]
  refine (subset_iUnion (fun j ↦ S j ∩ _) i).antisymm (iUnion_subset fun j y hy ↦ ?_)
  by_cases hji : j = i
  · exact hji ▸ hy
  · exact absurd (subset_closure hy.1) (mem_iInter.1 hy.2 ⟨j, hji⟩)

/-! ### Transport by diffeomorphisms

The two manifolds may have different models `I` and `I₂`, related by a continuous linear equivalence
`B` with `B '' range I = range I₂`. For a single model take the identity for `B`, and for models
without boundary any continuous linear equivalence. -/

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I ∞ M]
  [IsManifold I₂ ∞ M₂] {P₂ : ∀ x : M₂, Submodule ℝ (TangentSpace I₂ x) → Prop}

/-- **Transport of the submanifold locus.** If the differential of a diffeomorphism `Φ` matches the
condition `P` with the condition `P₂`, then `Φ x` lies in the submanifold locus of `Φ '' S` for
`P₂` exactly when `x` lies in the submanifold locus of `S` for `P`. -/
theorem _root_.Diffeomorph.apply_mem_submanifoldLocus_image_iff (Φ : M ≃ₘ⟮I, I₂⟯ M₂)
    (B : E ≃L[ℝ] E₂) (hB : B '' range I = range I₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I₂ Φ x).toLinearMap) ↔ P x L) :
    Φ x ∈ submanifoldLocus I₂ d P₂ (Φ '' S) ↔ x ∈ submanifoldLocus I d P S := by
  have hrange (g : EuclideanSpace ℝ (Fin d) → M) (y) : P₂ ((Φ ∘ g) y)
      (mfderiv (𝓡 d) I₂ (Φ ∘ g) y).range ↔ P (g y) (mfderiv (𝓡 d) I g y).range := by
    rw [Φ.range_mfderiv_diffeomorph_comp (by simp), Φ.mfderivToContinuousLinearEquiv_toLinearMap]
    exact hP _ _
  refine and_congr (EquivLike.injective Φ).mem_set_image ⟨?_, ?_⟩
  · rintro ⟨U, hU, hxU, f, hf, hfU, hfP⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = Φ ∘ g := ⟨Φ.symm ∘ f, funext fun y ↦ by simp⟩
    refine ⟨Φ ⁻¹' U, hU.preimage Φ.continuous, hxU, g,
      (isSmoothEmbedding_diffeomorph_comp_iff_of_image_range_eq B hB Φ le_rfl).1 hf,
      (EquivLike.injective Φ).image_injective ?_, fun y ↦ (hrange g y).1 (hfP y)⟩
    rw [← range_comp, hfU, image_inter_preimage]
  · rintro ⟨U, hU, hxU, f, hf, hfU, hfP⟩
    refine ⟨Φ '' U, Φ.toHomeomorph.isOpenMap U hU, mem_image_of_mem Φ hxU, Φ ∘ f,
      (isSmoothEmbedding_diffeomorph_comp_iff_of_image_range_eq B hB Φ le_rfl).2 hf, ?_,
      fun y ↦ (hrange f y).2 (hfP y)⟩
    rw [range_comp, hfU, image_inter (EquivLike.injective Φ)]

/-- If the differential of a diffeomorphism `Φ` matches the condition `P` with the condition `P₂`,
then the submanifold locus of `Φ '' S` for `P₂` is the image of the submanifold locus of `S` for
`P`. -/
theorem _root_.Diffeomorph.submanifoldLocus_image (Φ : M ≃ₘ⟮I, I₂⟯ M₂)
    (B : E ≃L[ℝ] E₂) (hB : B '' range I = range I₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I₂ Φ x).toLinearMap) ↔ P x L) :
    submanifoldLocus I₂ d P₂ (Φ '' S) = Φ '' submanifoldLocus I d P S := by
  ext y
  obtain ⟨x, rfl⟩ := (EquivLike.surjective Φ) y
  rw [Φ.apply_mem_submanifoldLocus_image_iff B hB hP, (EquivLike.injective Φ).mem_set_image]

/-- If the differential of a diffeomorphism `Φ` matches the condition `P` with the condition `P₂`,
then `Φ '' S` is an embedded submanifold for `P₂` exactly when `S` is one for `P`. -/
theorem _root_.Diffeomorph.isEmbeddedSubmanifoldWith_image_iff (Φ : M ≃ₘ⟮I, I₂⟯ M₂)
    (B : E ≃L[ℝ] E₂) (hB : B '' range I = range I₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I₂ Φ x).toLinearMap) ↔ P x L) :
    IsEmbeddedSubmanifoldWith I₂ d P₂ (Φ '' S) ↔ IsEmbeddedSubmanifoldWith I d P S := by
  rw [isEmbeddedSubmanifoldWith_iff_eq, isEmbeddedSubmanifoldWith_iff_eq,
    Φ.submanifoldLocus_image B hB hP, (EquivLike.injective Φ).image_injective.eq_iff]

end Transport

end TauCeti
