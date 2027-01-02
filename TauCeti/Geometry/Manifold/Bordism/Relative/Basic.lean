/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Basic
public import TauCeti.Geometry.Manifold.ModelTransport.HalfSpace
public import TauCeti.Geometry.Manifold.ModelWithCorners.Bordered
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Sum

/-!
# Relative cycles and relative bordisms

Let `A` be a subset of a space `X`. A relative cycle (`TauCeti.RelBordismCycle`) is a compact smooth
Hausdorff `n`-manifold `M` with boundary and a continuous map `M → X` which sends `∂M` into `A`.

A relative bordism from `s` to `t` (`TauCeti.RelBordism`) is, as in Conner and Floyd, a compact
smooth manifold `W` with smooth boundary, a continuous map `W → X`, and a smooth embedding of
`s.M ⊕ t.M` in the closed manifold `∂W`, of codimension zero and compatible with the maps to `X`,
such that the rest of `∂W` goes to `A`. The rest of `∂W`, together with the boundaries of the two
cycles, is the *free face* (`TauCeti.RelBordism.freeFace`). It meets the two cycles exactly in their
boundaries. In this formulation `W` has no corners: the angle between the cycles and the free face
is rounded. So the definition makes sense for any subset `A`, and uses no manifolds with corners.

Cycles have the model `TauCeti.borderedModel n`, which is the half-space for `n > 0` and `ℝ⁰` for
`n = 0`, where the boundary is empty. A closed manifold over `X` (`TauCeti.BordismCycle`) is made a
relative cycle by reading its charts in the half-space (`TauCeti.RelBordismCycle.ofBordismCycle`).

This file has the operations which need no collars. That relative bordisms exist from a cycle to
itself, and that they compose, is not proved here.

## Main definitions

* `TauCeti.RelBordismCycle n X A`, with `empty`, `sum`, `map`, `ofBordismCycle`, and
  `RelBordismCycle.boundary`, the boundary as a closed manifold over `A`. The last two are
  compatible with disjoint unions, by `RelBordismCycle.ofBordismCycleSumDiffeomorph` and
  `RelBordismCycle.boundarySumDiffeomorph`.
* `TauCeti.RelBordism s t`, with `congr`, `symm`, `toEmpty`, `sum`, `map` and `freeFace`.
* `TauCeti.RelBordism.absorbRight`: an end which goes to `A` becomes part of the free face.
* `TauCeti.RelBordism.ofBordism`: a bordism of closed manifolds is a relative bordism.

## Main results

* `TauCeti.RelBordism.mapsTo_freeFace`: the free face goes to `A`.
* `TauCeti.RelBordism.incl_mem_freeFace_iff`,
  `TauCeti.RelBordism.freeFace_inter_range_incl`: the free face meets the two cycles in their
  boundaries.
* `TauCeti.RelBordism.freeFace_eq_empty`: for `A = ∅` there is no free face.
* `TauCeti.RelBordism.freeFace_absorbRight`, `TauCeti.RelBordism.freeFace_sum`: the free face after
  absorbing an end, and that of a disjoint union.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  §4, pp. 10–11, for oriented relative bordism and §8, p. 18, for the unoriented version.
-/

public section

noncomputable section

open Function Manifold Set Topology
open scoped ContDiff

universe u v w

namespace TauCeti

/-- A cycle for the `n`-th unoriented bordism group of the pair `(X, A)`: a compact smooth Hausdorff
`n`-manifold with boundary and a continuous map to `X` which sends the boundary into `A`. The empty
manifold is allowed. -/
structure RelBordismCycle (n : ℕ) (X : Type v) [TopologicalSpace X] (A : Set X) where
  /-- The manifold with boundary. -/
  M : Type u
  [topologicalSpace : TopologicalSpace M]
  [chartedSpace : ChartedSpace (BorderedModelSpace n) M]
  [isManifold : IsManifold (borderedModel n) ∞ M]
  [compactSpace : CompactSpace M]
  [t2Space : T2Space M]
  /-- The map to `X`. -/
  f : C(M, X)
  mapsTo_boundary : MapsTo f ((borderedModel n).boundary M) A

namespace RelBordismCycle

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y}

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space

/-- In positive dimension, a relative cycle has charts in the half-space. -/
instance (s : RelBordismCycle.{u} (n + 1) X A) : ChartedSpace (EuclideanHalfSpace (n + 1)) s.M :=
  s.chartedSpace

instance (s : RelBordismCycle.{u} (n + 1) X A) : IsManifold (𝓡∂ (n + 1)) ∞ s.M := s.isManifold

/-- In dimension zero, a relative cycle has charts in `ℝ⁰`. -/
instance (s : RelBordismCycle.{u} 0 X A) : ChartedSpace (EuclideanSpace ℝ (Fin 0)) s.M :=
  s.chartedSpace

instance (s : RelBordismCycle.{u} 0 X A) : IsManifold (𝓡 0) ∞ s.M := s.isManifold

variable (n A) in
/-- The empty relative cycle. -/
@[expose] def empty : RelBordismCycle.{u} n X A :=
  letI := ChartedSpace.empty (BorderedModelSpace n) PEmpty.{u + 1}
  { M := PEmpty
    f := ⟨isEmptyElim, continuous_of_const fun x ↦ x.elim⟩
    mapsTo_boundary := fun x ↦ x.elim }

instance : IsEmpty (empty.{u} n A).M := inferInstanceAs (IsEmpty PEmpty)

/-- The disjoint union of two relative cycles. -/
@[expose] def sum (s t : RelBordismCycle.{u} n X A) : RelBordismCycle.{u} n X A where
  M := s.M ⊕ t.M
  f := ⟨Sum.elim s.f t.f, s.f.continuous.sumElim t.f.continuous⟩
  mapsTo_boundary := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [s.mapsTo_boundary hx, t.mapsTo_boundary hx]

@[simp] theorem coe_sum_f (s t : RelBordismCycle.{u} n X A) : ⇑(s.sum t).f = Sum.elim s.f t.f := rfl

/-- The image of a relative cycle under a map of pairs. -/
@[expose] def map (g : C(X, Y)) (hg : MapsTo g A B) (s : RelBordismCycle.{u} n X A) :
    RelBordismCycle.{u} n Y B where
  M := s.M
  f := g.comp s.f
  mapsTo_boundary := hg.comp s.mapsTo_boundary

@[simp] theorem map_f (g : C(X, Y)) (hg : MapsTo g A B) (s : RelBordismCycle.{u} n X A) :
    (s.map g hg).f = g.comp s.f := rfl

@[simp] theorem map_id (s : RelBordismCycle.{u} n X A) : s.map (.id X) (mapsTo_id A) = s := rfl

theorem map_comp {Z : Type*} [TopologicalSpace Z] {C : Set Z} (h : C(Y, Z)) (hh : MapsTo h B C)
    (g : C(X, Y)) (hg : MapsTo g A B) (s : RelBordismCycle.{u} n X A) :
    s.map (h.comp g) (hh.comp hg) = (s.map g hg).map h hh := rfl

@[simp] theorem map_sum (g : C(X, Y)) (hg : MapsTo g A B) (s t : RelBordismCycle.{u} n X A) :
    (s.sum t).map g hg = (s.map g hg).sum (t.map g hg) := by
  have h : g.comp (s.sum t).f = ((s.map g hg).sum (t.map g hg)).f :=
    ContinuousMap.ext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  simp only [map, sum] at h ⊢
  congr

@[simp] theorem map_empty (g : C(X, Y)) (hg : MapsTo g A B) :
    (empty.{u} n A).map g hg = empty n B := by
  simp only [map, empty]
  congr 1
  exact ContinuousMap.ext fun x : PEmpty ↦ x.elim

/-! ### Closed manifolds as relative cycles -/

/-- A closed manifold over `X`, as a relative cycle. For `n > 0` its charts are read in the
half-space, as in `TauCeti.HalfSpaceModel`. -/
def ofBordismCycle (A : Set X) : {n : ℕ} → BordismCycle.{u} n X → RelBordismCycle.{u} n X A
  | 0, s =>
    { M := s.M
      f := ⟨s.f, s.hf⟩
      mapsTo_boundary := by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
        exact mapsTo_empty _ _ }
  | n + 1, s =>
    { M := HalfSpaceModel n s.M
      f := .comp ⟨s.f, s.hf⟩ ⟨(HalfSpaceModel.homeomorph n s.M).symm, Homeomorph.continuous _⟩
      mapsTo_boundary := by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
        exact mapsTo_empty _ _ }

/-- A closed manifold is diffeomorphic to itself as a relative cycle, by the identity. -/
def ofBordismCycleDiffeomorph (A : Set X) : {n : ℕ} → (s : BordismCycle.{u} n X) →
    (ofBordismCycle A s).M ≃ₘ^∞⟮borderedModel n, 𝓡 n⟯ s.M
  | 0, s => .refl (𝓡 0) s.M ∞
  | n + 1, s => (HalfSpaceModel.diffeomorph n s.M ∞).symm

@[simp] theorem ofBordismCycle_f_apply (A : Set X) (s : BordismCycle.{u} n X)
    (x : (ofBordismCycle A s).M) :
    (ofBordismCycle A s).f x = s.f (ofBordismCycleDiffeomorph A s x) :=
  match n, s with
  | 0, _ => rfl
  | _ + 1, s => congrArg s.f (congrFun (HalfSpaceModel.coe_diffeomorph_symm (M := s.M)) x).symm

/-- A closed manifold has no boundary as a relative cycle. -/
instance (A : Set X) (s : BordismCycle.{u} n X) :
    BoundarylessManifold (borderedModel n) (ofBordismCycle A s).M :=
  match n, s with
  | 0, _ => inferInstanceAs (BoundarylessManifold (𝓡 0) _)
  | n + 1, s => inferInstanceAs (BoundarylessManifold (𝓡∂ (n + 1)) (HalfSpaceModel n s.M))

instance (A : Set X) (s : BordismCycle.{u} (n + 1) X) :
    BoundarylessManifold (𝓡∂ (n + 1)) (ofBordismCycle A s).M :=
  inferInstanceAs (BoundarylessManifold (𝓡∂ (n + 1)) (HalfSpaceModel n s.M))

instance (A : Set X) : IsEmpty (ofBordismCycle A (.empty.{u} n X)).M :=
  (ofBordismCycleDiffeomorph A _).toEquiv.isEmpty

/-- A disjoint union of closed manifolds, as a relative cycle, is the disjoint union of the two
relative cycles. -/
def ofBordismCycleSumDiffeomorph (A : Set X) (s t : BordismCycle.{u} n X) :
    (ofBordismCycle A (s.sum t)).M ≃ₘ^∞⟮borderedModel n, borderedModel n⟯
      ((ofBordismCycle A s).sum (ofBordismCycle A t)).M :=
  -- Mathlib's `Diffeomorph.sumCongr` is for manifolds with the same model space.
  let e : (s.M ⊕ t.M) ≃ₘ^∞⟮𝓡 n, borderedModel n⟯
      ((ofBordismCycle A s).M ⊕ (ofBordismCycle A t).M) :=
    { toEquiv := Equiv.sumCongr (ofBordismCycleDiffeomorph A s).symm.toEquiv
        (ofBordismCycleDiffeomorph A t).symm.toEquiv
      contMDiff_toFun := (ofBordismCycleDiffeomorph A s).symm.contMDiff.sumMap
        (ofBordismCycleDiffeomorph A t).symm.contMDiff
      contMDiff_invFun := (ofBordismCycleDiffeomorph A s).contMDiff.sumMap
        (ofBordismCycleDiffeomorph A t).contMDiff }
  (ofBordismCycleDiffeomorph A (s.sum t)).trans e

/-- The inverse of `ofBordismCycleSumDiffeomorph`, written with the comparisons of the summands. -/
private theorem ofBordismCycleSumDiffeomorph_symm_apply (A : Set X) (s t : BordismCycle.{u} n X)
    (z : (ofBordismCycle A s).M ⊕ (ofBordismCycle A t).M) :
    (ofBordismCycleSumDiffeomorph A s t).symm z =
      (ofBordismCycleDiffeomorph A (s.sum t)).symm
        (Sum.map (ofBordismCycleDiffeomorph A s) (ofBordismCycleDiffeomorph A t) z) :=
  -- This holds by the definition of `ofBordismCycleSumDiffeomorph` as a composite, since the
  -- inverse of `Equiv.sumCongr` is the map `Sum.map` of the inverses.
  rfl

@[simp] theorem ofBordismCycleDiffeomorph_sum_symm_inl (A : Set X) (s t : BordismCycle.{u} n X)
    (x : (ofBordismCycle A s).M) :
    ofBordismCycleDiffeomorph A (s.sum t) ((ofBordismCycleSumDiffeomorph A s t).symm (.inl x)) =
      .inl (ofBordismCycleDiffeomorph A s x) := by
  rw [ofBordismCycleSumDiffeomorph_symm_apply, Sum.map_inl]
  -- The point `.inl _` of `s.M ⊕ t.M` is one of `(s.sum t).M` by the definition of `s.sum t`.
  exact (ofBordismCycleDiffeomorph A (s.sum t)).apply_symm_apply _

@[simp] theorem ofBordismCycleDiffeomorph_sum_symm_inr (A : Set X) (s t : BordismCycle.{u} n X)
    (y : (ofBordismCycle A t).M) :
    ofBordismCycleDiffeomorph A (s.sum t) ((ofBordismCycleSumDiffeomorph A s t).symm (.inr y)) =
      .inr (ofBordismCycleDiffeomorph A t y) := by
  rw [ofBordismCycleSumDiffeomorph_symm_apply, Sum.map_inr]
  exact (ofBordismCycleDiffeomorph A (s.sum t)).apply_symm_apply _

/-- The comparison of the disjoint unions is compatible with the maps to `X`. -/
theorem sum_f_ofBordismCycleSumDiffeomorph (A : Set X) (s t : BordismCycle.{u} n X)
    (z : (ofBordismCycle A (s.sum t)).M) :
    ((ofBordismCycle A s).sum (ofBordismCycle A t)).f (ofBordismCycleSumDiffeomorph A s t z) =
      (ofBordismCycle A (s.sum t)).f z := by
  obtain ⟨z, rfl⟩ := EquivLike.surjective (ofBordismCycleSumDiffeomorph A s t).symm z
  refine (congrArg _ ((ofBordismCycleSumDiffeomorph A s t).apply_symm_apply z)).trans ?_
  obtain x | y := z
  · rw [ofBordismCycle_f_apply, ofBordismCycleDiffeomorph_sum_symm_inl, coe_sum_f,
      BordismCycle.sum_f, Sum.elim_inl, Sum.elim_inl, ofBordismCycle_f_apply]
  · rw [ofBordismCycle_f_apply, ofBordismCycleDiffeomorph_sum_symm_inr, coe_sum_f,
      BordismCycle.sum_f, Sum.elim_inr, Sum.elim_inr, ofBordismCycle_f_apply]

/-- The identity of a closed manifold, read as a relative cycle, is a smooth embedding. -/
theorem isSmoothEmbedding_ofBordismCycleDiffeomorph (A : Set X) : ∀ {n : ℕ}
    (s : BordismCycle.{u} n X),
    IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ (ofBordismCycleDiffeomorph A s)
  | 0, _ => IsSmoothEmbedding.id
  | _ + 1, s => (ofBordismCycleDiffeomorph A s).isSmoothEmbedding_of_boundarylessManifold (by simp)

@[simp] theorem map_ofBordismCycle (g : C(X, Y)) (hg : MapsTo g A B) (s : BordismCycle.{u} n X) :
    (ofBordismCycle A s).map g hg = ofBordismCycle B (s.map g) :=
  match n, s with
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-! ### The boundary of a relative cycle -/

/-- The boundary of a relative cycle, a closed manifold over `A`. -/
@[expose] def boundary (s : RelBordismCycle.{u} (n + 1) X A) : BordismCycle.{u} n A :=
  haveI := isManifold_boundary (n := n) (k := ∞) s.M
  { M := ↥((𝓡∂ (n + 1)).boundary s.M)
    f := fun x ↦ ⟨s.f x, s.mapsTo_boundary x.property⟩
    hf := (s.f.continuous.comp continuous_subtypeVal).subtype_mk _
    t2Space := inferInstance }

@[simp] theorem coe_boundary_f (s : RelBordismCycle.{u} (n + 1) X A)
    (x : ↥((𝓡∂ (n + 1)).boundary s.M)) : (s.boundary.f x : X) = s.f x := rfl

/-- The boundary of the image under a map of pairs is the image of the boundary. -/
@[simp] theorem boundary_map (g : C(X, Y)) (hg : MapsTo g A B)
    (s : RelBordismCycle.{u} (n + 1) X A) :
    (s.map g hg).boundary =
      s.boundary.map ⟨hg.restrict g A B, g.continuous.restrict hg⟩ := rfl

instance (A : Set X) (s : BordismCycle.{u} (n + 1) X) : IsEmpty (ofBordismCycle A s).boundary.M :=
  inferInstanceAs (IsEmpty ((𝓡∂ (n + 1)).boundary (ofBordismCycle A s).M))

instance : IsEmpty (empty.{u} (n + 1) A).boundary.M :=
  Subtype.isEmpty_of_false fun x : (empty.{u} (n + 1) A).M ↦ isEmptyElim x

/-- The boundary of a disjoint union is the disjoint union of the boundaries. -/
def boundarySumDiffeomorph (s t : RelBordismCycle.{u} (n + 1) X A) :
    (s.boundary.sum t.boundary).M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (s.sum t).boundary.M :=
  TauCeti.boundarySumDiffeomorph (n := n) (k := ∞) s.M t.M

@[simp] theorem val_boundarySumDiffeomorph_inl (s t : RelBordismCycle.{u} (n + 1) X A)
    (x : s.boundary.M) : (boundarySumDiffeomorph s t (.inl x)).val = .inl x.val :=
  coe_boundarySumDiffeomorph_inl _

@[simp] theorem val_boundarySumDiffeomorph_inr (s t : RelBordismCycle.{u} (n + 1) X A)
    (y : t.boundary.M) : (boundarySumDiffeomorph s t (.inr y)).val = .inr y.val :=
  coe_boundarySumDiffeomorph_inr _

/-- The comparison of the boundary of a disjoint union with the disjoint union of the boundaries is
compatible with the maps to `A`. -/
@[simp] theorem boundary_f_boundarySumDiffeomorph (s t : RelBordismCycle.{u} (n + 1) X A)
    (z : (s.boundary.sum t.boundary).M) :
    (s.sum t).boundary.f (boundarySumDiffeomorph s t z) = (s.boundary.sum t.boundary).f z := by
  obtain x | y := z
  · exact Subtype.ext (congrArg (s.sum t).f (val_boundarySumDiffeomorph_inl s t x))
  · exact Subtype.ext (congrArg (s.sum t).f (val_boundarySumDiffeomorph_inr s t y))

end RelBordismCycle

/-- A **relative unoriented bordism** between two relative cycles for `(X, A)`: a compact smooth
Hausdorff manifold `W` with (smooth) boundary, a continuous map `W → X`, and a smooth embedding of
the two cycles, of codimension zero, in the boundary of `W`, compatible with the maps to `X`, such
that the points of `∂W` outside the two cycles go to `A`. -/
structure RelBordism {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
    (s t : RelBordismCycle.{u} n X A) where
  /-- The manifold with boundary. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [isManifold : IsManifold (𝓡∂ (n + 1)) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  /-- The map to `X`. -/
  F : C(W, X)
  /-- The embedding of the two cycles in the boundary. -/
  incl : s.M ⊕ t.M → ↥((𝓡∂ (n + 1)).boundary W)
  isSmoothEmbedding_incl : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ incl
  F_inl (x : s.M) : F (incl (.inl x)) = s.f x
  F_inr (y : t.M) : F (incl (.inr y)) = t.f y
  F_mem (z : ↥((𝓡∂ (n + 1)).boundary W)) (hz : z ∉ range incl) : F z ∈ A

namespace RelBordism

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space

attribute [simp] F_inl F_inr

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y} {s t s' t' : RelBordismCycle.{u} n X A}

/-- The map of a relative bordism, on the two cycles together. -/
theorem F_incl (b : RelBordism s t) (z : s.M ⊕ t.M) : b.F (b.incl z) = (s.sum t).f z :=
  z.rec b.F_inl b.F_inr

/-- The first end of a relative bordism is a codimension zero submanifold of the boundary. -/
theorem isSmoothEmbedding_incl_inl (b : RelBordism s t) :
    IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ (b.incl ∘ Sum.inl) :=
  isSmoothEmbedding_comp_isLocalDiffeomorph isLocalDiffeomorph_sumInl .inl b.isSmoothEmbedding_incl

/-- The second end of a relative bordism is a codimension zero submanifold of the boundary. -/
theorem isSmoothEmbedding_incl_inr (b : RelBordism s t) :
    IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ (b.incl ∘ Sum.inr) :=
  isSmoothEmbedding_comp_isLocalDiffeomorph isLocalDiffeomorph_sumInr .inr b.isSmoothEmbedding_incl

/-! ### The free face -/

/-- The free face of a relative bordism: the part of the boundary outside the interiors of the two
cycles. -/
def freeFace (b : RelBordism s t) : Set ↥((𝓡∂ (n + 1)).boundary b.W) :=
  (b.incl '' (borderedModel n).interior (s.M ⊕ t.M))ᶜ

/-- The free face is the complement of the image of the interiors of the two cycles. -/
theorem freeFace_def (b : RelBordism s t) :
    b.freeFace = (b.incl '' (borderedModel n).interior (s.M ⊕ t.M))ᶜ := (rfl)

theorem mem_freeFace_iff (b : RelBordism s t) {z : ↥((𝓡∂ (n + 1)).boundary b.W)} :
    z ∈ b.freeFace ↔ ∀ x ∈ (borderedModel n).interior (s.M ⊕ t.M), b.incl x ≠ z := by
  simp [freeFace]

/-- A point of the two cycles lies in the free face iff it is a boundary point of them. -/
@[simp] theorem incl_mem_freeFace_iff (b : RelBordism s t) {x : s.M ⊕ t.M} :
    b.incl x ∈ b.freeFace ↔ x ∈ (borderedModel n).boundary (s.M ⊕ t.M) := by
  rw [freeFace_def, mem_compl_iff, b.isSmoothEmbedding_incl.isEmbedding.injective.mem_set_image,
    ← mem_compl_iff, ModelWithCorners.compl_interior]

/-- The points of `∂W` outside the two cycles lie in the free face. -/
theorem mem_freeFace_of_notMem_range (b : RelBordism s t) {z : ↥((𝓡∂ (n + 1)).boundary b.W)}
    (hz : z ∉ range b.incl) : z ∈ b.freeFace :=
  b.mem_freeFace_iff.2 fun x _ hx ↦ hz ⟨x, hx⟩

/-- A point lies in the free face iff it is not an interior point of one of the two cycles. -/
private theorem mem_freeFace_iff_forall_inl_inr (b : RelBordism s t)
    {z : ↥((𝓡∂ (n + 1)).boundary b.W)} :
    z ∈ b.freeFace ↔ (∀ x ∈ (borderedModel n).interior s.M, b.incl (.inl x) ≠ z) ∧
      ∀ y ∈ (borderedModel n).interior t.M, b.incl (.inr y) ≠ z := by
  rw [mem_freeFace_iff, ModelWithCorners.interior_disjointUnion]
  refine ⟨fun h ↦ ⟨fun x hx ↦ h _ (.inl ⟨x, hx, rfl⟩), fun y hy ↦ h _ (.inr ⟨y, hy, rfl⟩)⟩, ?_⟩
  rintro ⟨h, h'⟩ _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  exacts [h x hx, h' y hy]

/-- The free face goes to `A`. -/
theorem mapsTo_freeFace (b : RelBordism s t) :
    MapsTo (fun z : ↥((𝓡∂ (n + 1)).boundary b.W) ↦ b.F z) b.freeFace A := by
  intro z hz
  by_cases h : z ∈ range b.incl
  · obtain ⟨x, rfl⟩ := h
    exact mem_of_eq_of_mem (b.F_incl x)
      ((s.sum t).mapsTo_boundary (b.incl_mem_freeFace_iff.1 hz))
  · exact b.F_mem z h

/-- The free face meets the two cycles exactly in their boundaries. -/
theorem freeFace_inter_range_incl (b : RelBordism s t) :
    b.freeFace ∩ range b.incl = b.incl '' (borderedModel n).boundary (s.M ⊕ t.M) := by
  rw [freeFace, ← ModelWithCorners.compl_interior (I := borderedModel n) (M := s.M ⊕ t.M),
    image_compl_eq_range_sdiff_image b.isSmoothEmbedding_incl.isEmbedding.injective, inter_comm,
    sdiff_eq]

/-- A relative bordism for the pair `(X, ∅)` has no free face. -/
@[simp] theorem freeFace_eq_empty {s t : RelBordismCycle.{u} n X ∅} (b : RelBordism s t) :
    b.freeFace = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ b.mapsTo_freeFace hz

/-! ### Operations -/

/-- A relative bordism read between other cycles, along a diffeomorphism of the ends over `X`. -/
@[expose] def congr (b : RelBordism s t)
    (e : (s'.M ⊕ t'.M) ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ (s.M ⊕ t.M))
    (he : ∀ z, (s.sum t).f (e z) = (s'.sum t').f z) : RelBordism s' t' where
  W := b.W
  F := b.F
  incl := b.incl ∘ e
  isSmoothEmbedding_incl := by
    exact isSmoothEmbedding_comp_diffeomorph e b.isSmoothEmbedding_incl
  F_inl x := (b.F_incl _).trans (he (.inl x))
  F_inr y := (b.F_incl _).trans (he (.inr y))
  F_mem z hz := b.F_mem z (by rwa [EquivLike.range_comp] at hz)

@[simp] theorem congr_F (b : RelBordism s t)
    (e : (s'.M ⊕ t'.M) ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ (s.M ⊕ t.M))
    (he : ∀ z, (s.sum t).f (e z) = (s'.sum t').f z) : (b.congr e he).F = b.F := rfl

@[simp] theorem congr_incl (b : RelBordism s t)
    (e : (s'.M ⊕ t'.M) ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ (s.M ⊕ t.M))
    (he : ∀ z, (s.sum t).f (e z) = (s'.sum t').f z) : (b.congr e he).incl = b.incl ∘ e := rfl

/-- Reading a relative bordism between other cycles does not change the free face. -/
@[simp] theorem freeFace_congr (b : RelBordism s t)
    (e : (s'.M ⊕ t'.M) ≃ₘ^∞⟮borderedModel n, borderedModel n⟯ (s.M ⊕ t.M))
    (he : ∀ z, (s.sum t).f (e z) = (s'.sum t').f z) : (b.congr e he).freeFace = b.freeFace := by
  refine (freeFace_def _).trans (Eq.trans (congrArg compl ?_) b.freeFace_def.symm)
  -- `(b.congr e he).W` is `b.W` by definition; `rw` does not see it in the type of the sets.
  exact (congrArg (· '' _) (congr_incl b e he)).trans <|
    (image_comp b.incl e _).trans (congrArg (image b.incl) (e.image_interior (by simp)))

/-- A relative bordism read backwards. -/
@[expose] def symm (b : RelBordism s t) : RelBordism t s :=
  b.congr (.sumComm _ _ _ _) (by rintro (_ | _) <;> rfl)

@[simp] theorem symm_F (b : RelBordism s t) : b.symm.F = b.F := rfl

@[simp] theorem symm_incl_inl (b : RelBordism s t) (y : t.M) :
    b.symm.incl (.inl y) = b.incl (.inr y) := rfl

@[simp] theorem symm_incl_inr (b : RelBordism s t) (x : s.M) :
    b.symm.incl (.inr x) = b.incl (.inl x) := rfl

@[simp] theorem freeFace_symm (b : RelBordism s t) : b.symm.freeFace = b.freeFace :=
  b.freeFace_congr _ _

@[simp] theorem symm_symm (b : RelBordism s t) : b.symm.symm = b := by
  have h : b.symm.symm.incl = b.incl := funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  cases b
  simp only [symm, congr] at h ⊢
  congr 1

/-- A relative bordism read as a null-bordism of the disjoint union of its ends. -/
@[expose] def toEmpty (b : RelBordism s t) : RelBordism (s.sum t) (.empty n A) :=
  b.congr (s' := s.sum t) (.sumEmpty (borderedModel n) (s.M ⊕ t.M) ∞)
    (by rintro (_ | x); exacts [rfl, isEmptyElim x])

@[simp] theorem toEmpty_F (b : RelBordism s t) : b.toEmpty.F = b.F := rfl

@[simp] theorem toEmpty_incl_inl (b : RelBordism s t) (x : s.M ⊕ t.M) :
    b.toEmpty.incl (.inl x) = b.incl x := rfl

@[simp] theorem freeFace_toEmpty (b : RelBordism s t) : b.toEmpty.freeFace = b.freeFace :=
  b.freeFace_congr _ _

/-- If the second end of a relative bordism goes to `A`, it can be regarded as a part of the free
face. So for `A = X` a relative bordism from `s` to itself gives a null-bordism of `s`. -/
@[expose] def absorbRight (b : RelBordism s t) (ht : ∀ y, t.f y ∈ A) :
    RelBordism s (.empty n A) where
  W := b.W
  F := b.F
  incl := (b.incl ∘ Sum.inl) ∘
    Diffeomorph.sumEmpty (borderedModel n) s.M (M' := (RelBordismCycle.empty n A).M) ∞
  isSmoothEmbedding_incl := by
    exact isSmoothEmbedding_comp_diffeomorph _ b.isSmoothEmbedding_incl_inl
  F_inl := b.F_inl
  F_inr := isEmptyElim
  F_mem z hz := by
    by_cases h : z ∈ range b.incl
    · obtain ⟨x | y, rfl⟩ := h
      · exact (hz ⟨.inl x, rfl⟩).elim
      · exact (b.F_inr y).symm ▸ ht y
    · exact b.F_mem z h

@[simp] theorem absorbRight_F (b : RelBordism s t) (ht : ∀ y, t.f y ∈ A) :
    (b.absorbRight ht).F = b.F := rfl

@[simp] theorem absorbRight_incl_inl (b : RelBordism s t) (ht : ∀ y, t.f y ∈ A) (x : s.M) :
    (b.absorbRight ht).incl (.inl x) = b.incl (.inl x) := rfl

/-- After absorbing the second end, the embedding of the cycles is the old one on the first end. -/
theorem absorbRight_incl (b : RelBordism s t) (ht : ∀ y, t.f y ∈ A) :
    (b.absorbRight ht).incl = (b.incl ∘ Sum.inl) ∘
      Diffeomorph.sumEmpty (borderedModel n) s.M (M' := (RelBordismCycle.empty n A).M) ∞ := rfl

/-- Absorbing the second end of a relative bordism adds it to the free face. -/
@[simp] theorem freeFace_absorbRight (b : RelBordism s t) (ht : ∀ y, t.f y ∈ A) :
    (b.absorbRight ht).freeFace = b.freeFace ∪ range (b.incl ∘ Sum.inr) := by
  -- `b.absorbRight ht` has the manifold of `b` by definition, so `z` is a point of both boundaries.
  ext (z : ↥((𝓡∂ (n + 1)).boundary b.W))
  refine (b.absorbRight ht).mem_freeFace_iff_forall_inl_inr.trans ?_
  simp only [absorbRight_incl_inl]
  constructor
  · rintro ⟨h, -⟩
    by_cases hz : z ∈ range (b.incl ∘ Sum.inr)
    · exact .inr hz
    · exact .inl (b.mem_freeFace_iff_forall_inl_inr.2 ⟨h, fun y _ hy ↦ hz ⟨y, hy⟩⟩)
  · rintro (hz | ⟨y, rfl⟩)
    · exact ⟨(b.mem_freeFace_iff_forall_inl_inr.1 hz).1, fun y ↦ isEmptyElim y⟩
    · exact ⟨fun x _ hxy ↦
        Sum.inl_ne_inr (b.isSmoothEmbedding_incl.isEmbedding.injective hxy), fun y ↦ isEmptyElim y⟩

/-- The image of a relative bordism under a map of pairs. -/
@[expose] def map (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    RelBordism (s.map g hg) (t.map g hg) where
  W := b.W
  F := g.comp b.F
  incl := b.incl
  isSmoothEmbedding_incl := b.isSmoothEmbedding_incl
  F_inl x := congrArg g (b.F_inl x)
  F_inr y := congrArg g (b.F_inr y)
  F_mem z hz := hg (b.F_mem z hz)

@[simp] theorem map_F (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    (b.map g hg).F = g.comp b.F := rfl

@[simp] theorem map_incl (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    (b.map g hg).incl = b.incl := rfl

@[simp] theorem freeFace_map (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    (b.map g hg).freeFace = b.freeFace := (rfl)

@[simp] theorem map_symm (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    (b.map g hg).symm = b.symm.map g hg := rfl

@[simp] theorem map_id (b : RelBordism s t) : b.map (.id X) (mapsTo_id A) = b := rfl

theorem map_comp {Z : Type*} [TopologicalSpace Z] {C : Set Z} (h : C(Y, Z)) (hh : MapsTo h B C)
    (g : C(X, Y)) (hg : MapsTo g A B) (b : RelBordism s t) :
    b.map (h.comp g) (hh.comp hg) = (b.map g hg).map h hh := rfl

omit [TopologicalSpace X] in
/-- The map `Sum.elim F F'` on the boundary of a disjoint union `W ⊕ W'`, read on `∂W ⊕ ∂W'`. -/
private theorem sumElim_coe_boundarySumDiffeomorph {W W' : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (n + 1)) W']
    [IsManifold (𝓡∂ (n + 1)) ∞ W'] (F : W → X) (F' : W' → X)
    (z : ↥((𝓡∂ (n + 1)).boundary W) ⊕ ↥((𝓡∂ (n + 1)).boundary W')) :
    Sum.elim F F' (boundarySumDiffeomorph (n := n) (k := ∞) W W' z).val =
      Sum.elim (fun z ↦ F z.val) (fun z ↦ F' z.val) z := by
  obtain z | z := z
  · rw [coe_boundarySumDiffeomorph_inl, Sum.elim_inl, Sum.elim_inl]
  · rw [coe_boundarySumDiffeomorph_inr, Sum.elim_inr, Sum.elim_inr]

/-- The disjoint union of two relative bordisms. -/
@[expose] def sum (b : RelBordism s t) (b' : RelBordism s' t') :
    RelBordism (s.sum s') (t.sum t') where
  W := b.W ⊕ b'.W
  F := ⟨Sum.elim b.F b'.F, b.F.continuous.sumElim b'.F.continuous⟩
  incl := boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W ∘
    Sum.map b.incl b'.incl ∘ Equiv.sumSumSumComm s.M s'.M t.M t'.M
  isSmoothEmbedding_incl := by
    have := isManifold_boundary (n := n) (k := ∞) b.W
    have := isManifold_boundary (n := n) (k := ∞) b'.W
    have := isManifold_boundary (n := n) (k := ∞) (b.W ⊕ b'.W)
    have h := isSmoothEmbedding_comp_diffeomorph
      (Diffeomorph.sumSumSumComm (borderedModel n) ∞ s.M s'.M t.M t'.M)
      (b.isSmoothEmbedding_incl.sumMap b'.isSmoothEmbedding_incl)
    rw [Diffeomorph.coe_sumSumSumComm] at h
    exact isSmoothEmbedding_diffeomorph_comp h _
  -- `Equiv.sumSumSumComm` and `Sum.map` reduce on the constructors of a disjoint union: they send
  -- `.inl (.inl x)` to `.inl (b.incl (.inl x))`, and similarly in the other three cases.
  F_inl := by
    rintro (x | x)
    · exact (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inl (b.incl (.inl x)))).trans (b.F_inl x)
    · exact (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inr (b'.incl (.inl x)))).trans
        (b'.F_inl x)
  F_inr := by
    rintro (x | x)
    · exact (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inl (b.incl (.inr x)))).trans (b.F_inr x)
    · exact (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inr (b'.incl (.inr x)))).trans
        (b'.F_inr x)
  F_mem z hz := by
    have hz : z ∉ range (boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W ∘
        Sum.map b.incl b'.incl) := fun h ↦
      hz ((EquivLike.range_comp _ (Equiv.sumSumSumComm s.M s'.M t.M t'.M)).ge h)
    obtain ⟨z | z, rfl⟩ := (boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W).surjective z
    · refine mem_of_eq_of_mem (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inl z)) <|
        b.F_mem z ?_
      rintro ⟨x, rfl⟩
      exact hz ⟨.inl x, rfl⟩
    · refine mem_of_eq_of_mem (sumElim_coe_boundarySumDiffeomorph b.F b'.F (.inr z)) <|
        b'.F_mem z ?_
      rintro ⟨x, rfl⟩
      exact hz ⟨.inr x, rfl⟩

section sum

variable (b : RelBordism s t) (b' : RelBordism s' t')

@[simp] theorem sum_F_inl (x : b.W) : (b.sum b').F (.inl x) = b.F x := rfl

@[simp] theorem sum_F_inr (x : b'.W) : (b.sum b').F (.inr x) = b'.F x := rfl

/-- The embedding of the cycles of a disjoint union, as a composite. Its values are given by
`RelBordism.sum_incl_inl_inl` and the three lemmas after it. -/
theorem sum_incl : (b.sum b').incl = boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W ∘
    Sum.map b.incl b'.incl ∘ Equiv.sumSumSumComm s.M s'.M t.M t'.M := rfl

-- In the next four lemmas `Equiv.sumSumSumComm` and `Sum.map`, in `RelBordism.sum_incl`, reduce on
-- the constructors, so that only the value of `boundarySumDiffeomorph` is left.
@[simp] theorem sum_incl_inl_inl (x : s.M) :
    ((b.sum b').incl (.inl (.inl x))).val = .inl (b.incl (.inl x)).val :=
  coe_boundarySumDiffeomorph_inl _

@[simp] theorem sum_incl_inl_inr (x : s'.M) :
    ((b.sum b').incl (.inl (.inr x))).val = .inr (b'.incl (.inl x)).val :=
  coe_boundarySumDiffeomorph_inr _

@[simp] theorem sum_incl_inr_inl (y : t.M) :
    ((b.sum b').incl (.inr (.inl y))).val = .inl (b.incl (.inr y)).val :=
  coe_boundarySumDiffeomorph_inl _

@[simp] theorem sum_incl_inr_inr (y : t'.M) :
    ((b.sum b').incl (.inr (.inr y))).val = .inr (b'.incl (.inr y)).val :=
  coe_boundarySumDiffeomorph_inr _

/-- The free face of a disjoint union is the disjoint union of the free faces. -/
theorem freeFace_sum : (b.sum b').freeFace =
    boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W ''
      (Sum.inl '' b.freeFace ∪ Sum.inr '' b'.freeFace) := by
  let Φ := boundarySumDiffeomorph (n := n) (k := ∞) b.W b'.W
  let c := Equiv.sumSumSumComm s.M s'.M t.M t'.M
  let u := Sum.map b.incl b'.incl
  have hc : c '' (borderedModel n).interior ((s.M ⊕ s'.M) ⊕ (t.M ⊕ t'.M)) =
      (borderedModel n).interior ((s.M ⊕ t.M) ⊕ (s'.M ⊕ t'.M)) := by
    have h := (Diffeomorph.sumSumSumComm (borderedModel n) ∞ s.M s'.M t.M t'.M).image_interior
      (by simp)
    rwa [Diffeomorph.coe_sumSumSumComm] at h
  have h : (b.sum b').incl '' (borderedModel n).interior ((s.sum s').M ⊕ (t.sum t').M) =
      Φ '' (u '' (borderedModel n).interior ((s.M ⊕ t.M) ⊕ (s'.M ⊕ t'.M))) :=
    -- `(s.sum s').M` is `s.M ⊕ s'.M` by definition; `rw` does not see it in the type of the set.
    (congrArg (· '' _) (sum_incl b b')).trans <| (image_comp Φ (u ∘ c) _).trans <|
      congrArg (image Φ) <| (image_comp u c _).trans (congrArg (image u) hc)
  have h' : (Φ '' (u '' (borderedModel n).interior ((s.M ⊕ t.M) ⊕ (s'.M ⊕ t'.M))))ᶜ =
      Φ '' (Sum.inl '' b.freeFace ∪ Sum.inr '' b'.freeFace) := by
    rw [← image_compl_eq (EquivLike.bijective Φ), freeFace_def, freeFace_def,
      inl_compl_union_inr_compl, ModelWithCorners.interior_disjointUnion (M := s.M ⊕ t.M)]
    simp only [u, image_union, image_image, Sum.map_inl, Sum.map_inr]
  exact (freeFace_def _).trans ((congrArg compl h).trans h')

end sum

/-! ### Bordisms of closed manifolds -/

/-- A bordism of closed manifolds is a relative bordism. -/
@[expose] def ofBordism (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t) :
    RelBordism (.ofBordismCycle A s) (.ofBordismCycle A t) where
  W := b.W
  F := b.F
  incl := b.boundaryDiffeomorph ∘ Sum.map (RelBordismCycle.ofBordismCycleDiffeomorph A s)
    (RelBordismCycle.ofBordismCycleDiffeomorph A t)
  isSmoothEmbedding_incl := by
    have := isManifold_boundary (n := n) (k := ∞) b.W
    exact isSmoothEmbedding_diffeomorph_comp
      ((RelBordismCycle.isSmoothEmbedding_ofBordismCycleDiffeomorph A s).sumMap
        (RelBordismCycle.isSmoothEmbedding_ofBordismCycleDiffeomorph A t)) b.boundaryDiffeomorph
  F_inl x := (b.F_inl _).trans (RelBordismCycle.ofBordismCycle_f_apply A s x).symm
  F_inr y := (b.F_inr _).trans (RelBordismCycle.ofBordismCycle_f_apply A t y).symm
  F_mem z hz := by
    exact (hz (((EquivLike.surjective _).comp (Sum.map_surjective.2
      ⟨EquivLike.surjective _, EquivLike.surjective _⟩)) z)).elim

@[simp] theorem ofBordism_F (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t) :
    (ofBordism A b).F = b.F := rfl

@[simp] theorem ofBordism_incl_inl (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t)
    (x : (RelBordismCycle.ofBordismCycle A s).M) : (ofBordism A b).incl (.inl x) =
      b.boundaryDiffeomorph (.inl (RelBordismCycle.ofBordismCycleDiffeomorph A s x)) := rfl

@[simp] theorem ofBordism_incl_inr (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t)
    (y : (RelBordismCycle.ofBordismCycle A t).M) : (ofBordism A b).incl (.inr y) =
      b.boundaryDiffeomorph (.inr (RelBordismCycle.ofBordismCycleDiffeomorph A t y)) := rfl

/-- The embedding of the two closed manifolds, as a composite. -/
theorem ofBordism_incl (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t) :
    (ofBordism A b).incl = b.boundaryDiffeomorph ∘
      Sum.map (RelBordismCycle.ofBordismCycleDiffeomorph A s)
        (RelBordismCycle.ofBordismCycleDiffeomorph A t) := rfl

/-- A bordism of closed manifolds has no free face. -/
@[simp] theorem freeFace_ofBordism (A : Set X) {s t : BordismCycle.{u} n X} (b : Bordism s t) :
    (ofBordism A b).freeFace = ∅ := by
  have h : Surjective (ofBordism A b).incl := by
    rw [ofBordism_incl]
    exact (EquivLike.surjective _).comp (Sum.map_surjective.2
      ⟨EquivLike.surjective _, EquivLike.surjective _⟩)
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ := h z
  exact (mem_freeFace_iff _).1 hz x BoundarylessManifold.isInteriorPoint rfl

end RelBordism

end TauCeti
