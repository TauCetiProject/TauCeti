/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Bordism
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Boundary.Sum
public import TauCeti.Geometry.Manifold.Diffeomorph.Sum
public import TauCeti.Geometry.Manifold.Instances.Icc.Product

/-!
# Unoriented bordisms between singular manifolds

Cycles are closed smooth Hausdorff `n`-manifolds `M` with a continuous map to a space `X`
(`TauCeti.BordismCycle`). A bordism from `s` to `t` (`TauCeti.Bordism`) is a compact smooth
Hausdorff manifold `W` modelled on the half-space `𝓡∂ (n + 1)`, a continuous map `W → X`, and a
diffeomorphism of `s.M ⊕ t.M` with the boundary manifold of `W`, compatible with the maps to `X`.

The Hausdorff condition is not part of Mathlib's `SingularManifold`. It is needed: collars require
it, and a compact interval with a doubled end point would bound three points. Second countability
is not a field, because it follows from compactness
(`ChartedSpace.secondCountable_of_sigmaCompact`).

Only absolute, unoriented bordisms are treated here. Two cycles are bordant (`TauCeti.Bordant`) if
there is a bordism between them. Gluing of bordisms, and hence transitivity of this relation, is in
`TauCeti.Geometry.Manifold.Bordism.Trans`.

## Main definitions

* `TauCeti.BordismCycle n X`, with `BordismCycle.empty`, `BordismCycle.sum`, `BordismCycle.map`.
* `TauCeti.Bordism s t`, with `Bordism.ofHomotopy` (the cylinder), `Bordism.refl`,
  `Bordism.ofMapHomotopy`, `Bordism.ofDiffeomorph`, `Bordism.symm`, `Bordism.toEmpty`,
  `Bordism.sum` and `Bordism.map`.
* `TauCeti.Bordant s t`: there is a bordism between `s` and `t`. The relation is reflexive and
  symmetric, and compatible with disjoint unions (`Bordant.sum`) and with continuous maps
  (`Bordant.map`).

## References

* J. Milnor, J. Stasheff, *Characteristic Classes*, Chapter 17.
* M. Rothgang, *(unoriented) bordism groups*, a proposal for Mathlib,
  https://github.com/leanprover-community/mathlib4/pull/31350. The shape of the witness
  `TauCeti.Bordism` (a manifold, a map to `X`, and a diffeomorphism from the disjoint union to the
  boundary) is that of `UnorientedBordism` there. The differences: cycles and bordisms are
  Hausdorff, the smoothness and the models are fixed, and the boundary is the subset of boundary
  points with its canonical manifold structure instead of chosen boundary data.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

/-- A cycle for the `n`-th unoriented bordism group of `X`: a closed smooth Hausdorff
`n`-manifold, modelled on `ℝⁿ`, with a continuous map to `X`. The empty manifold is allowed. -/
structure BordismCycle (n : ℕ) (X : Type v) [TopologicalSpace X] extends
    SingularManifold.{u} X ∞ (𝓡 n) where
  /-- The underlying manifold is Hausdorff. -/
  [t2Space : T2Space M]

namespace BordismCycle

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

instance (s : BordismCycle.{u} n X) : T2Space s.M := s.t2Space

/-- The map to `X` of a cycle, as a bundled continuous map. -/
def toContinuousMap (s : BordismCycle.{u} n X) : C(s.M, X) := ⟨s.f, s.hf⟩

@[simp] theorem coe_toContinuousMap (s : BordismCycle.{u} n X) : ⇑s.toContinuousMap = s.f := (rfl)

variable (n X) in
/-- The empty cycle. -/
@[expose] def empty : BordismCycle.{u} n X :=
  letI := ChartedSpace.empty (EuclideanSpace ℝ (Fin n)) PEmpty.{u + 1}
  { toSingularManifold := .empty X PEmpty (𝓡 n) }

instance : IsEmpty (empty.{u} n X).M := inferInstanceAs (IsEmpty PEmpty)

/-- The disjoint union of two cycles. -/
@[expose] def sum (s t : BordismCycle.{u} n X) : BordismCycle.{u} n X where
  toSingularManifold := s.toSingularManifold.sum t.toSingularManifold
  t2Space := inferInstanceAs (T2Space (s.M ⊕ t.M))

@[simp] theorem sum_f (s t : BordismCycle.{u} n X) : (s.sum t).f = Sum.elim s.f t.f := rfl

/-- The pushforward of a cycle along a continuous map. -/
@[expose] def map (g : C(X, Y)) (s : BordismCycle.{u} n X) : BordismCycle.{u} n Y where
  toSingularManifold := s.toSingularManifold.map g.continuous
  t2Space := s.t2Space

@[simp] theorem map_f (g : C(X, Y)) (s : BordismCycle.{u} n X) : (s.map g).f = g ∘ s.f := rfl

@[simp] theorem map_id (s : BordismCycle.{u} n X) : s.map (.id X) = s := rfl

theorem map_comp {Z : Type*} [TopologicalSpace Z] (h : C(Y, Z)) (g : C(X, Y))
    (s : BordismCycle.{u} n X) : s.map (h.comp g) = (s.map g).map h := rfl

@[simp] theorem map_sum (g : C(X, Y)) (s t : BordismCycle.{u} n X) :
    (s.sum t).map g = (s.map g).sum (t.map g) := by
  simp only [map, sum, SingularManifold.map, SingularManifold.sum, Sum.comp_elim]
  rfl

@[simp] theorem map_empty (g : C(X, Y)) : (empty.{u} n X).map g = empty n Y := by
  simp only [map, empty, SingularManifold.map, SingularManifold.empty]
  congr 2
  exact funext fun x : PEmpty ↦ x.elim

end BordismCycle

/-- An **unoriented bordism** between two cycles over `X`: a compact smooth Hausdorff manifold `W`
with boundary, a continuous map `W → X`, and a diffeomorphism from the disjoint union of the two
cycles to the boundary of `W`, compatible with the maps to `X`. The boundary carries the manifold
structure `TauCeti.boundaryChartedSpace`. The manifold `W` lies in the universe of the cycles. -/
structure Bordism {n : ℕ} {X : Type v} [TopologicalSpace X] (s t : BordismCycle.{u} n X) where
  /-- The manifold with boundary. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [isManifold : IsManifold (𝓡∂ (n + 1)) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  /-- The map to `X`. -/
  F : C(W, X)
  /-- The identification of the two cycles with the boundary. -/
  boundaryDiffeomorph : (s.M ⊕ t.M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary W)
  F_inl (x : s.M) : F (boundaryDiffeomorph (.inl x)) = s.f x
  F_inr (y : t.M) : F (boundaryDiffeomorph (.inr y)) = t.f y

namespace Bordism

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
  {s t s' t' : BordismCycle.{u} n X}

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space

attribute [simp] F_inl F_inr

/-- **The cylinder.** A diffeomorphism `h : s.M ≃ t.M` and a homotopy from the map of `s` to the
map of `t` composed with `h` give a bordism from `s` to `t`, carried by `s.M × [0, 1]`. -/
def ofHomotopy (h : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M)
    (H : s.toContinuousMap.Homotopy (t.toContinuousMap.comp ⟨h, h.continuous⟩)) :
    Bordism s t :=
  letI := (𝓡 n).prodIccBandChartedSpace s.M (n := n) finrank_euclideanSpace_fin 0 1
  haveI := (𝓡 n).isManifold_prodIccBand s.M (n := n) (k := ∞) finrank_euclideanSpace_fin 0 1
  { W := s.M × Icc (0 : ℝ) 1
    F := H.toContinuousMap.comp ContinuousMap.prodSwap
    boundaryDiffeomorph := ((Diffeomorph.refl (𝓡 n) s.M ∞).sumCongr h.symm).trans
      ((𝓡 n).prodIccBandBoundaryDiffeomorph s.M finrank_euclideanSpace_fin 0 1)
    F_inl := fun x ↦ by
      have h₀ := (𝓡 n).prodIccBandBoundaryDiffeomorph_inl s.M (n := n) (k := ∞)
        finrank_euclideanSpace_fin 0 1 x
      exact (congrArg (fun q ↦ H (q.val.2, q.val.1)) h₀).trans (H.apply_zero x)
    F_inr := fun y ↦ by
      have h₁ := (𝓡 n).prodIccBandBoundaryDiffeomorph_inr s.M (n := n) (k := ∞)
        finrank_euclideanSpace_fin 0 1 (h.symm y)
      exact (congrArg (fun q ↦ H (q.val.2, q.val.1)) h₁).trans
        ((H.apply_one _).trans (congrArg t.f (h.apply_symm_apply y))) }

section ofHomotopy

variable (h : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M)
  (H : s.toContinuousMap.Homotopy (t.toContinuousMap.comp ⟨h, h.continuous⟩))

/-- The manifold underlying `ofHomotopy h H` is diffeomorphic to `s.M × [0, 1]`. -/
def ofHomotopyCylinderDiffeomorph : (ofHomotopy h H).W
    ≃ₘ^∞⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ s.M × Icc (0 : ℝ) 1 :=
  (𝓡 n).prodIccBandDiffeomorph s.M finrank_euclideanSpace_fin 0 1

/-- The diffeomorphism of `(ofHomotopy h H).W` with the cylinder is the identity on points. -/
private theorem ofHomotopyCylinderDiffeomorph_apply (p : (ofHomotopy h H).W) :
    ofHomotopyCylinderDiffeomorph h H p = p :=
  congrFun ((𝓡 n).coe_prodIccBandDiffeomorph s.M (n := n) (k := ∞)
    finrank_euclideanSpace_fin 0 1) p

/-- The map of the cylinder is the homotopy. -/
@[simp] theorem ofHomotopy_F_apply (p : (ofHomotopy h H).W) :
    (ofHomotopy h H).F p =
      H ((ofHomotopyCylinderDiffeomorph h H p).2, (ofHomotopyCylinderDiffeomorph h H p).1) := by
  rw [ofHomotopyCylinderDiffeomorph_apply]
  rfl

/-- The first end of the cylinder is `s.M × {0}`. -/
@[simp] theorem ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inl (x : s.M) :
    ofHomotopyCylinderDiffeomorph h H ((ofHomotopy h H).boundaryDiffeomorph (.inl x)) = (x, 0) :=
  (ofHomotopyCylinderDiffeomorph_apply h H _).trans <|
    congrArg Subtype.val ((𝓡 n).prodIccBandBoundaryDiffeomorph_inl s.M (n := n) (k := ∞)
      finrank_euclideanSpace_fin 0 1 x)

/-- The second end of the cylinder is `s.M × {1}`, identified with `t.M` by the inverse of `h`. -/
@[simp] theorem ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inr (y : t.M) :
    ofHomotopyCylinderDiffeomorph h H ((ofHomotopy h H).boundaryDiffeomorph (.inr y)) =
      (h.symm y, 1) :=
  (ofHomotopyCylinderDiffeomorph_apply h H _).trans <|
    congrArg Subtype.val ((𝓡 n).prodIccBandBoundaryDiffeomorph_inr s.M (n := n) (k := ∞)
      finrank_euclideanSpace_fin 0 1 (h.symm y))

end ofHomotopy

/-- Cycles that are diffeomorphic over `X` are bordant. -/
def ofDiffeomorph (h : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M) (hf : ∀ x, t.f (h x) = s.f x) : Bordism s t :=
  ofHomotopy h ((ContinuousMap.Homotopy.refl s.toContinuousMap).cast rfl
    (ContinuousMap.ext fun x ↦ (hf x).symm))

section ofDiffeomorph

variable (h : s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ t.M) (hf : ∀ x, t.f (h x) = s.f x)

/-- The manifold underlying `ofDiffeomorph h hf` is diffeomorphic to `s.M × [0, 1]`. -/
def ofDiffeomorphCylinderDiffeomorph : (ofDiffeomorph h hf).W
    ≃ₘ^∞⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ s.M × Icc (0 : ℝ) 1 :=
  ofHomotopyCylinderDiffeomorph h _

@[simp] theorem ofDiffeomorph_F_apply (p : (ofDiffeomorph h hf).W) :
    (ofDiffeomorph h hf).F p = s.f (ofDiffeomorphCylinderDiffeomorph h hf p).1 :=
  ofHomotopy_F_apply h _ p

@[simp] theorem ofDiffeomorphCylinderDiffeomorph_boundaryDiffeomorph_inl (x : s.M) :
    ofDiffeomorphCylinderDiffeomorph h hf ((ofDiffeomorph h hf).boundaryDiffeomorph (.inl x)) =
      (x, 0) :=
  ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inl h _ x

@[simp] theorem ofDiffeomorphCylinderDiffeomorph_boundaryDiffeomorph_inr (y : t.M) :
    ofDiffeomorphCylinderDiffeomorph h hf ((ofDiffeomorph h hf).boundaryDiffeomorph (.inr y)) =
      (h.symm y, 1) :=
  ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inr h _ y

end ofDiffeomorph

/-- **Homotopy invariance.** The images of a cycle under homotopic maps are bordant. -/
def ofMapHomotopy {g₀ g₁ : C(X, Y)} (H : g₀.Homotopy g₁) (s : BordismCycle.{u} n X) :
    Bordism (s.map g₀) (s.map g₁) :=
  ofHomotopy (.refl _ _ _) (H.comp (.refl s.toContinuousMap))

section ofMapHomotopy

variable {g₀ g₁ : C(X, Y)} (H : g₀.Homotopy g₁) (s : BordismCycle.{u} n X)

/-- The manifold underlying `ofMapHomotopy H s` is diffeomorphic to `s.M × [0, 1]`. -/
def ofMapHomotopyCylinderDiffeomorph : (ofMapHomotopy H s).W
    ≃ₘ^∞⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ s.M × Icc (0 : ℝ) 1 :=
  ofHomotopyCylinderDiffeomorph (s := s.map g₀) (t := s.map g₁) _ _

@[simp] theorem ofMapHomotopy_F_apply (p : (ofMapHomotopy H s).W) :
    (ofMapHomotopy H s).F p =
      H ((ofMapHomotopyCylinderDiffeomorph H s p).2,
        s.f (ofMapHomotopyCylinderDiffeomorph H s p).1) :=
  ofHomotopy_F_apply (s := s.map g₀) (t := s.map g₁) _ _ p

@[simp] theorem ofMapHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inl (x : s.M) :
    ofMapHomotopyCylinderDiffeomorph H s ((ofMapHomotopy H s).boundaryDiffeomorph (.inl x)) =
      (x, 0) :=
  ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inl (s := s.map g₀) (t := s.map g₁) _ _ x

@[simp] theorem ofMapHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inr (x : s.M) :
    ofMapHomotopyCylinderDiffeomorph H s ((ofMapHomotopy H s).boundaryDiffeomorph (.inr x)) =
      (x, 1) :=
  ofHomotopyCylinderDiffeomorph_boundaryDiffeomorph_inr (s := s.map g₀) (t := s.map g₁) _ _ x

end ofMapHomotopy

variable (s) in
/-- The product bordism from a cycle to itself. -/
def refl : Bordism s s := ofDiffeomorph (.refl _ _ _) fun _ ↦ rfl

variable (s) in
/-- The manifold underlying `refl s` is diffeomorphic to `s.M × [0, 1]`. -/
def reflCylinderDiffeomorph : (refl s).W
    ≃ₘ^∞⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ s.M × Icc (0 : ℝ) 1 :=
  ofDiffeomorphCylinderDiffeomorph _ _

@[simp] theorem refl_F_apply (p : (refl s).W) :
    (refl s).F p = s.f (reflCylinderDiffeomorph s p).1 :=
  ofDiffeomorph_F_apply _ _ p

@[simp] theorem reflCylinderDiffeomorph_boundaryDiffeomorph_inl (x : s.M) :
    reflCylinderDiffeomorph s ((refl s).boundaryDiffeomorph (.inl x)) = (x, 0) :=
  ofDiffeomorphCylinderDiffeomorph_boundaryDiffeomorph_inl _ _ x

@[simp] theorem reflCylinderDiffeomorph_boundaryDiffeomorph_inr (x : s.M) :
    reflCylinderDiffeomorph s ((refl s).boundaryDiffeomorph (.inr x)) = (x, 1) :=
  ofDiffeomorphCylinderDiffeomorph_boundaryDiffeomorph_inr _ _ x

/-- A bordism read backwards. -/
@[expose] def symm (B : Bordism s t) : Bordism t s where
  W := B.W
  F := B.F
  boundaryDiffeomorph := (Diffeomorph.sumComm (𝓡 n) t.M ∞ s.M).trans B.boundaryDiffeomorph
  F_inl := B.F_inr
  F_inr := B.F_inl

@[simp] theorem symm_F (B : Bordism s t) : B.symm.F = B.F := rfl

@[simp] theorem symm_boundaryDiffeomorph_inl (B : Bordism s t) (y : t.M) :
    B.symm.boundaryDiffeomorph (.inl y) = B.boundaryDiffeomorph (.inr y) := rfl

@[simp] theorem symm_boundaryDiffeomorph_inr (B : Bordism s t) (x : s.M) :
    B.symm.boundaryDiffeomorph (.inr x) = B.boundaryDiffeomorph (.inl x) := rfl

@[simp] theorem symm_symm (B : Bordism s t) : B.symm.symm = B := by
  have h : B.symm.symm.boundaryDiffeomorph = B.boundaryDiffeomorph :=
    Diffeomorph.ext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  cases B
  simp only [symm] at h ⊢
  congr

/-- A bordism from `s` to `t` read as a null-bordism of the disjoint union of `s` and `t`. -/
@[expose] def toEmpty (B : Bordism s t) : Bordism (s.sum t) (.empty n X) where
  W := B.W
  F := B.F
  boundaryDiffeomorph := (Diffeomorph.sumEmpty (𝓡 n) (s.M ⊕ t.M) ∞).trans B.boundaryDiffeomorph
  F_inl := Sum.rec B.F_inl B.F_inr
  F_inr := isEmptyElim

@[simp] theorem toEmpty_F (B : Bordism s t) : B.toEmpty.F = B.F := rfl

@[simp] theorem toEmpty_boundaryDiffeomorph_inl (B : Bordism s t) (x : s.M ⊕ t.M) :
    B.toEmpty.boundaryDiffeomorph (.inl x) = B.boundaryDiffeomorph x := rfl

/-- The boundary identification of a disjoint union of bordisms, on points. -/
private theorem sumBoundary_apply (B : Bordism s t) (B' : Bordism s' t')
    (z : (s.M ⊕ s'.M) ⊕ (t.M ⊕ t'.M)) :
    ((Diffeomorph.sumSumSumComm (𝓡 n) ∞ s.M s'.M t.M t'.M).trans
      ((B.boundaryDiffeomorph.sumCongr B'.boundaryDiffeomorph).trans
        (boundarySumDiffeomorph B.W B'.W))) z =
      boundarySumDiffeomorph (k := ∞) B.W B'.W (Sum.map B.boundaryDiffeomorph B'.boundaryDiffeomorph
        (Equiv.sumSumSumComm s.M s'.M t.M t'.M z)) :=
  congrArg (fun w ↦ boundarySumDiffeomorph (k := ∞) B.W B'.W
    (Sum.map B.boundaryDiffeomorph B'.boundaryDiffeomorph w))
      (congrFun (Diffeomorph.coe_sumSumSumComm ..) z)

/-- The disjoint union of two bordisms. -/
@[expose] def sum (B : Bordism s t) (B' : Bordism s' t') : Bordism (s.sum s') (t.sum t') where
  W := B.W ⊕ B'.W
  F := ⟨Sum.elim B.F B'.F, B.F.continuous.sumElim B'.F.continuous⟩
  boundaryDiffeomorph := (Diffeomorph.sumSumSumComm (𝓡 n) ∞ s.M s'.M t.M t'.M).trans
    ((B.boundaryDiffeomorph.sumCongr B'.boundaryDiffeomorph).trans
      (boundarySumDiffeomorph B.W B'.W))
  F_inl := by
    rintro (x | x)
    · refine (congrArg (Sum.elim B.F B'.F) <| (congrArg Subtype.val
        (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inl _)).trans ?_
      exact B.F_inl x
    · refine (congrArg (Sum.elim B.F B'.F) <| (congrArg Subtype.val
        (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inr _)).trans ?_
      exact B'.F_inl x
  F_inr := by
    rintro (x | x)
    · refine (congrArg (Sum.elim B.F B'.F) <| (congrArg Subtype.val
        (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inl _)).trans ?_
      exact B.F_inr x
    · refine (congrArg (Sum.elim B.F B'.F) <| (congrArg Subtype.val
        (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inr _)).trans ?_
      exact B'.F_inr x

@[simp] theorem sum_F_inl (B : Bordism s t) (B' : Bordism s' t') (x : B.W) :
    (B.sum B').F (.inl x) = B.F x := rfl

@[simp] theorem sum_F_inr (B : Bordism s t) (B' : Bordism s' t') (x : B'.W) :
    (B.sum B').F (.inr x) = B'.F x := rfl

@[simp] theorem sum_boundaryDiffeomorph_inl_inl (B : Bordism s t) (B' : Bordism s' t')
    (x : s.M) : ((B.sum B').boundaryDiffeomorph (.inl (.inl x))).val =
      .inl (B.boundaryDiffeomorph (.inl x)).val :=
  (congrArg Subtype.val (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inl _)

@[simp] theorem sum_boundaryDiffeomorph_inl_inr (B : Bordism s t) (B' : Bordism s' t')
    (x : s'.M) : ((B.sum B').boundaryDiffeomorph (.inl (.inr x))).val =
      .inr (B'.boundaryDiffeomorph (.inl x)).val :=
  (congrArg Subtype.val (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inr _)

@[simp] theorem sum_boundaryDiffeomorph_inr_inl (B : Bordism s t) (B' : Bordism s' t')
    (y : t.M) : ((B.sum B').boundaryDiffeomorph (.inr (.inl y))).val =
      .inl (B.boundaryDiffeomorph (.inr y)).val :=
  (congrArg Subtype.val (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inl _)

@[simp] theorem sum_boundaryDiffeomorph_inr_inr (B : Bordism s t) (B' : Bordism s' t')
    (y : t'.M) : ((B.sum B').boundaryDiffeomorph (.inr (.inr y))).val =
      .inr (B'.boundaryDiffeomorph (.inr y)).val :=
  (congrArg Subtype.val (sumBoundary_apply B B' _)).trans (coe_boundarySumDiffeomorph_inr _)

/-- The image of a bordism under a continuous map. -/
@[expose] def map (g : C(X, Y)) (B : Bordism s t) : Bordism (s.map g) (t.map g) where
  W := B.W
  F := g.comp B.F
  boundaryDiffeomorph := B.boundaryDiffeomorph
  F_inl x := congrArg g (B.F_inl x)
  F_inr y := congrArg g (B.F_inr y)

@[simp] theorem map_F (g : C(X, Y)) (B : Bordism s t) : (B.map g).F = g.comp B.F := rfl

@[simp] theorem map_boundaryDiffeomorph (g : C(X, Y)) (B : Bordism s t) :
    (B.map g).boundaryDiffeomorph = B.boundaryDiffeomorph := rfl

@[simp] theorem map_id (B : Bordism s t) : B.map (.id X) = B := rfl

theorem map_comp {Z : Type*} [TopologicalSpace Z] (h : C(Y, Z)) (g : C(X, Y)) (B : Bordism s t) :
    B.map (h.comp g) = (B.map g).map h := rfl

@[simp] theorem map_symm (g : C(X, Y)) (B : Bordism s t) : (B.map g).symm = B.symm.map g := rfl

end Bordism

/-! ### Bordant cycles -/

section Bordant

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {s t : BordismCycle.{u} n X}

/-- Two cycles over `X` are **bordant** if there is a bordism between them. -/
def Bordant (s t : BordismCycle.{u} n X) : Prop := Nonempty (Bordism s t)

/-- Two cycles are bordant exactly when there is a bordism between them. -/
theorem bordant_iff : Bordant s t ↔ Nonempty (Bordism s t) := (Iff.rfl)

/-- A bordism shows that its two cycles are bordant. -/
theorem Bordism.bordant (B : Bordism s t) : Bordant s t := ⟨B⟩

namespace Bordant

/-- Every cycle is bordant to itself. -/
@[refl] protected theorem refl (s : BordismCycle.{u} n X) : Bordant s s := (Bordism.refl s).bordant

/-- Being bordant is a symmetric relation. -/
@[symm] protected theorem symm (h : Bordant s t) : Bordant t s :=
  h.elim fun B ↦ B.symm.bordant

/-- Disjoint unions of bordant cycles are bordant. -/
protected theorem sum {s' t' : BordismCycle.{u} n X} (h : Bordant s t) (h' : Bordant s' t') :
    Bordant (s.sum s') (t.sum t') :=
  h.elim fun B ↦ h'.elim fun B' ↦ (B.sum B').bordant

/-- The images of bordant cycles under a continuous map are bordant. -/
protected theorem map {Y : Type w} [TopologicalSpace Y] (g : C(X, Y)) (h : Bordant s t) :
    Bordant (s.map g) (t.map g) :=
  h.elim fun B ↦ (B.map g).bordant

end Bordant

end Bordant

end TauCeti
