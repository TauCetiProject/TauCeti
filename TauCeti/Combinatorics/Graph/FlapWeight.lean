/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Separation
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Weights of the components left by a vertex set of a multigraph

Give the vertices of a multigraph `G` real weights. This file defines the total weight of `G` and
the condition that every component of `G - X` has weight at most a given number, for a set `X` of
vertices. Loops and parallel edges play no role, since the components of `G - X` depend only on
which vertices are adjacent, so the condition is one on the flaps of `X` in the simple graph
underlying `G`.

## Main definitions

* `Graph.totalWeight`: the total weight of the vertices of a multigraph.
* `Graph.FlapsWeighAtMost`: every component of `G - X` has weight at most a given number.

## Main results

* `Graph.flapsWeighAtMost_iff`: the components of `G - X` have weight at most `a` if and only if the
  flaps of `X` in the simple graph underlying `G` do.
* `Graph.forall_connectedComponent_finsum_le_congr`: a bound on the weights of the components
  depends only on the vertices and on which distinct vertices are adjacent.
* `Graph.forall_connectedComponent_finsum_le_of_adj`: for nonnegative weights, finitely many of them
  nonzero, a bound on the weights of the components persists when vertices and adjacencies are
  removed.
* `Graph.FlapsWeighAtMost.superset`: for nonnegative weights, finitely many of them nonzero, the
  condition persists when the deleted set grows.
* `Graph.flapsWeighAtMost_iff_exists_separation`: for nonnegative weights with total `W` and a set
  `X` of vertices, every component of `G - X` has weight at most `2 * W / 3` if and only if
  `X = A ∩ B` for sets `A` and `B` of vertices that cover all vertices, have no edge between `A \ B`
  and `B \ A`, and leave weight at most `2 * W / 3` in each of these differences.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Section 1.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {w : V → ℝ} {X Y : Set V} {a b c : ℝ}

/-- The total weight of the vertices of `G`. -/
noncomputable def totalWeight (G : Graph V E) (w : V → ℝ) : ℝ := ∑ᶠ v ∈ V(G), w v

/-- The defining formula of the total weight. -/
theorem totalWeight_def (G : Graph V E) (w : V → ℝ) : G.totalWeight w = ∑ᶠ v ∈ V(G), w v := (rfl)

/-- The total weight as a sum over the type of vertices. -/
theorem totalWeight_eq_finsum_coe (G : Graph V E) (w : V → ℝ) :
    G.totalWeight w = ∑ᶠ v : V(G), w v :=
  (finsum_set_coe_eq_finsum_mem _).symm

/-- The total weight is nonnegative when the weight of every vertex of `G` is. -/
theorem totalWeight_nonneg (hw : ∀ v ∈ V(G), 0 ≤ w v) : 0 ≤ G.totalWeight w :=
  finsum_nonneg fun v ↦ finsum_nonneg (hw v)

/-- Multiplying the weights by a constant multiplies the total weight by it. -/
theorem totalWeight_const_mul (G : Graph V E) (w : V → ℝ) (c : ℝ) :
    G.totalWeight (fun v ↦ c * w v) = c * G.totalWeight w :=
  (mul_finsum_mem w c).symm

/-- Every component of `G - X` has weight at most `a`. The components are those of the simple graph
underlying `G - X`. -/
def FlapsWeighAtMost (G : Graph V E) (w : V → ℝ) (X : Set V) (a : ℝ) : Prop :=
  ∀ C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a

/-- The defining description of `FlapsWeighAtMost` by the components of the simple graph underlying
`G - X`. -/
theorem flapsWeighAtMost_def : G.FlapsWeighAtMost w X a ↔
    ∀ C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a :=
  .rfl

/-- Deleting no vertices leaves the components of `G`. -/
@[simp]
theorem flapsWeighAtMost_empty : G.FlapsWeighAtMost w ∅ a ↔
    ∀ C : G.toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a := by
  rw [flapsWeighAtMost_def, deleteVerts_empty]

/-- Deleting vertices outside the actual vertex set has no effect on the components. -/
@[simp]
theorem flapsWeighAtMost_inter_vertexSet_iff :
    G.FlapsWeighAtMost w (V(G) ∩ X) a ↔ G.FlapsWeighAtMost w X a := by
  rw [flapsWeighAtMost_def, flapsWeighAtMost_def, deleteVerts_inter_vertexSet]

/-- The components of `G - X` have weight at most `a` if and only if the flaps of `X` in the simple
graph underlying `G` do. -/
theorem flapsWeighAtMost_iff : G.FlapsWeighAtMost w X a ↔
    ∀ C : Set V(G), G.toSimpleGraph.IsFlap (Subtype.val ⁻¹' X) C → ∑ᶠ v ∈ C, w v ≤ a := by
  let e : (G.deleteVerts X).toSimpleGraph ≃g G.toSimpleGraph.induce (Subtype.val ⁻¹' X)ᶜ :=
    G.toSimpleGraphDeleteVertsIso X
  have he (C : (G.deleteVerts X).toSimpleGraph.ConnectedComponent) :
      ∑ᶠ v ∈ Subtype.val '' (e.connectedComponentEquiv C).supp, w v = ∑ᶠ v ∈ C.supp, w v := by
    rw [finsum_mem_image Subtype.val_injective.injOn, ← finsum_set_coe_eq_finsum_mem,
      ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv (C.isoEquivSupp e)]
    exact finsum_congr fun v ↦ congrArg w (G.coe_toSimpleGraphDeleteVertsIso_apply X v)
  simp only [SimpleGraph.isFlap_iff_exists_connectedComponent, forall_exists_index,
    forall_apply_eq_imp_iff, e.connectedComponentEquiv.surjective.forall, he, FlapsWeighAtMost]

/-- The bound on the weights of the components can be increased. -/
theorem FlapsWeighAtMost.mono (h : G.FlapsWeighAtMost w X a) (hab : a ≤ b) :
    G.FlapsWeighAtMost w X b :=
  fun C ↦ (h C).trans hab

/-- Multiplying the weights and the bound by a positive constant does not change the condition on
the components. -/
theorem flapsWeighAtMost_const_mul_iff (hc : 0 < c) :
    G.FlapsWeighAtMost (fun v ↦ c * w v) X (c * a) ↔ G.FlapsWeighAtMost w X a := by
  simp only [flapsWeighAtMost_def, ← mul_finsum_mem, mul_le_mul_iff_right₀ hc]

/-- For graphs with the same vertices and the same pairs of distinct adjacent vertices, a bound on
the weights of the components of one is also one for the components of the other. -/
theorem forall_connectedComponent_finsum_le_congr (hV : V(G) = V(H))
    (hadj : ∀ x y, x ≠ y → (G.Adj x y ↔ H.Adj x y)) :
    (∀ C : G.toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a) ↔
      ∀ C : H.toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a := by
  -- Once the vertex sets are the same variable, the two simple graphs have the same type.
  obtain ⟨VG, _, _, _, _, _, _⟩ := G
  obtain ⟨VH, _, _, _, _, _, _⟩ := H
  obtain rfl : VG = VH := hV
  refine iff_of_eq (congrArg (fun K : SimpleGraph VG ↦
    ∀ C : K.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a) ?_)
  ext x y
  simp only [toSimpleGraph_adj]
  exact and_congr_right fun hne ↦ hadj x y (Subtype.coe_ne_coe.mpr hne)

/-- Suppose that the vertices of `H` are vertices of `G` and that distinct adjacent vertices of `H`
are adjacent in `G`. For nonnegative weights on `G`, finitely many of them nonzero, a bound on the
weights of the components of `G` is also one for the components of `H`. -/
theorem forall_connectedComponent_finsum_le_of_adj (hfin : (V(G) ∩ Function.support w).Finite)
    (hw : ∀ v ∈ V(G), 0 ≤ w v) (hV : V(H) ⊆ V(G)) (hadj : ∀ x y, x ≠ y → H.Adj x y → G.Adj x y)
    (h : ∀ C : G.toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a)
    (C : H.toSimpleGraph.ConnectedComponent) : ∑ᶠ v ∈ C.supp, w v ≤ a := by
  let f : H.toSimpleGraph →g G.toSimpleGraph :=
    ⟨inclusion hV, fun {x y} hxy ↦ by
      rw [toSimpleGraph_adj] at hxy ⊢
      exact ⟨(inclusion_injective hV).ne hxy.1, hadj _ _ (fun h ↦ hxy.1 (Subtype.ext h)) hxy.2⟩⟩
  have hC : ((C.map f).supp ∩ Function.support fun v : V(G) ↦ w v).Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ⟨v.property, hv.2⟩
  calc ∑ᶠ v ∈ C.supp, w v = ∑ᶠ v ∈ inclusion hV '' C.supp, w v :=
        (finsum_mem_image (f := fun v : V(G) ↦ w v) (inclusion_injective hV).injOn).symm
    _ ≤ ∑ᶠ v ∈ (C.map f).supp, w v := TauCeti.finsum_mem_le_finsum_mem_of_subset
        (C.mapsTo_supp_map f).image_subset hC fun v _ ↦ hw v v.property
    _ ≤ a := h _

/-- For nonnegative weights, finitely many of them nonzero, deleting more vertices does not increase
the greatest weight of a component. -/
theorem FlapsWeighAtMost.superset (h : G.FlapsWeighAtMost w X a)
    (hfin : (V(G) ∩ Function.support w).Finite) (hw : ∀ v ∈ V(G), 0 ≤ w v) (hXY : X ⊆ Y) :
    G.FlapsWeighAtMost w Y a := by
  have hle := G.deleteVerts_anti_right hXY
  have hV : V(G.deleteVerts X) ⊆ V(G) := deleteVerts_le.vertexSet_mono
  exact forall_connectedComponent_finsum_le_of_adj (hfin.subset (inter_subset_inter_left _ hV))
    (fun v hv ↦ hw v (hV hv)) hle.vertexSet_mono (fun _ _ _ hxy ↦ hxy.mono hle) h

/-- Deleting all vertices leaves no component. -/
@[simp]
theorem flapsWeighAtMost_vertexSet : G.FlapsWeighAtMost w V(G) a := by
  simp [flapsWeighAtMost_iff]

/-- For nonnegative weights on a finite vertex set and a set `X` of vertices of `G`, every component
of `G - X` has at most two thirds of the total weight if and only if `X = A ∩ B` for sets `A` and
`B` of vertices that cover all vertices, have no edge between `A \ B` and `B \ A`, and leave at most
two thirds of the total weight in each of these differences. -/
theorem flapsWeighAtMost_iff_exists_separation [Finite V(G)] (hw : ∀ v ∈ V(G), 0 ≤ w v)
    (hX : X ⊆ V(G)) : G.FlapsWeighAtMost w X (2 * G.totalWeight w / 3) ↔
      ∃ A B : Set V, A ∪ B = V(G) ∧ A ∩ B = X ∧ (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
        ∑ᶠ v ∈ A \ B, w v ≤ 2 * G.totalWeight w / 3 ∧
        ∑ᶠ v ∈ B \ A, w v ≤ 2 * G.totalWeight w / 3 := by
  have hinj : Function.Injective (Subtype.val : V(G) → V) := Subtype.val_injective
  obtain ⟨X, rfl⟩ : ∃ X' : Set V(G), Subtype.val '' X' = X :=
    ⟨Subtype.val ⁻¹' X, by simpa using hX⟩
  have hadj (A B : Set V(G)) : (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.toSimpleGraph.Adj a b) ↔
      ∀ a ∈ Subtype.val '' (A \ B), ∀ b ∈ Subtype.val '' (B \ A), ¬G.Adj a b := by
    simp only [forall_mem_image, toSimpleGraph_adj]
    exact forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦
      not_congr (and_iff_right fun h ↦ ha.2 (h ▸ hb.1))
  have hcover (A B : Set V(G)) :
      A ∪ B = univ ↔ (Subtype.val '' A ∪ Subtype.val '' B : Set V) = V(G) := by
    rw [← image_union, ← hinj.image_injective.eq_iff, image_univ, Subtype.range_coe]
  rw [flapsWeighAtMost_iff, preimage_image_eq _ hinj, totalWeight_eq_finsum_coe,
    SimpleGraph.forall_isFlap_finsum_le_iff_exists_separation (w := fun v : V(G) ↦ w v)
      fun v ↦ hw v v.property]
  simp only [hadj, hcover, ← hinj.image_injective.eq_iff (b := X), image_inter hinj,
    ← finsum_mem_image (f := w) hinj.injOn, image_sdiff hinj]
  constructor
  · rintro ⟨A, B, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨A, B, hAB, h⟩
    refine ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B, ?_⟩
    have hA : A ⊆ V(G) := hAB ▸ subset_union_left
    have hB : B ⊆ V(G) := hAB ▸ subset_union_right
    rw [Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_eq_right.mpr hA,
      inter_eq_right.mpr hB]
    exact ⟨hAB, h⟩

end Graph
