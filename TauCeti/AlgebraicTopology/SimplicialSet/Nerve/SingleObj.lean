/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Simplices and edges of the nerve of a monoid

An `n`-simplex of the nerve of a monoid `M`, viewed as a category with one object, is a string of
`n` composable arrows in `SingleObj M`, hence the `n`-tuple of its consecutive arrows
(`CategoryTheory.SingleObj.composableArrowsEquiv`). Since `f ≫ g = g * f` in `SingleObj M`,
deleting an inner vertex multiplies the two arrows at that vertex in reverse order, and deleting
the first vertex drops the first arrow (`CategoryTheory.SingleObj.composableArrowsEquiv_δ_succ`,
`CategoryTheory.SingleObj.composableArrowsEquiv_δ_zero`). These face formulas compare chains on
the nerve of a group with the bar construction.

In particular an edge of the nerve of `M` is an element of `M`
(`CategoryTheory.nerve.edgeElem`), and the long edge of a `2`-simplex is the product of its two
short edges. Consequently, a homotopy `H` from `f` to `g` between maps `K ⟶ nerve (SingleObj M)`
satisfies, over each edge `e` of `K` from `x₀` to `x₁`, the relation
`H ({x₁} × Δ[1]) * f e = g e * H ({x₀} × Δ[1])` (`CategoryTheory.nerve.edgeElem_homotopy`),
obtained from the two triangles `SSet.Edge.CompStruct.ofSimplicialObjectHomotopy` and
`SSet.Edge.CompStruct.ofSimplicialObjectHomotopy'` cutting the square `e × Δ[1]` along its
diagonal. For a group, this is the obstruction showing that a map whose values around a loop do
not multiply to `1` is not homotopic to a constant map.

## Main declarations

* `CategoryTheory.SingleObj.composableArrowsEquiv`: an `n`-simplex of the nerve of `M` is the
  `n`-tuple of its consecutive arrows.
* `CategoryTheory.SingleObj.composableArrowsEquiv_δ_zero`,
  `CategoryTheory.SingleObj.composableArrowsEquiv_δ_succ`: the faces in these coordinates.
* `CategoryTheory.nerve.edgeElem`: the element of `M` represented by an edge.
* `CategoryTheory.nerve.edgeElem_app_δ_one`: the long edge of a `2`-simplex is the product of its
  short edges.
* `CategoryTheory.nerve.edgeElem_map`, `CategoryTheory.nerve.edgeElem_const_app`: degenerate
  edges, such as the edges of a constant map, represent `1`.
* `CategoryTheory.nerve.edgeElem_homotopy`: the relation between the vertical edges of a homotopy
  over the endpoints of an edge.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

universe u

namespace CategoryTheory.nerve

variable {M : Type u} [Monoid M]

/-- The element of `M` represented by an edge of the nerve of `M`, viewed as a category with one
object. -/
abbrev edgeElem (x : (nerve (SingleObj M)) _⦋1⦌) : M := x.hom

/-- For a map `f` to the nerve of `M`, the long edge of the image of a `2`-simplex is the product
of its two short edges. -/
lemma edgeElem_app_δ_one {K : SSet.{u}} (f : K ⟶ nerve (SingleObj M)) (x : K _⦋2⦌) :
    edgeElem (f.app _ (K.δ 1 x)) = edgeElem (f.app _ (K.δ 0 x)) * edgeElem (f.app _ (K.δ 2 x)) := by
  simp only [δ_naturality_apply]
  obtain ⟨_, _, _, a, b, hx⟩ := ComposableArrows.mk₂_surjective (f.app _ x)
  rw [hx, δ₁_mk₂_eq, δ₀_mk₂_eq, δ₂_mk₂_eq]
  exact SingleObj.comp_as_mul _ a b

/-- The degenerate edges at a vertex of the nerve of `M` represent `1`. -/
@[simp]
lemma edgeElem_map (z : (nerve (SingleObj M)) _⦋0⦌) (φ : ⦋1⦌ ⟶ ⦋0⦌) :
    edgeElem ((nerve (SingleObj M)).map φ.op z) = 1 := by
  obtain rfl := Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) φ
  exact (congrArg z.map (Subsingleton.elim _ _)).trans (z.map_id 0)

/-- The edges of a constant map to the nerve of `M` represent `1`. -/
lemma edgeElem_const_app {K : SSet.{u}} (z : (nerve (SingleObj M)) _⦋0⦌) (x : K _⦋1⦌) :
    edgeElem ((const z : K ⟶ _).app _ x) = 1 :=
  edgeElem_map z _

/-- Let `H` be a homotopy from `f` to `g`, with values in the nerve of `M`. Over an edge `e` of `K`
from `x₀ = K.δ 1 e` to `x₁ = K.δ 0 e`, the square `e × Δ[1]` is the union of two triangles with a
common diagonal, which shows that the vertical edges over the endpoints of `e` satisfy
`H ({x₁} × Δ[1]) * f e = g e * H ({x₀} × Δ[1])`. -/
lemma edgeElem_homotopy {K : SSet.{u}} {f g : K ⟶ nerve (SingleObj M)} (H : SSet.Homotopy f g)
    (e : K _⦋1⦌) :
    edgeElem (H.h.app _ (verticalEdge (K.δ 0 e))) * edgeElem (f.app _ e) =
      edgeElem (g.app _ e) * edgeElem (H.h.app _ (verticalEdge (K.δ 1 e))) := by
  -- Edges of the nerve of `M` are the elements of `M` they represent.
  have hE {x y : (nerve (SingleObj M)) _⦋0⦌} (e : (nerve (SingleObj M)).Edge x y) :
      homEquiv e = edgeElem e.edge :=
    (homEquiv_apply e).trans (by simp)
  -- The vertical edges of the combinatorial homotopy are the images of the vertical edges.
  have hv (v : K _⦋0⦌) : (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy v).edge =
      H.h.app _ (verticalEdge v) := by
    refine congrArg (H.h.app _) (Prod.ext ?_ ?_)
    · exact (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map φ.op v) (Subsingleton.elim _ _)).trans
        (verticalEdge_fst v).symm
    · rw [verticalEdge_snd]
      exact (prodStdSimplex₁.nonDegenerateEquiv_snd 0).trans (by decide)
  -- The two triangles of the square `e × Δ[1]`, with their common diagonal.
  have h₁ := homEquiv_comp
    (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (Edge.mk' e))
  have h₂ := homEquiv_comp
    (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy (Edge.mk' e))
  rw [hE, hE, hE, hv, SingleObj.comp_as_mul] at h₁ h₂
  rw [← h₁] at h₂
  exact h₂.symm

end CategoryTheory.nerve

namespace CategoryTheory.SingleObj

variable (M : Type u) [Monoid M]

/-- An `n`-simplex of the nerve of `M`, that is a string of `n` composable arrows in `SingleObj M`,
is the `n`-tuple of its consecutive arrows. -/
noncomputable def composableArrowsEquiv (n : ℕ) :
    ComposableArrows (SingleObj M) n ≃ (Fin n → M) where
  toFun σ i := σ.map' i (i + 1)
  invFun g := ComposableArrows.mkOfObjOfMapSucc (fun _ ↦ star M) fun i ↦ g i
  left_inv σ := ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ by
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi]
    simp
  right_inv g := funext fun i ↦ ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i i.isLt

variable {M}

/-- The `i`-th entry of the tuple of a string of arrows in `SingleObj M` is its arrow from the
vertex `i` to the vertex `i + 1`. -/
@[simp]
theorem composableArrowsEquiv_apply {n : ℕ} (σ : ComposableArrows (SingleObj M) n) (i : Fin n) :
    composableArrowsEquiv M n σ i = σ.map' i (i + 1) := (rfl)

/-- The arrow from the vertex `i` to the vertex `i + 1` of the string of arrows in `SingleObj M`
with tuple `g` is `g i`. -/
@[simp]
theorem composableArrowsEquiv_symm_apply_map' {n : ℕ} (g : Fin n → M) (i : Fin n) :
    ((composableArrowsEquiv M n).symm g).map' i (i + 1) = g i :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i i.isLt

/-- Arrows of a string in `SingleObj M` between equal vertices are equal elements of `M`. -/
private lemma map_homOfLE_congr {n : ℕ} (σ : ComposableArrows (SingleObj M) n)
    {a b a' b' : Fin (n + 1)} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b') :
    (σ.map (homOfLE h) : M) = σ.map (homOfLE h') := by
  subst ha hb; rfl

/-- The `i`-th arrow of the `k`-th face of a string in `SingleObj M` is the arrow of the string
between the images of `i` and `i + 1` under `k.succAbove`, by definition of the faces of a nerve
(compare `CategoryTheory.nerve.δ_obj`). -/
private lemma composableArrowsEquiv_δ_apply {n : ℕ} (k : Fin (n + 2))
    (σ : ComposableArrows (SingleObj M) (n + 1)) (i : Fin n) :
    composableArrowsEquiv M n ((nerve (SingleObj M)).δ k σ) i =
      σ.map (homOfLE ((Fin.strictMono_succAbove k).monotone (Fin.castSucc_lt_succ (i := i)).le)) :=
  rfl

/-- Deleting the first vertex of a string of arrows in `SingleObj M` drops its first arrow. -/
@[simp]
theorem composableArrowsEquiv_δ_zero {n : ℕ} (σ : ComposableArrows (SingleObj M) (n + 1)) :
    composableArrowsEquiv M n ((nerve (SingleObj M)).δ 0 σ) =
      Fin.tail (composableArrowsEquiv M (n + 1) σ) := by
  funext i
  rw [composableArrowsEquiv_δ_apply]
  simp only [Fin.tail, composableArrowsEquiv_apply]
  exact map_homOfLE_congr σ _ _ (Fin.succAbove_zero_apply _) (Fin.succAbove_zero_apply _)

/-- Deleting the vertex `j + 1` of a string of arrows in `SingleObj M` composes the arrows `j` and
`j + 1` meeting there. As `f ≫ g = g * f` in `SingleObj M`, the new arrow is the product of the
later arrow with the earlier one. -/
@[simp]
theorem composableArrowsEquiv_δ_succ {n : ℕ} (j : Fin (n + 1))
    (σ : ComposableArrows (SingleObj M) (n + 1)) :
    composableArrowsEquiv M n ((nerve (SingleObj M)).δ j.succ σ) =
      Fin.contractNth j (fun a b ↦ b * a) (composableArrowsEquiv M (n + 1) σ) := by
  funext i
  rw [composableArrowsEquiv_δ_apply]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · -- Both ends of the `i`-th arrow lie before the deleted vertex.
    rw [Fin.contractNth_apply_of_lt _ _ _ _ h, composableArrowsEquiv_apply]
    exact map_homOfLE_congr σ _ _
      (Fin.succAbove_succ_of_le _ _ (Fin.le_def.2 (by rw [Fin.val_castSucc]; omega)))
      (Fin.succAbove_succ_of_le _ _ (Fin.le_def.2 (by rw [Fin.val_succ]; omega)))
  · -- The `i`-th arrow jumps over the deleted vertex, so it is a composite of two arrows.
    rw [Fin.contractNth_apply_of_eq _ _ _ _ h, composableArrowsEquiv_apply,
      composableArrowsEquiv_apply, ← SingleObj.comp_as_mul, ← Functor.map_comp]
    exact map_homOfLE_congr σ _ _
      (Fin.succAbove_succ_of_le _ _ (Fin.le_def.2 (by rw [Fin.val_castSucc]; omega)))
      (Fin.succAbove_succ_of_lt _ _ (Fin.lt_def.2 (by rw [Fin.val_succ]; omega)))
  · -- Both ends of the `i`-th arrow lie after the deleted vertex.
    rw [Fin.contractNth_apply_of_gt _ _ _ _ h, composableArrowsEquiv_apply]
    exact map_homOfLE_congr σ _ _
      (Fin.succAbove_succ_of_lt _ _ (Fin.lt_def.2 (by rw [Fin.val_castSucc]; omega)))
      (Fin.succAbove_succ_of_lt _ _ (Fin.lt_def.2 (by rw [Fin.val_succ]; omega)))

end CategoryTheory.SingleObj
