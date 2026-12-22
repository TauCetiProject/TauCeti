/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The join with a final vertex in the simplex category

This file defines the endofunctor `SimplexCategory.joinVertex : ⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋0⦌ = ⦋n + 1⦌` of
`SimplexCategory`, the restriction of the join `- ⊗ ⦋0⦌` of `AugmentedSimplexCategory`. It
extends a monotone map by sending the final vertex to the final vertex, so it sends the coface
and codegeneracy maps `δ i` and `σ i` to `δ i.castSucc` and `σ i.castSucc`. The inclusion
`joinVertexInl m : m ⟶ m ⋆ ⦋0⦌` and the final vertex `joinVertexInr m : ⦋0⦌ ⟶ m ⋆ ⦋0⦌` are
natural in `m` (`SimplexCategory.joinVertexInlNatTrans`,
`SimplexCategory.joinVertexInrNatTrans`), and the inclusion is split by the codegeneracy
collapsing the final vertex (`SimplexCategory.joinVertexInl_comp_σ_last`). Its conjugate
`SimplexCategory.vertexJoin : ⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌ = ⦋n + 1⦌` by the reversal `SimplexCategory.rev`
joins an initial vertex instead, sending `δ i` and `σ i` to `δ i.succ` and `σ i.succ`; the faces
and degeneracies of `vertexJoin.op ⋙ X` are computed by
`SimplicialObject.vertexJoin_op_comp_δ` and `SimplicialObject.vertexJoin_op_comp_σ`.

For a simplicial object `X`, the simplicial object `joinVertex.op ⋙ X` has as `n`-simplices the
`(n + 1)`-simplices of `X`, with simplicial operators acting on the first `n + 1` vertices and
fixing the last one: its faces and degeneracies are computed by
`SimplicialObject.joinVertex_op_comp_δ` and `SimplicialObject.joinVertex_op_comp_σ`. This is the
simplicial object containing right mapping spaces and slices of simplicial sets.

## Main definitions

* `SimplexCategory.joinVertex`: the endofunctor `⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋0⦌ = ⦋n + 1⦌` of `SimplexCategory`.
* `SimplexCategory.joinVertexInl`, `SimplexCategory.joinVertexInr`: the inclusion of `m` and of
  the final vertex into `m ⋆ ⦋0⦌`.
* `SimplexCategory.joinVertexInlNatTrans`, `SimplexCategory.joinVertexInrNatTrans`: these
  inclusions as natural transformations into `joinVertex`.
* `SimplexCategory.vertexJoin`: the endofunctor `⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌ = ⦋n + 1⦌` of `SimplexCategory`.
* `SimplexCategory.joinVertexCollapse e`: for a simplex `e : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`, the self-map
  of `⦋n⦌ ⋆ ⦋0⦌` fixing the final vertex and the vertices `i` with `e i = 0`, and sending the
  other vertices to the final vertex.
* `SimplexCategory.vertexJoinCollapse e`: its reversal, the self-map of `⦋0⦌ ⋆ ⦋n⦌` fixing the
  initial vertex and the vertices `i` with `e i = 1`, and sending the other vertices to the
  initial vertex.

## Main results

* `SimplexCategory.hom_ext_castSucc_last`, `SimplexCategory.hom_ext_zero_succ`: a map out of
  `⦋m.len + 1⦌` is determined by its values on the vertices of `m` and on the final, respectively
  initial, vertex.
* `SimplexCategory.joinVertex_map_joinVertexInr`: joining `⦋0⦌ ⟶ m ⋆ ⦋0⦌` with a final vertex gives
  the last edge of `(m ⋆ ⦋0⦌) ⋆ ⦋0⦌`.
* `SimplexCategory.joinVertexCollapse_comp_joinVertex_map`,
  `SimplexCategory.vertexJoinCollapse_comp_vertexJoin_map`: the collapses are natural in the
  simplex `e`; at the constant simplices they are the identity or factor through the joined
  vertex (`SimplexCategory.joinVertexCollapse_const_zero` and its siblings).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 (joins of simplicial sets).
-/

public section

open CategoryTheory Opposite Simplicial AugmentedSimplexCategory

namespace SimplexCategory

/-- A morphism out of `⦋m.len + 1⦌` is determined by its values on the first `m.len + 1`
vertices and on the last vertex. -/
theorem hom_ext_castSucc_last {m n : SimplexCategory} {f g : ⦋m.len + 1⦌ ⟶ n}
    (h : ∀ i : Fin (m.len + 1), f.toOrderHom i.castSucc = g.toOrderHom i.castSucc)
    (h' : f.toOrderHom (Fin.last _) = g.toOrderHom (Fin.last _)) : f = g := by
  ext i : 3
  cases i using Fin.lastCases
  exacts [h', h _]

/-- The join `m ⋆ ⦋0⦌` with a final vertex, as an endofunctor of `SimplexCategory`: the
restriction of the join `- ⊗ ⦋0⦌` of `AugmentedSimplexCategory`. It sends `⦋n⦌` to `⦋n + 1⦌` and
extends a monotone map by sending the final vertex to the final vertex. -/
-- The body of `joinVertex` is exposed so that `joinVertex.obj ⦋n⦌` is definitionally `⦋n + 1⦌`
-- downstream: the simplices of `joinVertex.op ⋙ X` are then literally simplices of `X`, so its
-- subcomplexes can be described by face and vertex conditions in `X`. The functor laws are those
-- of the join, which hold here by definitional unfolding of `tensorHom` on `.of` objects.
@[expose]
def joinVertex : SimplexCategory ⥤ SimplexCategory where
  obj m := ⦋m.len + 1⦌
  map f := tensorHomOf f (𝟙 ⦋0⦌)
  map_id m := tensor_id (WithInitial.of m) (WithInitial.of ⦋0⦌)
  map_comp {a b c} f g := (tensorHom_comp_tensorHom (x₁ := WithInitial.of a)
    (y₁ := WithInitial.of b) (z₁ := WithInitial.of c) (x₂ := WithInitial.of ⦋0⦌)
    (y₂ := WithInitial.of ⦋0⦌) (z₂ := WithInitial.of ⦋0⦌) f (𝟙 _) g (𝟙 _)).symm

@[simp]
theorem joinVertex_obj (m : SimplexCategory) : joinVertex.obj m = ⦋m.len + 1⦌ :=
  (rfl)

@[simp]
theorem joinVertex_map_castSucc {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (joinVertex.map f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  -- The general block coordinate is i.castAdd 1, definitionally i.castSucc.
  exact tensorHomOf_apply_castAdd f (𝟙 ⦋0⦌) i

@[simp]
theorem joinVertex_map_last {m n : SimplexCategory} (f : m ⟶ n) :
    (joinVertex.map f).toOrderHom (Fin.last (m.len + 1)) = Fin.last (n.len + 1) := by
  have h := tensorHomOf_apply_natAdd f (𝟙 ⦋0⦌) 0
  have hi : ((0 : Fin (0 + 1)).natAdd (m.len + 1)).cast
      (Nat.succ_add m.len (0 + 1)) = Fin.last (m.len + 1) := by
    ext
    simp
  rw [hi] at h
  exact h.trans (by ext; simp)

/-- The join with a final vertex sends the `i`-th coface map to the `i`-th coface map. -/
@[simp]
theorem joinVertex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    joinVertex.map (δ i) = δ i.castSucc :=
  hom_ext_castSucc_last (m := ⦋n⦌)
    (fun j ↦ (joinVertex_map_castSucc (δ i) j).trans Fin.castSucc_succAbove_castSucc.symm)
    ((joinVertex_map_last (δ i)).trans
      (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne).symm)

/-- The join with a final vertex sends the `i`-th codegeneracy map to the `i`-th codegeneracy
map. -/
@[simp]
theorem joinVertex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    joinVertex.map (σ i) = σ i.castSucc :=
  hom_ext_castSucc_last (m := ⦋n + 1⦌)
    (fun j ↦ (joinVertex_map_castSucc (σ i) j).trans (Fin.castSucc_predAbove_castSucc i j).symm)
    ((joinVertex_map_last (σ i)).trans Fin.predAbove_right_last.symm)

/-- The inclusion of `m` into `m ⋆ ⦋0⦌` as the face opposite to the final vertex. -/
def joinVertexInl (m : SimplexCategory) : m ⟶ joinVertex.obj m :=
  δ (Fin.last (m.len + 1))

/-- The final vertex of `m ⋆ ⦋0⦌`. -/
def joinVertexInr (m : SimplexCategory) : ⦋0⦌ ⟶ joinVertex.obj m :=
  const ⦋0⦌ ⦋m.len + 1⦌ (Fin.last _)

/-- On `⦋n⦌`, the inclusion into the join with a final vertex is the last coface map. -/
@[simp]
theorem joinVertexInl_mk (n : ℕ) : joinVertexInl ⦋n⦌ = δ (Fin.last (n + 1)) :=
  (rfl)

/-- The inclusion into the join with a final vertex sends `i` to `i.castSucc`. -/
@[simp↓]
theorem joinVertexInl_apply (m : SimplexCategory) (i : Fin (m.len + 1)) :
    (joinVertexInl m).toOrderHom i = i.castSucc :=
  Fin.succAbove_last_apply i

/-- On `⦋n⦌`, the final vertex of the join is the vertex `n + 1` of `⦋n + 1⦌`. -/
@[simp]
theorem joinVertexInr_mk (n : ℕ) : joinVertexInr ⦋n⦌ = const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) :=
  (rfl)

/-- The inclusion `m ⟶ m ⋆ ⦋0⦌` is natural in `m`. -/
@[reassoc]
theorem joinVertexInl_comp_joinVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    joinVertexInl m ≫ joinVertex.map f = f ≫ joinVertexInl n := by
  ext i : 3
  exact (congrArg (joinVertex.map f).toOrderHom (joinVertexInl_apply m i)).trans
    ((joinVertex_map_castSucc f i).trans (joinVertexInl_apply n _).symm)

/-- The join with a final vertex preserves the final vertex. -/
@[reassoc (attr := simp)]
theorem joinVertexInr_comp_joinVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    joinVertexInr m ≫ joinVertex.map f = joinVertexInr n :=
  Hom.ext_zero_left _ _ (joinVertex_map_last f)

/-- Adjoining a second final vertex to the final vertex of `m ⋆ ⦋0⦌` gives the last edge of
`(m ⋆ ⦋0⦌) ⋆ ⦋0⦌`, joining the two adjoined vertices. -/
theorem joinVertex_map_joinVertexInr (m : SimplexCategory) :
    joinVertex.map (joinVertexInr m) = mkOfSucc (Fin.last (m.len + 1)) := by
  ext i : 3
  fin_cases i
  · -- `joinVertexInr m` is by definition constant at the last vertex.
    have h : (joinVertexInr m).toOrderHom 0 = Fin.last (m.len + 1) := (rfl)
    exact (joinVertex_map_castSucc (joinVertexInr m) 0).trans
      ((congrArg Fin.castSucc h).trans (mkOfSucc_homToOrderHom_zero _).symm)
  · exact (joinVertex_map_last (joinVertexInr m)).trans
      ((mkOfSucc_homToOrderHom_one _).trans (Fin.succ_last _)).symm

/-- The inclusions `m ⟶ m ⋆ ⦋0⦌`, as a natural transformation from the identity functor to the
join with a final vertex. -/
def joinVertexInlNatTrans : 𝟭 SimplexCategory ⟶ joinVertex where
  app := joinVertexInl
  naturality _ _ f := (joinVertexInl_comp_joinVertex_map f).symm

/-- The component of `joinVertexInlNatTrans` at `m` is the inclusion `joinVertexInl m`. -/
@[simp]
theorem joinVertexInlNatTrans_app (m : SimplexCategory) :
    joinVertexInlNatTrans.app m = joinVertexInl m := by
  rw [joinVertexInlNatTrans]

/-- The final vertices `⦋0⦌ ⟶ m ⋆ ⦋0⦌`, as a natural transformation from the constant functor at
`⦋0⦌` to the join with a final vertex. -/
def joinVertexInrNatTrans : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ joinVertex where
  app := joinVertexInr
  naturality _ _ f := by simp

/-- The component of `joinVertexInrNatTrans` at `m` is the final vertex `joinVertexInr m`. -/
@[simp]
theorem joinVertexInrNatTrans_app (m : SimplexCategory) :
    joinVertexInrNatTrans.app m = joinVertexInr m := by
  rw [joinVertexInrNatTrans]

/-- The inclusion `m ⟶ m ⋆ ⦋0⦌` is split by the codegeneracy collapsing the final vertex. -/
@[simp, reassoc]
theorem joinVertexInl_comp_σ_last (m : SimplexCategory) :
    joinVertexInl m ≫ σ (Fin.last m.len) = 𝟙 m := by
  -- `m` is `⦋m.len⦌` by definition, the form in which the inclusion is `δ`.
  rw [show joinVertexInl m = δ (Fin.last (m.len + 1)) from joinVertexInl_mk m.len]
  exact δ_comp_σ_succ' (Fin.succ_last _).symm

/-- The last codegeneracy fixes the vertices before the last one. -/
@[simp]
theorem σ_last_apply_castSucc {n : ℕ} (i : Fin (n + 1)) :
    (σ (Fin.last n)).toOrderHom i.castSucc = i :=
  (congrFun (coe_σ (Fin.last n)) i.castSucc).trans Fin.predAbove_last_castSucc

/-- The last codegeneracy sends the last vertex to the last vertex. -/
@[simp]
theorem σ_last_apply_last (n : ℕ) :
    (σ (Fin.last n)).toOrderHom (Fin.last (n + 1)) = Fin.last n :=
  (congrFun (coe_σ (Fin.last n)) (Fin.last (n + 1))).trans Fin.predAbove_right_last

/-- An operator extended by a final vertex has exactly one preimage of the new final vertex. -/
@[simp]
theorem joinVertex_map_eq_last_iff {m n : SimplexCategory} (f : m ⟶ n)
    (i : Fin (m.len + 2)) :
    (joinVertex.map f).toOrderHom i = Fin.last (n.len + 1) ↔
      i = Fin.last (m.len + 1) := by
  cases i using Fin.lastCases with
  | last =>
    rw [joinVertex_map_last]
    exact iff_of_true rfl rfl
  | cast i =>
    rw [joinVertex_map_castSucc]
    exact iff_of_false (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _)

/-- The codegeneracy collapsing the final vertex commutes with maps that fix that vertex. -/
theorem joinVertex_map_comp_σ_last {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : f.toOrderHom (Fin.last m) = Fin.last n) :
    joinVertex.map f ≫ σ (Fin.last n) = σ (Fin.last m) ≫ f := by
  let α : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := joinVertex.map f
  -- Write the objects `joinVertex.obj ⦋m⦌` and `joinVertex.obj ⦋n⦌` as `⦋m + 1⦌` and `⦋n + 1⦌`.
  change α ≫ σ (Fin.last n) = σ (Fin.last m) ≫ f
  apply hom_ext_castSucc_last
  · intro i
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [show α.toOrderHom i.castSucc = (f.toOrderHom i).castSucc
      from joinVertex_map_castSucc f i]
    -- Both codegeneracies restrict to the identity on all earlier vertices.
    rw [σ_last_apply_castSucc, σ_last_apply_castSucc]
  · simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [show α.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) from joinVertex_map_last f]
    -- Both codegeneracies send the final vertex to the old last vertex.
    rw [σ_last_apply_last, σ_last_apply_last, hf]

/-- The inclusion `m ⟶ m ⋆ ⦋0⦌` is a split monomorphism. -/
instance (m : SimplexCategory) : IsSplitMono (joinVertexInl m) :=
  .mk' ⟨σ (Fin.last m.len), joinVertexInl_comp_σ_last m⟩

/-- A coface map avoiding the last vertex preserves the final vertex of the join. -/
theorem joinVertexInr_comp_δ_castSucc {n : ℕ} (i : Fin (n + 2)) :
    joinVertexInr ⦋n⦌ ≫ δ i.castSucc = joinVertexInr ⦋n + 1⦌ :=
  (congrArg _ (joinVertex_map_δ i)).symm.trans (joinVertexInr_comp_joinVertex_map (δ i))

/-- Collapsing `⦋n⦌` to its last vertex fixes the edge of `⦋n⦌ ⋆ ⦋0⦌` from that vertex to the
final vertex. -/
theorem mkOfSucc_last_comp_joinVertex_map {n : ℕ} :
    mkOfSucc (Fin.last n) ≫
        joinVertex.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ (Fin.last n)) =
      mkOfSucc (Fin.last n) := by
  ext k : 3
  fin_cases k
  · exact (joinVertex_map_castSucc (m := ⦋n⦌) (n := ⦋n⦌) _ (Fin.last n) :)
  · exact (joinVertex_map_last (m := ⦋n⦌) (n := ⦋n⦌) _ :)

/-- Collapsing `⦋n⦌` to its last vertex sends an edge between two of the first `n + 1` vertices
of `⦋n⦌ ⋆ ⦋0⦌` to the last of these vertices. -/
theorem mkOfSucc_castSucc_comp_joinVertex_map {n : ℕ} (j : Fin n) :
    mkOfSucc j.castSucc ≫
        joinVertex.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ (Fin.last n)) =
      const ⦋1⦌ ⦋n⦌ (Fin.last n) ≫ δ (Fin.last (n + 1)) := by
  ext k : 3
  fin_cases k
  · exact (joinVertex_map_castSucc (m := ⦋n⦌) (n := ⦋n⦌) _ j.castSucc :).trans (by simp [δ]; rfl)
  · exact (joinVertex_map_castSucc (m := ⦋n⦌) (n := ⦋n⦌) _ j.succ :).trans (by simp [δ]; rfl)

/-- The join `⦋0⦌ ⋆ m` with an initial vertex, as an endofunctor of `SimplexCategory`: the
conjugate of `joinVertex` by the reversal `rev`. It sends `⦋n⦌` to `⦋n + 1⦌` and extends a
monotone map by sending the initial vertex to the initial vertex. -/
-- The body is exposed so that `vertexJoin.obj ⦋n⦌` is definitionally `⦋n + 1⦌` downstream.
@[expose]
def vertexJoin : SimplexCategory ⥤ SimplexCategory :=
  rev ⋙ joinVertex ⋙ rev

@[simp]
theorem vertexJoin_obj (m : SimplexCategory) : vertexJoin.obj m = ⦋m.len + 1⦌ :=
  (rfl)

/-- The extension of `f` by an initial vertex fixes the initial vertex. -/
@[simp]
theorem vertexJoin_map_zero {m n : SimplexCategory} (f : m ⟶ n) :
    (vertexJoin.map f).toOrderHom 0 = 0 :=
  -- Reversal exchanges the initial vertex with the final vertex fixed by `joinVertex`.
  (congrArg Fin.rev (joinVertex_map_last (rev.map f))).trans (Fin.rev_last _)

/-- The extension of `f` by an initial vertex sends `i + 1` to `f i + 1`. -/
@[simp]
theorem vertexJoin_map_succ {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (vertexJoin.map f).toOrderHom i.succ = (f.toOrderHom i).succ := by
  -- Reversal exchanges the shifts `succ` and `castSucc` handled by `joinVertex`.
  refine (congrArg (fun j ↦ ((joinVertex.map (rev.map f)).toOrderHom j).rev)
    (Fin.rev_succ i)).trans
      ((congrArg Fin.rev (joinVertex_map_castSucc (rev.map f) i.rev)).trans ?_)
  rw [rev_map_apply, Fin.rev_rev]
  exact (Fin.rev_castSucc _).trans (congrArg Fin.succ (Fin.rev_rev _))

/-- A morphism out of `⦋m.len + 1⦌` is determined by its values on the initial vertex and on the
other `m.len + 1` vertices. -/
theorem hom_ext_zero_succ {m n : SimplexCategory} {f g : ⦋m.len + 1⦌ ⟶ n}
    (h₀ : f.toOrderHom 0 = g.toOrderHom 0)
    (h : ∀ i : Fin (m.len + 1), f.toOrderHom i.succ = g.toOrderHom i.succ) : f = g := by
  ext i : 3
  cases i using Fin.cases
  exacts [h₀, h _]

/-- The join with an initial vertex preserves the initial vertex. -/
@[reassoc]
theorem const_zero_comp_vertexJoin_map {x : SimplexCategory} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    const x ⦋m + 1⦌ 0 ≫ vertexJoin.map f = const x ⦋n + 1⦌ 0 :=
  (const_comp x (vertexJoin.map f) 0).trans (congrArg (const x ⦋n + 1⦌) (vertexJoin_map_zero f))

/-- The inclusion `δ 0 : m ⟶ ⦋0⦌ ⋆ m` of the face opposite to the initial vertex is natural. -/
@[reassoc]
theorem δ_zero_comp_vertexJoin_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    δ 0 ≫ vertexJoin.map f = f ≫ δ 0 := by
  ext i : 3
  exact vertexJoin_map_succ f i

/-- The join with an initial vertex sends the `i`-th coface map to the `(i + 1)`-th coface map. -/
@[simp]
theorem vertexJoin_map_δ {n : ℕ} (i : Fin (n + 2)) :
    vertexJoin.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (vertexJoin_map_zero (δ i)).trans (Fin.succ_succAbove_zero i).symm
  | succ j => exact (vertexJoin_map_succ (δ i) j).trans (Fin.succ_succAbove_succ i j).symm

/-- The join with an initial vertex sends the `i`-th codegeneracy map to the `(i + 1)`-th
codegeneracy map. -/
@[simp]
theorem vertexJoin_map_σ {n : ℕ} (i : Fin (n + 1)) :
    vertexJoin.map (σ i) = σ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (vertexJoin_map_zero (σ i)).trans (Fin.predAbove_right_zero (i := i.succ)).symm
  | succ j => exact (vertexJoin_map_succ (σ i) j).trans (Fin.succ_predAbove_succ i j).symm

/-- The monotone self-map of `Fin (n + 2)` attached to a simplex `e : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`: it
fixes the `i < n + 1` with `e i = 0` and sends the other elements to the last one. -/
private def joinVertexCollapseOrderHom {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) : Fin (n + 2) →o Fin (n + 2) where
  toFun i := if h : i = Fin.last _ then i else
    if e.toOrderHom (i.castPred h) = 0 then i else Fin.last _
  monotone' a b hab := by
    dsimp only
    by_cases hb : b = Fin.last _
    · subst hb
      split_ifs <;> exact Fin.le_last _
    · have ha : a ≠ Fin.last _ := fun ha ↦ hb (le_antisymm (Fin.le_last _) (ha ▸ hab))
      simp only [ha, hb, ↓reduceDIte]
      split_ifs with h₁ h₂ h₂
      · exact hab
      · exact Fin.le_last _
      · exact absurd (le_antisymm (h₂ ▸ e.toOrderHom.monotone
          (Fin.castPred_le_castPred_iff.2 hab)) (Fin.zero_le _)) h₁
      · exact le_rfl

/-- The self-map of `⦋n⦌ ⋆ ⦋0⦌` attached to a simplex `e : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`: it fixes the
vertices `i` of `⦋n⦌` with `e i = 0` and sends the other vertices to the final vertex. -/
def joinVertexCollapse {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    joinVertex.obj ⦋n⦌ ⟶ joinVertex.obj ⦋n⦌ :=
  SimplexCategory.Hom.mk (joinVertexCollapseOrderHom e)

/-- The final-vertex collapse fixes an uncollapsed vertex and otherwise sends it to the last
vertex. -/
@[simp]
lemma joinVertexCollapse_castSucc {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n + 1)) :
    (joinVertexCollapse e).toOrderHom i.castSucc =
      if e.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1) := by
  -- `Hom.mk` packages precisely the monotone vertex map defining the collapse.
  change joinVertexCollapseOrderHom e i.castSucc =
    if e.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1)
  by_cases h : e.toOrderHom i = 0
    <;> simp [joinVertexCollapseOrderHom, h]

/-- The final-vertex collapse fixes the last vertex. -/
@[simp]
lemma joinVertexCollapse_last {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    (joinVertexCollapse e).toOrderHom (Fin.last (n + 1)) = Fin.last (n + 1) := by
  -- `Hom.mk` packages precisely the monotone vertex map defining the collapse.
  change joinVertexCollapseOrderHom e (Fin.last (n + 1)) = Fin.last (n + 1)
  simp [joinVertexCollapseOrderHom]

/-- The collapse commutes with simplicial restriction. -/
lemma joinVertexCollapse_comp_joinVertex_map {n n' : ℕ} (f : ⦋n'⦌ ⟶ ⦋n⦌) (e : ⦋n⦌ ⟶ ⦋1⦌) :
    joinVertexCollapse (f ≫ e) ≫ joinVertex.map f = joinVertex.map f ≫ joinVertexCollapse e := by
  refine hom_ext_castSucc_last (m := ⦋n'⦌) (fun i ↦ ?_) ?_
  · -- Normalize the join object to the finite ordinal expected by the vertex extensionality
    -- lemma; rewriting `comp_toOrderHom` alone cannot match these dependent source types.
    change (joinVertex.map f).toOrderHom ((joinVertexCollapse (f ≫ e)).toOrderHom i.castSucc) =
      (joinVertexCollapse e).toOrderHom ((joinVertex.map f).toOrderHom i.castSucc)
    rw [joinVertexCollapse_castSucc, joinVertex_map_castSucc, joinVertexCollapse_castSucc]
    -- Normalize the join object to the finite ordinal expected by the vertex extensionality
    -- lemma; rewriting `comp_toOrderHom` alone cannot match these dependent source types.
    change (joinVertex.map f).toOrderHom (if e.toOrderHom (f.toOrderHom i) = 0 then _ else _) = _
    by_cases h : e.toOrderHom (f.toOrderHom i) = 0
    · simp only [h, ↓reduceIte]
      exact joinVertex_map_castSucc f i
    · simp only [h, ↓reduceIte]
      exact joinVertex_map_last f
  · have h₁ : (joinVertex.map f).toOrderHom (Fin.last (n' + 1)) = Fin.last (n + 1) :=
      joinVertex_map_last f
    -- Normalize the join object to the finite ordinal expected by the vertex extensionality
    -- lemma; rewriting `comp_toOrderHom` alone cannot match these dependent source types.
    change (joinVertex.map f).toOrderHom
        ((joinVertexCollapse (f ≫ e)).toOrderHom (Fin.last (n' + 1))) =
      (joinVertexCollapse e).toOrderHom ((joinVertex.map f).toOrderHom (Fin.last (n' + 1)))
    rw [joinVertexCollapse_last, h₁, joinVertexCollapse_last]

/-- The final-vertex collapse fixes the distinguished final vertex. -/
lemma joinVertexInr_comp_joinVertexCollapse {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    joinVertexInr ⦋n⦌ ≫ joinVertexCollapse e = joinVertexInr ⦋n⦌ := by
  rw [joinVertexInr_mk]
  exact Hom.ext_zero_left _ _ (joinVertexCollapse_last e)

/-- At time zero the final-vertex collapse is the identity. -/
@[simp]
lemma joinVertexCollapse_const_zero (n : ℕ) : joinVertexCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) =
      𝟙 _ := by
  refine hom_ext_castSucc_last (m := ⦋n⦌) (fun i ↦ ?_) (joinVertexCollapse_last _)
  exact (joinVertexCollapse_castSucc _ i).trans (by
    simp only [SimplexCategory.const_apply]
    -- Identity and constant simplex maps evaluate to their defining vertex functions.
    rfl)

/-- At time one the final-vertex collapse factors through the final vertex. -/
@[simp]
lemma joinVertexCollapse_const_one (n : ℕ) :
    joinVertexCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) =
      SimplexCategory.const _ ⦋0⦌ 0 ≫ joinVertexInr ⦋n⦌ := by
  rw [joinVertexInr_mk]
  refine hom_ext_castSucc_last (m := ⦋n⦌) (fun i ↦ ?_) (joinVertexCollapse_last _)
  exact (joinVertexCollapse_castSucc _ i).trans (by
    simp only [SimplexCategory.const_apply]
    -- Identity and constant simplex maps evaluate to their defining vertex functions.
    rfl)

/-- The self-map of `⦋0⦌ ⋆ ⦋n⦌` attached to a simplex `e : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`: it fixes the
vertices `i` of `⦋n⦌` with `e i = 1` and sends the other vertices to the initial vertex. -/
def vertexJoinCollapse {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    vertexJoin.obj ⦋n⦌ ⟶ vertexJoin.obj ⦋n⦌ :=
  rev.map (joinVertexCollapse (rev.map e))

/-- The initial-vertex collapse is obtained by reversing the final-vertex collapse. -/
lemma vertexJoinCollapse_def {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    vertexJoinCollapse e = rev.map (joinVertexCollapse (rev.map e)) :=
  (rfl)

/-- The initial-vertex collapse fixes an uncollapsed vertex and otherwise sends it to zero. -/
@[simp]
lemma vertexJoinCollapse_succ {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n + 1)) :
    (vertexJoinCollapse e).toOrderHom i.succ = if e.toOrderHom i = 1 then i.succ else 0 := by
  -- Reversal exchanges successors with the nonfinal vertices of the right-hand collapse.
  change (rev.map (joinVertexCollapse (rev.map e))).toOrderHom i.succ = _
  change ((joinVertexCollapse (rev.map e)).toOrderHom i.succ.rev).rev = _
  rw [Fin.rev_succ]
  refine (congrArg Fin.rev (joinVertexCollapse_castSucc (rev.map e) i.rev)).trans ?_
  rw [rev_map_apply, Fin.rev_rev]
  by_cases h : e.toOrderHom i = 1
  · simp only [h, show (1 : Fin 2).rev = 0 from rfl, ↓reduceIte]
    exact (Fin.rev_castSucc i.rev).trans (congrArg Fin.succ (Fin.rev_rev i))
  · have h' : (e.toOrderHom i).rev ≠ 0 := by simpa [Fin.rev_eq_iff] using h
    simp only [h, h', ↓reduceIte]
    exact Fin.rev_last _

/-- The initial-vertex collapse fixes zero. -/
@[simp]
lemma vertexJoinCollapse_zero {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) : (vertexJoinCollapse e).toOrderHom 0 =
      0 := by
  -- Reversal identifies this endpoint with the fixed final vertex.
  exact (congrArg Fin.rev (joinVertexCollapse_last (rev.map e))).trans (Fin.rev_last _)

/-- The collapse commutes with simplicial restriction. -/
lemma vertexJoinCollapse_comp_vertexJoin_map {n n' : ℕ} (f : ⦋n'⦌ ⟶ ⦋n⦌) (e : ⦋n⦌ ⟶ ⦋1⦌) :
    vertexJoinCollapse (f ≫ e) ≫ vertexJoin.map f = vertexJoin.map f ≫ vertexJoinCollapse e := by
  exact (rev.map_comp _ _).symm.trans
    ((congrArg (fun g ↦ rev.map g)
      (by simpa only [Functor.map_comp] using
        joinVertexCollapse_comp_joinVertex_map (rev.map f) (rev.map e))).trans
      (rev.map_comp _ _))

/-- The initial-vertex collapse fixes the distinguished initial vertex. -/
lemma const_zero_comp_vertexJoinCollapse {n : ℕ} (e : ⦋n⦌ ⟶ ⦋1⦌) :
    SimplexCategory.const ⦋0⦌ (vertexJoin.obj ⦋n⦌) 0 ≫ vertexJoinCollapse e =
      SimplexCategory.const ⦋0⦌ (vertexJoin.obj ⦋n⦌) 0 :=
  Hom.ext_zero_left _ _ (vertexJoinCollapse_zero e)

/-- At time one the initial-vertex collapse is the identity. -/
@[simp]
lemma vertexJoinCollapse_const_one (n : ℕ) : vertexJoinCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) =
      𝟙 _ := by
  -- Reversal exchanges the two interval endpoints.
  change rev.map (joinVertexCollapse (rev.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1))) = _
  rw [rev_map_const]
  change rev.map (joinVertexCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0)) = _
  rw [joinVertexCollapse_const_zero]
  exact rev.map_id _

/-- At time zero the initial-vertex collapse factors through the initial vertex. -/
@[simp]
lemma vertexJoinCollapse_const_zero (n : ℕ) :
    vertexJoinCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) =
      SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ (vertexJoin.obj ⦋n⦌) 0 := by
  -- The collapsing endpoint is the reverse of the final-vertex endpoint.
  change rev.map (joinVertexCollapse (rev.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0))) = _
  rw [rev_map_const]
  change rev.map (joinVertexCollapse (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1)) = _
  rw [joinVertexCollapse_const_one, joinVertexInr_mk]
  -- Normalize the joined ordinal before functoriality rewrites its composite maps.
  change rev.map (const ⦋n + 1⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) = _
  rw [Functor.map_comp, rev_map_const, rev_map_const, Fin.rev_last]
  rfl

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

variable {C : Type*} [Category* C] (X : SimplicialObject C)

/-- The faces of `joinVertex.op ⋙ X` are the faces of `X` omitting a vertex other than the last
one, so containing the last vertex. -/
theorem joinVertex_op_comp_δ {n : ℕ} (i : Fin (n + 2)) :
    δ (joinVertex.op ⋙ X) i = X.δ i.castSucc :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinVertex_map_δ i)

/-- The degeneracies of `joinVertex.op ⋙ X` are the degeneracies of `X` repeating a vertex other
than the last one. -/
theorem joinVertex_op_comp_σ {n : ℕ} (i : Fin (n + 1)) :
    σ (joinVertex.op ⋙ X) i = X.σ i.castSucc :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinVertex_map_σ i)

/-- The faces of `vertexJoin.op ⋙ X` are the faces of `X` omitting a vertex after the first one,
so containing the first vertex. -/
theorem vertexJoin_op_comp_δ {n : ℕ} (i : Fin (n + 2)) :
    δ (vertexJoin.op ⋙ X) i = X.δ i.succ :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (vertexJoin_map_δ i)

/-- The degeneracies of `vertexJoin.op ⋙ X` are the degeneracies of `X` repeating a vertex after
the first one. -/
theorem vertexJoin_op_comp_σ {n : ℕ} (i : Fin (n + 1)) :
    σ (vertexJoin.op ⋙ X) i = X.σ i.succ :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (vertexJoin_map_σ i)

end CategoryTheory.SimplicialObject
