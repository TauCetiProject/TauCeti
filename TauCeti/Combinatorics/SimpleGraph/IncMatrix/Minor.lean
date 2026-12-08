/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Square minors of the oriented incidence matrix and rooted forests

Let `B` be the oriented incidence matrix of an orientation `O` of a finite simple graph `G` on
`n` vertices, and let `R` be a set of vertices. Take the square submatrix of `B` on the `n - #R`
rows off `R` and on the columns of `n - #R` chosen darts, and let `F` be the set of their edges.
Over a nontrivial commutative ring its determinant is nonzero exactly when `F` is a spanning
forest rooted at `R`, one in which every component contains exactly one vertex of `R`; since `B`
is totally unimodular it is then `1` or `-1`. So the square of the minor is `1` on the forests
rooted at `R` and `0` otherwise, over every commutative ring. This is what evaluates the
Cauchy–Binet expansion of the principal minors of the weighted Laplacian `L_w = B diag(w) Bᵀ` in
the matrix-tree theorems.

The rows are indexed by any type `ι` equivalent to the vertices off `R`, and the columns by any
map from `ι` to the chosen darts, so that the statements apply to the enumerations produced by
the Cauchy–Binet formula. A repeated dart gives a zero minor and fewer than `n - #R` edges.

## Main results

* `SimpleGraph.det_submatrix_orientedIncMatrix_ne_zero_iff`: a square minor of `B` on the rows
  off `R` is nonzero exactly when the edges of its columns form a forest rooted at `R`.
* `SimpleGraph.det_submatrix_orientedIncMatrix_sq`: its square is `1` if the edges of its columns
  form a forest rooted at `R`, and `0` otherwise.

## Implementation notes

Over an integral domain, the minor `M` is singular exactly when some nonzero `v` has
`v ᵥ* M = 0`. Extending `v` by zero on `R` to a vertex function `f`, the entry of `v ᵥ* M` at a
dart `d` is `f d.fst - f d.snd`. So `v ᵥ* M = 0` says that `f` is constant along the edges of
`F`, hence on the components of the spanning subgraph `fromEdgeSet F`. If every vertex is joined
in it to a vertex of `R`, where `f` vanishes, then `f = 0`; otherwise the indicator of a component
missing `R` is a nonzero solution. The count of `n - #R` edges then makes a forest in which every
vertex reaches `R` a rooted forest (`SimpleGraph.mem_rootedForests_iff_card`). Over an arbitrary
commutative ring, the minor is the image of the corresponding integer minor, which is `0`, `1` or
`-1` by total unimodularity.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, the proof of Theorem 4.7.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {O : TauCeti.DoubledQuiver.Orientation G}
  {K : Type*} [CommRing K] {R : Finset V} {ι : Type*} [Fintype ι]

omit [DecidableEq V] [Fintype ι] in
/-- The extension by zero of `v` along the rows `e i` off `R` vanishes on `R`. -/
private theorem extend_apply_of_mem (e : ι ≃ {x // x ∉ R}) (v : ι → K) {x : V} (hx : x ∈ R) :
    Function.extend (fun i => (e i).val) v 0 x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => (e i).property (hi ▸ hx)

omit [DecidableEq V] [Fintype ι] in
/-- The extension by zero of `v` along the rows `e i` off `R` reads `v` at `e i`. -/
private theorem extend_apply_val (e : ι ≃ {x // x ∉ R}) (v : ι → K) (i : ι) :
    Function.extend (fun i => (e i).val) v 0 (e i) = v i :=
  (Subtype.val_injective.comp e.injective).extend_apply v 0 i

omit [DecidableEq V] [Fintype ι] in
/-- Every vertex off `R` is a row `e i`. -/
private theorem exists_val_eq (e : ι ≃ {x // x ∉ R}) {x : V} (hx : x ∉ R) : ∃ i, (e i).val = x :=
  ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- The entry of `v ᵥ* M`, for the minor `M` of `B` on the rows `e i` off `R` and the columns
`g j`, is the difference along the dart `g j` of the extension of `v` by zero on `R`. -/
private theorem vecMul_submatrix_orientedIncMatrix_apply (e : ι ≃ {x // x ∉ R})
    (g : ι → O.carrier) (v : ι → K) (j : ι) :
    (v ᵥ* (G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g) j =
      Function.extend (fun i => (e i).val) v 0 (g j).val.fst -
        Function.extend (fun i => (e i).val) v 0 (g j).val.snd := by
  classical
  -- Off `R` the extension is read through `e`, and on `R` it vanishes.
  have hsum (x : V) :
      ∑ i, (if (e i).val = x then v i else 0) = Function.extend (fun i => (e i).val) v 0 x := by
    by_cases hx : x ∈ R
    · rw [extend_apply_of_mem e v hx]
      exact sum_eq_zero fun i _ => ite_eq_right fun hi : (e i).val = x => (e i).property (hi ▸ hx)
    · obtain ⟨i, rfl⟩ := exists_val_eq e hx
      rw [extend_apply_val, sum_eq_single i
        (fun i' _ hi' => ite_eq_right fun h => hi' (e.injective (Subtype.ext h))) (by simp),
        ite_eq_left rfl]
  simp only [vecMul, dotProduct, submatrix_apply, orientedIncMatrix_apply, mul_sub, mul_ite,
    mul_one, mul_zero, sum_sub_distrib, ← hsum, eq_comm]

/-- If `v ᵥ* M = 0` for the minor `M` of `B` on the rows `e i` off `R` and the columns `g j`, the
extension of `v` by zero on `R` is constant on the components of the spanning subgraph on the
edges of the darts `g j`. -/
private theorem extend_eq_of_reachable (e : ι ≃ {x // x ∉ R}) (g : ι → O.carrier) {v : ι → K}
    (hM : v ᵥ* (G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g = 0) {a b : V}
    (hab : (fromEdgeSet ((univ.image fun i => (g i).val.edge : Finset (Sym2 V)) :
      Set (Sym2 V))).Reachable a b) :
    Function.extend (fun i => (e i).val) v 0 a = Function.extend (fun i => (e i).val) v 0 b := by
  classical
  rw [reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => rfl
  | tail _ hbc ih =>
    refine ih.trans ?_
    -- An edge of the subgraph lies under a dart `g j`, along which `v ᵥ* M` is the difference.
    obtain ⟨hbc, -⟩ := (fromEdgeSet_adj _).1 hbc
    obtain ⟨j, -, hj⟩ := mem_image.1 (mem_coe.1 hbc)
    have h := congrFun hM j
    rw [vecMul_submatrix_orientedIncMatrix_apply, Pi.zero_apply, sub_eq_zero] at h
    rw [← Dart.sym2Mk_fst_snd, Sym2.eq_iff] at hj
    obtain hj | hj := hj
    · rwa [← hj.1, ← hj.2]
    · rw [← hj.1, ← hj.2, h]

open Classical in
/-- If a vertex `u` is joined to no vertex of `R` in the spanning subgraph on the edges of the
darts `g j`, the indicator of the vertices joined to `u`, read off `R` through `e`, lies in the
left kernel of the minor of `B` on the rows `e i` and the columns `g j`. -/
private theorem vecMul_indicator_eq_zero (e : ι ≃ {x // x ∉ R}) (g : ι → O.carrier) {u : V}
    (hu : ∀ r ∈ R, ¬(fromEdgeSet ((univ.image fun i => (g i).val.edge : Finset (Sym2 V)) :
      Set (Sym2 V))).Reachable u r) :
    (fun i => if (fromEdgeSet ((univ.image fun i => (g i).val.edge : Finset (Sym2 V)) :
        Set (Sym2 V))).Reachable u (e i) then (1 : K) else 0) ᵥ*
      (G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g = 0 := by
  classical
  set H := fromEdgeSet ((univ.image fun i => (g i).val.edge : Finset (Sym2 V)) : Set (Sym2 V))
  -- The extension by zero is the indicator of the vertices joined to `u`, as these avoid `R`.
  have hf (x : V) : Function.extend (fun i => (e i).val)
      (fun i => if H.Reachable u (e i) then (1 : K) else 0) 0 x =
        if H.Reachable u x then 1 else 0 := by
    by_cases hx : x ∈ R
    · rw [extend_apply_of_mem e _ hx, ite_eq_right (hu x hx)]
    · obtain ⟨i, rfl⟩ := exists_val_eq e hx
      rw [extend_apply_val]
  -- Each dart `g j` is an edge of `H`, so its two ends are joined to `u` together.
  have hdart (j : ι) : H.Adj (g j).val.fst (g j).val.snd :=
    (fromEdgeSet_adj _).2 ⟨by
      rw [Dart.sym2Mk_fst_snd]
      exact mem_coe.2 (mem_image_of_mem _ (mem_univ j)), (g j).val.adj.ne⟩
  ext j
  rw [vecMul_submatrix_orientedIncMatrix_apply, hf, hf, Pi.zero_apply,
    if_congr ⟨fun h => h.trans (hdart j).reachable, fun h => h.trans (hdart j).reachable.symm⟩
      rfl rfl, sub_self]

variable [Fintype V] [DecidableRel G.Adj]

/-- The edges of chosen darts are edges of `G`. -/
private theorem image_subset_edgeFinset (g : ι → O.carrier) :
    (univ.image fun i => (g i).val.edge) ⊆ G.edgeFinset := fun _ h => by
  obtain ⟨j, -, rfl⟩ := mem_image.1 h
  exact mem_edgeFinset.2 (g j).val.edge_mem

omit [DecidableRel G.Adj] in
/-- With `ι` equivalent to the vertices off `R`, the chosen darts `g i` lie over `n - #R` edges,
`n` the number of vertices, exactly when they are distinct. -/
private theorem card_image_add_card_eq_iff (e : ι ≃ {x // x ∉ R}) {g : ι → O.carrier} :
    #(univ.image fun i => (g i).val.edge) + #R = Fintype.card V ↔ g.Injective := by
  classical
  have hι : Fintype.card ι + #R = Fintype.card V := by
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe,
      Nat.sub_add_cancel R.card_le_univ]
  rw [← hι, add_left_inj, ← card_univ, card_image_iff, coe_univ, Set.injOn_univ]
  exact O.edge_injective.of_comp_iff g

variable [DecidableEq ι]

/-- Over an integral domain, the minor of `B` on the rows off `R` and the columns of chosen darts
is nonzero exactly when the edges of these darts form a forest rooted at `R`. -/
private theorem det_submatrix_orientedIncMatrix_ne_zero_iff_of_isDomain [IsDomain K]
    (e : ι ≃ {x // x ∉ R}) (g : ι → O.carrier) :
    ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g).det ≠ 0 ↔
      univ.image (fun i => (g i).val.edge) ∈ G.rootedForests R := by
  rw [mem_rootedForests_iff_card, card_image_add_card_eq_iff e]
  by_cases hg : g.Injective
  swap
  · -- A repeated dart gives two equal columns.
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hg
    simp only [hg, false_and, and_false, iff_false, not_not]
    exact det_zero_of_column_eq hne fun k => by simp [hij]
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  simp only [image_subset_edgeFinset, hg, true_and]
  constructor
  · -- A vertex joined to no root gives a nonzero vector in the left kernel.
    intro h
    by_contra! hu
    obtain ⟨u, hu⟩ := hu
    have huR : u ∉ R := fun huR => hu u huR .rfl
    exact h ⟨_, fun hv => by simpa using congrFun hv (e.symm ⟨u, huR⟩),
      vecMul_indicator_eq_zero e g hu⟩
  · -- A vector in the left kernel, extended by zero, vanishes on every component, as all of
    -- them meet `R`.
    rintro h ⟨v, hv, hM⟩
    refine hv (funext fun i => ?_)
    obtain ⟨r, hr, hir⟩ := h (e i)
    rw [Pi.zero_apply, ← extend_apply_val e v i]
    exact (extend_eq_of_reachable e g hM hir).trans (extend_apply_of_mem e v hr)

/-- The minors of the oriented incidence matrix over `K` are the images of those over `ℤ`, and the
latter are `0`, `1` or `-1`, the nonzero ones exactly on the forests rooted at `R`. -/
private theorem exists_det_submatrix_orientedIncMatrix_eq_cast (e : ι ≃ {x // x ∉ R})
    (g : ι → O.carrier) : ∃ s : SignType,
      (∀ K : Type*, [CommRing K] →
        ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g).det = (s : K)) ∧
      (s ≠ 0 ↔ univ.image (fun i => (g i).val.edge) ∈ G.rootedForests R) := by
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).1
    (isTotallyUnimodular_orientedIncMatrix (G := G) (O := O) ℤ) ι (fun i => (e i).val) g
  refine ⟨s, fun K _ => ?_, ?_⟩
  · rw [← orientedIncMatrix_map (R := ℤ) (Int.castRingHom K), submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hs]
    rcases s with - | - | - <;> simp
  · rw [← det_submatrix_orientedIncMatrix_ne_zero_iff_of_isDomain (K := ℤ) e g, ← hs]
    rcases s with - | - | - <;> simp

/-- **Nonsingular minors of the incidence matrix are rooted forests.** Over a nontrivial
commutative ring, the square minor of the oriented incidence matrix on the rows off `R`
(enumerated by `e`) and the columns of the chosen darts `g i` is nonzero exactly when the edges of
these darts form a spanning forest rooted at `R`. -/
theorem det_submatrix_orientedIncMatrix_ne_zero_iff [Nontrivial K] (e : ι ≃ {x // x ∉ R})
    (g : ι → O.carrier) :
    ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g).det ≠ 0 ↔
      univ.image (fun i => (g i).val.edge) ∈ G.rootedForests R := by
  obtain ⟨s, hs, hF⟩ := exists_det_submatrix_orientedIncMatrix_eq_cast e g
  rw [hs, ← hF]
  rcases s with - | - | - <;> simp

/-- **Squared minors of the incidence matrix.** Over a commutative ring, the square of the minor of
the oriented incidence matrix on the rows off `R` (enumerated by `e`) and the columns of the
chosen darts `g i` is `1` if the edges of these darts form a spanning forest rooted at `R`, and
`0` otherwise. -/
theorem det_submatrix_orientedIncMatrix_sq (e : ι ≃ {x // x ∉ R}) (g : ι → O.carrier) :
    ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) g).det ^ 2 =
      if univ.image (fun i => (g i).val.edge) ∈ G.rootedForests R then 1 else 0 := by
  obtain ⟨s, hs, hF⟩ := exists_det_submatrix_orientedIncMatrix_eq_cast e g
  rw [hs]
  split_ifs with h <;> rw [← hF] at h <;> rcases s with - | - | - <;> simp at h ⊢

end SimpleGraph
