/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Generalized
public import TauCeti.Combinatorics.SimpleGraph.RootRepresentation
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.CoordinateRoots
import TauCeti.Data.Matrix.DotProduct

/-!
# Root representations in `Dₙ` are generalized line graphs

A graph `G` has a root representation in some coordinate root system
`TauCeti.rootsD n = {±eᵢ ± eⱼ : i ≠ j} ⊆ ℚⁿ` exactly when it is isomorphic to a generalized line
graph `L(H; a)` of a finite graph `H`.

If `C` is an integer matrix with `CᵀC = A + 2I`, its columns are integral vectors of squared
length `2`, that is, vectors of `Dₙ`, with the dot products of a root representation
(`SimpleGraph.RootRepresentation.ofTransposeMulEq`). The signed incidence matrix of the petal
multigraph of `H` is such a matrix for `L(H; a)`, with one coordinate per vertex of `H` and per
petal.

Conversely, let `r` be a root representation of `G` in `Dₙ`. After changing the signs of the
coordinates at which the vectors only have entries `0` and `-1`, call a coordinate *mixed* if
some vector has entry `-1` there; then vectors with entries `1` and `-1` occur at every mixed
coordinate. Two vectors whose entries at a coordinate are opposite and nonzero agree at every
other coordinate, since their dot product is `0` or `1`. Hence all vectors that are nonzero at a
mixed coordinate `l` share their second coordinate `p`, which is not mixed: these vectors are the
two edges `e_p ± e_l` of a petal attached at `p`. The remaining vectors are `e_i + e_j` with `i`
and `j` not mixed, the edges of a graph `H` on the coordinates that are not mixed. The vectors of
`r` are exactly the columns of the signed incidence matrix of the petal multigraph `H(a)`, where
`a p` counts the petals attached at `p`. Two root representations with the same vectors represent
isomorphic graphs.

## Main results

* `SimpleGraph.RootRepresentation.ofTransposeMulEq`: the columns of an integer matrix `C` with
  `CᵀC = A + 2I` form a root representation in `Dₙ`.
* `SimpleGraph.Iso.exists_rootRepresentation_rootsD`: a graph isomorphic to a generalized line
  graph of a finite graph has a root representation in some `Dₙ`.
* `SimpleGraph.RootRepresentation.exists_iso_generalizedLineGraph`: a graph with a root
  representation in `Dₙ` is isomorphic to a generalized line graph.
* `SimpleGraph.exists_rootRepresentation_rootsD_iff`: a graph has a root representation in some
  `Dₙ` iff it is isomorphic to a generalized line graph of a finite graph `H`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010,
  Theorem 3.4.5, p. 62.
* P. J. Cameron, J.-M. Goethals, J. J. Seidel and E. E. Shult, *Line graphs, root systems, and
  elliptic geometry*, J. Algebra 43 (1976), 305–327.
* B. Braams, `lean-ASGT`, file `ASGT/LineSystemsAndSwitching/RootSystems.lean`,
  <https://github.com/bjbraams/lean-ASGT>: the statement of
  `SimpleGraph.exists_rootRepresentation_rootsD_iff` follows the one there, which has no proof; no
  proof is adapted from it.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The casts to a ring of the columns of an integer matrix `C` with `CᵀC = A + 2I` have
dot products given by the entries of `A + 2I`. -/
theorem dotProduct_intCast_of_transpose_mul_eq {ι κ : Type*}
    [Fintype ι] [Fintype κ] {α : Type*} [NonAssocRing α]
    (C : Matrix ι V ℤ) (ρ : ι ≃ κ) (hC : Cᵀ * C = G.adjMatrix ℤ + 2) (x y : V) :
    (fun k ↦ (C (ρ.symm k) x : α)) ⬝ᵥ (fun k ↦ (C (ρ.symm k) y : α)) =
      if x = y then 2 else if G.Adj x y then 1 else 0 := by
  rw [intCast_dotProduct]
  have h : (fun k ↦ C (ρ.symm k) x) ⬝ᵥ (fun k ↦ C (ρ.symm k) y) = (Cᵀ * C) x y := by
    rw [Matrix.mul_apply]
    simp only [dotProduct, transpose_apply]
    exact Equiv.sum_comp ρ.symm fun i ↦ C i x * C i y
  rw [h, hC, adjMatrix_add_two_apply]
  split_ifs <;> simp

namespace RootRepresentation

/-- **Integer factorizations of `A + 2I` give root representations in `Dₙ`.** If `CᵀC = A + 2I`
for an integer matrix `C` whose rows are identified with `Fin N` by `ρ`, then the columns of `C`
form a root representation of `G` in `D_N`. -/
def ofTransposeMulEq {R : Type*} [Fintype R] {N : ℕ} (C : Matrix R V ℤ) (ρ : R ≃ Fin N)
    (hC : Cᵀ * C = G.adjMatrix ℤ + 2) : G.RootRepresentation (rootsD N) where
  toFun x k := C (ρ.symm k) x
  mem x := mem_rootsD_iff.mpr ⟨fun k ↦ ⟨C (ρ.symm k) x, rfl⟩, by
    rw [dotProduct_intCast_of_transpose_mul_eq C ρ hC]
    simp⟩
  dotProduct_eq := dotProduct_intCast_of_transpose_mul_eq C ρ hC

/-- The vector of `x` in `ofTransposeMulEq C ρ hC` is the column of `C` at `x`, cast to `ℚ`. -/
@[simp]
theorem ofTransposeMulEq_apply {R : Type*} [Fintype R] {N : ℕ} (C : Matrix R V ℤ) (ρ : R ≃ Fin N)
    (hC : Cᵀ * C = G.adjMatrix ℤ + 2) (x : V) (k : Fin N) :
    ofTransposeMulEq C ρ hC x k = C (ρ.symm k) x :=
  (rfl)

end RootRepresentation

/-- **Generalized line graphs have root representations in `Dₙ`.** A graph isomorphic to a
generalized line graph `L(H; a)` of a finite graph `H` has a root representation in some `Dₙ`. -/
theorem Iso.exists_rootRepresentation_rootsD {W : Type*} [Finite W] {H : SimpleGraph W}
    {a : W → ℕ} (e : G ≃g H.generalizedLineGraph a) :
    ∃ n, Nonempty (G.RootRepresentation (rootsD n)) := by
  classical
  have := Fintype.ofFinite W
  -- The signed incidence columns have one coordinate per vertex of H and one per petal.
  exact ⟨_, ⟨RootRepresentation.equivOfIso e.symm (RootRepresentation.ofTransposeMulEq
    (glgIncidence H a) (Fintype.equivFin _) (glgIncidence_transpose_mul H a))⟩⟩

namespace RootRepresentation

/-! ### The forward direction -/

section Forward

variable {n : ℕ} (r : G.RootRepresentation (rootsD n))

/-- A coordinate is *mixed* for `r` if some vector of `r` has entry `-1` there. -/
private def IsMixed (k : Fin n) : Prop :=
  ∃ x, r x k = -1

/-- The coordinates that are not mixed: the vertices of the graph `H`. -/
private abbrev Coord : Type :=
  {k : Fin n // ¬IsMixed r k}

/-- The mixed coordinates: the outer ends of the petals. -/
private abbrev Petal : Type :=
  {k : Fin n // IsMixed r k}

/-- Being mixed is decided classically. -/
private noncomputable instance : DecidablePred (IsMixed r) :=
  Classical.decPred _

variable {r}

/-- A mixed coordinate is not one that is not mixed. -/
private theorem coe_petal_ne_coe_coord (l : Petal r) (w : Coord r) : (l : Fin n) ≠ w :=
  fun h ↦ w.property (h ▸ l.property)

/-- At a coordinate that is not mixed, every nonzero entry is `1`. -/
private theorem apply_eq_one_of_not_isMixed {k : Fin n} (hk : ¬IsMixed r k) {x : V}
    (hx : r x k ≠ 0) : r x k = 1 := by
  rcases apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD (r.coe_mem x) k with
    h | h | h
  exacts [(hk ⟨x, h⟩).elim, (hx h).elim, h]

/-- Two vectors with opposite nonzero entries at `l` agree away from `l`. -/
private theorem apply_eq_apply_of_apply_eq_neg {x y : V} {l : Fin n} (h : r x l = -r y l)
    (h0 : r x l ≠ 0) {k : Fin n} (hk : k ≠ l) : r x k = r y k :=
  apply_eq_of_mem_rootsD_of_apply_eq_neg (r.coe_mem x) (r.coe_mem y) (r.dotProduct_nonneg x y) h
    h0 hk

variable (hN : ∀ x k, r x k = -1 → ∃ y, r y k = 1)
include hN

/-- At a mixed coordinate `l`, all vectors that are nonzero at `l` agree away from `l`. -/
private theorem apply_eq_apply_of_isMixed {l : Fin n} (hl : IsMixed r l) {x y : V}
    (hx : r x l ≠ 0) (hy : r y l ≠ 0) {k : Fin n} (hk : k ≠ l) : r x k = r y k := by
  obtain ⟨zm, hzm⟩ := hl
  obtain ⟨zp, hzp⟩ := hN zm l hzm
  -- Compare each vector with the one of opposite sign at `l`.
  have key {u : V} (hu : r u l ≠ 0) : r u k = r zp k := by
    rcases apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD (r.coe_mem u) l with
      h | h | h
    · exact apply_eq_apply_of_apply_eq_neg (y := zp) (by rw [h, hzp]) (by rw [h]; norm_num) hk
    · exact (hu h).elim
    · exact (apply_eq_apply_of_apply_eq_neg (y := zm) (by rw [h, hzm]; norm_num)
        (by rw [h]; norm_num) hk).trans (apply_eq_apply_of_apply_eq_neg (x := zp) (y := zm)
          (by rw [hzp, hzm]; norm_num) (by rw [hzp]; norm_num) hk).symm
  rw [key hx, key hy]

/-- The second coordinate of a vector that is nonzero at a mixed coordinate is not mixed. -/
private theorem not_isMixed_of_isMixed {l : Fin n} (hl : IsMixed r l) {x : V} (hx : r x l ≠ 0)
    {p : Fin n} (hpl : p ≠ l) (hp : r x p ≠ 0) : ¬IsMixed r p := by
  intro hpm
  obtain ⟨zm, hzm⟩ := id hl
  obtain ⟨zp, hzp⟩ := hN zm l hzm
  -- Some vector `w` has the entry opposite to that of `x` at `p`.
  obtain ⟨w, hw⟩ : ∃ w, r w p = -r x p := by
    obtain ⟨wm, hwm⟩ := hpm
    obtain ⟨wp, hwp⟩ := hN wm p hwm
    rcases apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD (r.coe_mem x) p with
      h | h | h
    · exact ⟨wp, by rw [hwp, h]; norm_num⟩
    · exact (hp h).elim
    · exact ⟨wm, by rw [hwm, h]⟩
  -- Then `w` agrees at `l` with both vectors of the petal at `l`, which have opposite entries.
  have hagree {z : V} (hz : r z l ≠ 0) : r w l = r z l :=
    apply_eq_apply_of_apply_eq_neg (by rw [hw, apply_eq_apply_of_isMixed hN hl hx hz hpl])
      (by rw [hw]; exact neg_ne_zero.mpr hp) hpl.symm
  have h1 := hagree (z := zp) (by rw [hzp]; norm_num)
  have h2 := hagree (z := zm) (by rw [hzm]; norm_num)
  rw [hzp] at h1
  rw [hzm, h1] at h2
  norm_num at h2

/-- Every mixed coordinate `l` has a second coordinate, not mixed, at which some vector that is
nonzero at `l` is nonzero. -/
private theorem exists_partner (l : Petal r) : ∃ p : Coord r, ∃ x, r x l ≠ 0 ∧ r x p ≠ 0 := by
  obtain ⟨x, hx⟩ := l.property
  have hx0 : r x l ≠ 0 := by rw [hx]; norm_num
  obtain ⟨p, hpl, hp⟩ := exists_ne_apply_ne_zero_of_mem_rootsD (r.coe_mem x) l
  exact ⟨⟨p, not_isMixed_of_isMixed hN l.property hx0 hpl hp⟩, x, hx0, hp⟩

/-- The coordinate at which the petal with outer end `l` is attached. -/
private noncomputable def partner (l : Petal r) : Coord r :=
  (exists_partner hN l).choose

/-- Some vector is nonzero both at `l` and at the coordinate `partner hN l`. -/
private theorem partner_spec (l : Petal r) : ∃ x, r x l ≠ 0 ∧ r x (partner hN l) ≠ 0 :=
  (exists_partner hN l).choose_spec

/-- Every vector that is nonzero at the outer end `l` of a petal has entry `1` at the coordinate
`partner hN l`. -/
private theorem apply_partner_eq_one (l : Petal r) {x : V} (hx : r x l ≠ 0) :
    r x (partner hN l) = 1 := by
  obtain ⟨x₀, hx₀l, hx₀p⟩ := partner_spec hN l
  refine apply_eq_one_of_not_isMixed (partner hN l).property ?_
  rwa [apply_eq_apply_of_isMixed hN l.property hx hx₀l
    (coe_petal_ne_coe_coord l (partner hN l)).symm]

/-- The number of petals attached at a coordinate that is not mixed. -/
private noncomputable def petalCount (w : Coord r) : ℕ :=
  Nat.card {l : Petal r // partner hN l = w}

/-- The petals attached at `w`, numbered by `Fin (petalCount hN w)`. -/
private noncomputable def petalFinEquiv (w : Coord r) :
    Fin (petalCount hN w) ≃ {l : Petal r // partner hN l = w} :=
  (Finite.equivFin _).symm

/-- The petals, indexed as in the generalized line graph. -/
private noncomputable def petalEquiv : (Σ w : Coord r, Fin (petalCount hN w)) ≃ Petal r :=
  (Equiv.sigmaCongrRight (petalFinEquiv hN)).trans (Equiv.sigmaFiberEquiv (partner hN))

/-- The petal `⟨w, i⟩` is attached at `w`. -/
private theorem partner_petalEquiv (q : Σ w : Coord r, Fin (petalCount hN w)) :
    partner hN (petalEquiv hN q) = q.1 := by
  rw [petalEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (petalFinEquiv hN q.1 q.2).property

/-- The rows of the signed incidence matrix of the petal multigraph, identified with the
coordinates. -/
private noncomputable def rowEquiv :
    Coord r ⊕ (Σ w : Coord r, Fin (petalCount hN w)) ≃ Fin n :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (petalEquiv hN) (Equiv.refl _)).trans (Equiv.sumCompl (IsMixed r)))

/-- A row of a vertex of `H` is its coordinate. -/
private theorem rowEquiv_inl (w : Coord r) : rowEquiv hN (.inl w) = w := by
  simp [rowEquiv]

/-- A row of a petal is the coordinate of its outer end. -/
private theorem rowEquiv_inr (q : Σ w : Coord r, Fin (petalCount hN w)) :
    rowEquiv hN (.inr q) = petalEquiv hN q := by
  simp [rowEquiv]

/-- The graph on the coordinates that are not mixed whose edges are the supports of the vectors
avoiding the mixed coordinates. -/
private def coordGraph : SimpleGraph (Coord r) :=
  SimpleGraph.fromRel fun i j ↦ ∃ x, r x i ≠ 0 ∧ r x j ≠ 0

/-- Adjacency in `L(H; a)` is decided classically. -/
private noncomputable instance :
    DecidableRel (generalizedLineGraph (coordGraph (r := r)) (petalCount hN)).Adj :=
  Classical.decRel _

/-- The root representation of `L(H; a)` by the columns of the signed incidence matrix
of the petal multigraph `H(a)`. -/
private noncomputable def glgRep :
    (generalizedLineGraph coordGraph (petalCount hN)).RootRepresentation (rootsD n) :=
  ofTransposeMulEq _ (rowEquiv hN) (glgIncidence_transpose_mul _ _)

/-- The entry of a vector of `glgRep hN` at the coordinate of a row is the entry of the signed
incidence matrix in that row. -/
private theorem glgRep_rowEquiv
    (u : coordGraph.edgeSet ⊕ (Σ w : Coord r, Fin (petalCount hN w) × Bool))
    (row : Coord r ⊕ (Σ w : Coord r, Fin (petalCount hN w))) :
    glgRep hN u (rowEquiv hN row) = glgIncidence coordGraph (petalCount hN) row u := by
  simp [glgRep]

/-- The vector of an edge `ij` of `H` is `e_i + e_j`. -/
private theorem glgRep_inl {i j : Coord r} (h : s(i, j) ∈ coordGraph.edgeSet) :
    glgRep hN (.inl ⟨s(i, j), h⟩) = Pi.single (i : Fin n) 1 + Pi.single (j : Fin n) 1 := by
  funext k
  obtain ⟨row | q, rfl⟩ := (rowEquiv hN).surjective k
  · rw [glgRep_rowEquiv, rowEquiv_inl]
    simp only [glgIncidence_inl_inl, Sym2.mem_iff, Pi.add_apply, Pi.single_apply,
      Subtype.coe_inj]
    have := ((mem_edgeSet _).mp h).ne
    split_ifs <;> simp_all
  · rw [glgRep_rowEquiv, rowEquiv_inr]
    simp [coe_petal_ne_coe_coord]

/-- The vector of the edge `b` of the petal `i` at `w` is `e_w ± e_l`, where `l` is the outer end
of the petal and the sign is given by `b`. -/
private theorem glgRep_inr (w : Coord r) (i : Fin (petalCount hN w)) (b : Bool) :
    glgRep hN (.inr ⟨w, i, b⟩) =
      Pi.single (w : Fin n) 1 + Pi.single (petalEquiv hN ⟨w, i⟩ : Fin n) (if b then 1 else -1) := by
  funext k
  obtain ⟨row | ⟨w', i'⟩, rfl⟩ := (rowEquiv hN).surjective k
  · rw [glgRep_rowEquiv, rowEquiv_inl]
    simp [Pi.single_apply, (coe_petal_ne_coe_coord _ row).symm, Subtype.val_inj]
  · rw [glgRep_rowEquiv, rowEquiv_inr]
    simp only [glgIncidence_inr_inr,
      Pi.add_apply, Pi.single_apply, coe_petal_ne_coe_coord, ↓reduceIte, zero_add,
      Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff]
    by_cases hw : w' = w
    · subst hw
      simp [Fin.val_inj, Subtype.val_inj]
    · simp [hw, Subtype.val_inj]

/-- A vector nonzero at both endpoints of an edge is its incidence column. -/
private theorem apply_eq_glgRep_inl {x : V} {i j : Coord r} (h : s(i, j) ∈ coordGraph.edgeSet)
    (hxi : r x i ≠ 0) (hxj : r x j ≠ 0) : r x = glgRep hN (.inl ⟨s(i, j), h⟩) := by
  refine eq_of_mem_rootsD_of_dotProduct_eq_two (r.coe_mem x) ((glgRep hN).coe_mem _) ?_
  rw [glgRep_inl, dotProduct_add, dotProduct_single, dotProduct_single,
    apply_eq_one_of_not_isMixed i.property hxi, apply_eq_one_of_not_isMixed j.property hxj]
  norm_num

/-- The entry at the outer end of a petal determines which of its two columns equals `r x`. -/
private theorem apply_eq_glgRep_inr {x : V} (w : Coord r) (i : Fin (petalCount hN w)) (b : Bool)
    (hx : r x (petalEquiv hN ⟨w, i⟩) = if b then 1 else -1) :
    r x = glgRep hN (.inr ⟨w, i, b⟩) := by
  have hx0 : r x (petalEquiv hN ⟨w, i⟩) ≠ 0 := by rw [hx]; cases b <;> norm_num
  have hxw : r x w = 1 := by
    simpa only [partner_petalEquiv] using apply_partner_eq_one hN _ hx0
  refine eq_of_mem_rootsD_of_dotProduct_eq_two (r.coe_mem x) ((glgRep hN).coe_mem _) ?_
  rw [glgRep_inr, dotProduct_add, dotProduct_single, dotProduct_single, hxw, hx]
  cases b <;> norm_num

/-- Every vector of `L(H; a)` is a vector of `r`. -/
private theorem exists_apply_eq_glgRep
    (u : coordGraph.edgeSet ⊕ (Σ w : Coord r, Fin (petalCount hN w) × Bool)) :
    ∃ x, r x = glgRep hN u := by
  rcases u with ⟨e, he⟩ | ⟨w, i, b⟩
  · induction e using Sym2.ind with
    | mk i j =>
      obtain ⟨-, hx⟩ := (fromRel_adj _ _ _).mp ((mem_edgeSet _).mp he)
      obtain ⟨x, hxi, hxj⟩ : ∃ x, r x i ≠ 0 ∧ r x j ≠ 0 :=
        hx.elim id fun ⟨x, h₁, h₂⟩ ↦ ⟨x, h₂, h₁⟩
      exact ⟨x, apply_eq_glgRep_inl hN he hxi hxj⟩
  · -- The petal `⟨w, i⟩` has outer end `l`; take the vector with sign `b` at `l`.
    set l := petalEquiv hN ⟨w, i⟩
    obtain ⟨zm, hzm⟩ := l.property
    obtain ⟨zp, hzp⟩ := hN zm l hzm
    obtain ⟨x, hxl⟩ : ∃ x, r x l = if b then 1 else -1 := by
      cases b
      exacts [⟨zm, hzm⟩, ⟨zp, hzp⟩]
    exact ⟨x, apply_eq_glgRep_inr hN w i b hxl⟩

/-- Every vector of `r` is a vector of `L(H; a)`. -/
private theorem exists_glgRep_eq_apply (x : V) : ∃ u, glgRep hN u = r x := by
  by_cases h : ∃ l, IsMixed r l ∧ r x l ≠ 0
  · -- `x` is an edge of the petal with outer end `l`.
    obtain ⟨l, hl, hxl⟩ := h
    obtain ⟨⟨w, i⟩, hq⟩ := (petalEquiv hN).surjective ⟨l, hl⟩
    refine ⟨_, (apply_eq_glgRep_inr hN (x := x) w i (decide (r x l = 1)) ?_).symm⟩
    simp only [hq, Subtype.coe_mk]
    rcases apply_eq_neg_one_or_eq_zero_or_eq_one_of_mem_rootsD (r.coe_mem x) l with
      h | h | h
    · norm_num [h]
    · exact (hxl h).elim
    · simp [h]
  · -- `x` is the edge `e_i + e_j` of `H`.
    simp only [not_exists, not_and, not_not] at h
    obtain ⟨i, j, hij, s, t, hs, ht, hx⟩ := mem_rootsD.mp (r.coe_mem x)
    have hxi : r x i = s := by simp [hx, hij]
    have hxj : r x j = t := by simp [hx, hij.symm]
    have hs0 : r x i ≠ 0 := by rw [hxi]; rcases hs with rfl | rfl <;> norm_num
    have ht0 : r x j ≠ 0 := by rw [hxj]; rcases ht with rfl | rfl <;> norm_num
    have hi : ¬IsMixed r i := fun hm ↦ hs0 (h i hm)
    have hj : ¬IsMixed r j := fun hm ↦ ht0 (h j hm)
    have hadj : s((⟨i, hi⟩ : Coord r), ⟨j, hj⟩) ∈ coordGraph.edgeSet := (mem_edgeSet _).mpr <|
      (fromRel_adj _ _ _).mpr ⟨fun h ↦ hij (congrArg Subtype.val h), .inl ⟨x, hs0, ht0⟩⟩
    exact ⟨_, (apply_eq_glgRep_inl hN (x := x) hadj hs0 ht0).symm⟩

/-- Under the sign condition `hN`, the vectors of `r` are those of `L(H; a)`. -/
private theorem range_eq_range_glgRep : Set.range r = Set.range (glgRep hN) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact (exists_glgRep_eq_apply hN x).imp fun _ h ↦ h
  · rintro ⟨u, rfl⟩
    exact exists_apply_eq_glgRep hN u

end Forward

/-- **A root representation in `Dₙ` is a generalized line graph.** A graph with a root
representation in `Dₙ` is isomorphic to a generalized line graph `L(H; a)` of a graph `H` on
`Fin m` for some `m`. -/
theorem exists_iso_generalizedLineGraph {n : ℕ} (r : G.RootRepresentation (rootsD n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (a : Fin m → ℕ),
      Nonempty (G ≃g H.generalizedLineGraph a) := by
  classical
  -- Change the signs of the coordinates at which no vector has entry `1`.
  obtain ⟨ε, hεdef⟩ : ∃ ε : Fin n → ℚ, ∀ k, ε k = if ∃ x, r x k = 1 then 1 else -1 :=
    ⟨_, fun _ ↦ rfl⟩
  have hε (k : Fin n) : ε k = 1 ∨ ε k = -1 := by
    rw [hεdef]
    split_ifs <;> simp
  obtain ⟨r', hr'⟩ : ∃ r' : G.RootRepresentation (rootsD n), ∀ x k, r' x k = ε k * r x k :=
    ⟨r.map (ε * ·) (fun v _ w _ ↦ by
      rw [dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by rcases hε k with h | h <;> simp [h])
      (fun _ hv ↦ mul_mem_rootsD hε hv), fun x k ↦ by
        simp only [coe_map, Function.comp_apply, Pi.mul_apply]⟩
  have hN (x : V) (k : Fin n) (hx : r' x k = -1) : ∃ y, r' y k = 1 := by
    simp only [hr', hεdef] at hx ⊢
    by_cases h : ∃ y, r y k = 1
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, by simp only [show ∃ y, r y k = 1 from ⟨y, hy⟩, ↓reduceIte, hy, one_mul]⟩
    · simp only [h, ↓reduceIte] at hx
      exact (h ⟨x, by linarith⟩).elim
  let e := r'.isoOfRangeEq (glgRep hN) (range_eq_range_glgRep hN)
  -- Number the vertices of `H`.
  let f := (Fintype.equivFin (Coord r')).symm
  exact ⟨_, coordGraph.comap f, petalCount hN ∘ Iso.comap f coordGraph,
    ⟨e.trans ((Iso.comap f coordGraph).generalizedLineGraph (petalCount hN)).symm⟩⟩

end RootRepresentation

/-- **Root representations in `Dₙ` are generalized line graphs.** A graph has a root
representation in some coordinate root system `Dₙ` exactly when it is isomorphic to a
generalized line graph `L(H; a)` of a graph `H` on `Fin m` for some `m`. -/
theorem exists_rootRepresentation_rootsD_iff :
    (∃ n, Nonempty (G.RootRepresentation (rootsD n))) ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (a : Fin m → ℕ),
        Nonempty (G ≃g H.generalizedLineGraph a) :=
  ⟨fun ⟨_, ⟨r⟩⟩ ↦ r.exists_iso_generalizedLineGraph,
    fun ⟨_, _, _, ⟨e⟩⟩ ↦ e.exists_rootRepresentation_rootsD⟩

end SimpleGraph
