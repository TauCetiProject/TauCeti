/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.RootRepresentation

/-!
# Generalized line graphs

The *cocktail party graph* `CP(m) = K_{m × 2}`, `SimpleGraph.cocktailPartyGraph m`, has `2m`
vertices, in `m` pairs, and two vertices are adjacent unless they lie in the same pair. The
*generalized line graph* `L(H; a)` of a graph
`H` and a function `a : W → ℕ` is the line graph of `H` together with, at each vertex `x` of `H`,
a copy of `CP(a x)` whose vertices are adjacent to the edges of `H` at `x`. It is the line graph,
with adjacency "exactly one common vertex", of the multigraph obtained from `H` by attaching
`a x` petals (pairs of parallel pendant edges) at each vertex `x`; a vertex `⟨x, i, b⟩` of
`L(H; a)` is the edge `b` of the petal `i` at `x`.

Signing the incidences of the petal edges at their outer ends gives an integer matrix `C` with
`CᵀC = A(L(H; a)) + 2I`; hence every adjacency eigenvalue of a generalized line graph is at least
`-2`.

## Main definitions

* `SimpleGraph.GeneralizedLineGraphRel H a`, `SimpleGraph.generalizedLineGraph H a`: the
  generalized line graph `L(H; a)` on `H.edgeSet ⊕ Σ x, Fin (a x) × Bool`.
* `SimpleGraph.glgIncidence H a`: the signed vertex–edge incidence matrix `C` of the petal
  multigraph.
* `SimpleGraph.generalizedLineGraphZeroIso H`, `SimpleGraph.generalizedLineGraphBotIso m`: the
  isomorphisms `L(H; 0) ≃ L(H)` and `L(K₁; m) ≃ CP(m)`.
* `SimpleGraph.Iso.generalizedLineGraph`: an isomorphism `H ≃ H'` transports `L(H; a' ∘ e)` to
  `L(H'; a')`.
* `SimpleGraph.generalizedLineGraphPetalIso`: permuting the petals at each vertex, and the two
  edges of each petal, is an automorphism of `L(H; a)`.

## Main results

* `SimpleGraph.generalizedLineGraph_adj_inl_inl`, `…_inl_inr`, `…_inr_inl`, `…_inr_inr`: the
  adjacency of `L(H; a)`.
* `SimpleGraph.glgIncidence_transpose_mul`: `CᵀC = A(L(H; a)) + 2I` over `ℤ`.
* `SimpleGraph.neg_two_le_adjEigenvalues_generalizedLineGraph`: every adjacency eigenvalue of a
  generalized line graph is at least `-2`.
* `SimpleGraph.Iso.generalizedLineGraph_apply_inl`,
  `SimpleGraph.Iso.generalizedLineGraph_apply_inr`,
  `SimpleGraph.generalizedLineGraphPetalIso_apply_inl`,
  `SimpleGraph.generalizedLineGraphPetalIso_apply_inr`,
  `SimpleGraph.generalizedLineGraphZeroIso_apply_inl`,
  `SimpleGraph.generalizedLineGraphBotIso_apply_inr`: the images of vertices under the four
  isomorphisms.
* `SimpleGraph.nonempty_iso_generalizedLineGraph`: `L(H; 0) ≅ L(H)` and `L(K₁; m) ≅ CP(m)`.
* `SimpleGraph.degree_generalizedLineGraph_inl`, `SimpleGraph.degree_generalizedLineGraph_inr`:
  the degree of an edge `xy` of `H` in `L(H; a)` is `deg x + deg y - 2 + 2a_x + 2a_y`, that of a
  petal vertex at `x` is `deg x + 2a_x - 2`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010, p. 6 and
  Definition 1.2.3, pp. 8–9.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207, 2001, §12.1, pp. 265–266.

The definitions and the two isomorphisms are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file `ASGT/LineSystemsAndSwitching/RootSystems.lean`
(`GeneralizedLineGraphRel`, `generalizedLineGraph`, `glgIncidence`, `generalizedLineGraphZeroIso`,
`generalizedLineGraphBotIso`).
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### Generalized line graphs -/

variable {W W' : Type*}

/-- The adjacency relation of the generalized line graph before symmetrization: edges of `H` as
in the line graph, a petal vertex at `x` with the edges at `x`, and two petal vertices at the same
vertex from different petals. -/
def GeneralizedLineGraphRel (H : SimpleGraph W) (a : W → ℕ) :
    H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool) → H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool) → Prop
  | .inl e, .inl e' => H.lineGraph.Adj e e'
  | .inl e, .inr p => p.1 ∈ (e : Sym2 W)
  | .inr _, .inl _ => False
  | .inr p, .inr q => p.1 = q.1 ∧ (p.2.1 : ℕ) ≠ (q.2.1 : ℕ)

/-- The **generalized line graph** `L(H; a)`: the line graph of `H` together with, at each vertex
`x`, a cocktail party graph on `2 a_x` new vertices, each joined to the edges of `H` at `x`. A
vertex `⟨x, i, b⟩` is the edge `b` of the petal `i` at `x`. -/
def generalizedLineGraph (H : SimpleGraph W) (a : W → ℕ) :
    SimpleGraph (H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool)) :=
  fromRel (GeneralizedLineGraphRel H a)

variable {H : SimpleGraph W} {a : W → ℕ}

/-- `L(H; a)` is the symmetrization of `GeneralizedLineGraphRel H a`. -/
theorem generalizedLineGraph_def (H : SimpleGraph W) (a : W → ℕ) :
    generalizedLineGraph H a = fromRel (GeneralizedLineGraphRel H a) :=
  (rfl)

/-- Two edges of `H` are adjacent in `L(H; a)` exactly when they are adjacent in the line graph
of `H`. -/
@[simp]
theorem generalizedLineGraph_adj_inl_inl {e f : H.edgeSet} :
    (generalizedLineGraph H a).Adj (.inl e) (.inl f) ↔ H.lineGraph.Adj e f := by
  rw [generalizedLineGraph_def, fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (·.symm), fun h ↦ ⟨fun he ↦ h.ne (Sum.inl.inj he), .inl h⟩⟩

/-- An edge `e` of `H` and a petal vertex at `x` are adjacent in `L(H; a)` exactly when
`x ∈ e`. -/
@[simp]
theorem generalizedLineGraph_adj_inl_inr {e : H.edgeSet} {p : Σ x : W, Fin (a x) × Bool} :
    (generalizedLineGraph H a).Adj (.inl e) (.inr p) ↔ p.1 ∈ (e : Sym2 W) := by
  rw [generalizedLineGraph_def, fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id False.elim, fun h ↦ ⟨Sum.inl_ne_inr, .inl h⟩⟩

/-- A petal vertex at `x` and an edge `e` of `H` are adjacent in `L(H; a)` exactly when
`x ∈ e`. -/
@[simp]
theorem generalizedLineGraph_adj_inr_inl {e : H.edgeSet} {p : Σ x : W, Fin (a x) × Bool} :
    (generalizedLineGraph H a).Adj (.inr p) (.inl e) ↔ p.1 ∈ (e : Sym2 W) := by
  rw [adj_comm, generalizedLineGraph_adj_inl_inr]

/-- Two petal vertices are adjacent in `L(H; a)` exactly when they sit at the same vertex of `H`
and belong to different petals. -/
@[simp]
theorem generalizedLineGraph_adj_inr_inr {p q : Σ x : W, Fin (a x) × Bool} :
    (generalizedLineGraph H a).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.1 : ℕ) ≠ (q.2.1 : ℕ) := by
  rw [generalizedLineGraph_def, fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨?_, .inl h⟩⟩
  rintro he
  cases he
  exact h.2 rfl

/-! ### The signed incidence matrix -/

section Incidence

variable [DecidableEq W]

/-- The signed vertex–edge incidence matrix of the petal multigraph `H(a)`: rows are the vertices
of `H` and the outer ends of the petals, columns the vertices of `L(H; a)`. An edge of `H` has
`1` at both ends; the edge `b` of the petal `i` at `x` has `1` at `x` and `1` or `-1`, according
to `b`, at the outer end `⟨x, i⟩`. -/
def glgIncidence (H : SimpleGraph W) (a : W → ℕ) :
    Matrix (W ⊕ (Σ x : W, Fin (a x))) (H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool)) ℤ
  | .inl v, .inl e => if v ∈ (e : Sym2 W) then 1 else 0
  | .inl v, .inr p => if v = p.1 then 1 else 0
  | .inr _, .inl _ => 0
  | .inr q, .inr p => if q.1 = p.1 ∧ (q.2 : ℕ) = (p.2.1 : ℕ) then (if p.2.2 then 1 else -1) else 0

/-- The entry of `C` at a vertex `v` of `H` and an edge `e` of `H`. -/
@[simp]
theorem glgIncidence_inl_inl (v : W) (e : H.edgeSet) :
    glgIncidence H a (.inl v) (.inl e) = if v ∈ (e : Sym2 W) then 1 else 0 :=
  (rfl)

/-- The entry of `C` at a vertex `v` of `H` and a petal edge at `x`. -/
@[simp]
theorem glgIncidence_inl_inr (v : W) (p : Σ x : W, Fin (a x) × Bool) :
    glgIncidence H a (.inl v) (.inr p) = if v = p.1 then 1 else 0 :=
  (rfl)

/-- The entry of `C` at the outer end of a petal and an edge of `H` vanishes. -/
@[simp]
theorem glgIncidence_inr_inl (q : Σ x : W, Fin (a x)) (e : H.edgeSet) :
    glgIncidence H a (.inr q) (.inl e) = 0 :=
  (rfl)

/-- The entry of `C` at the outer end `q` of a petal and a petal edge `p`: `±1` when `p` belongs
to the petal `q`, according to the edge index of `p`, and `0` otherwise. -/
@[simp]
theorem glgIncidence_inr_inr (q : Σ x : W, Fin (a x)) (p : Σ x : W, Fin (a x) × Bool) :
    glgIncidence H a (.inr q) (.inr p) =
      if q.1 = p.1 ∧ (q.2 : ℕ) = (p.2.1 : ℕ) then (if p.2.2 then 1 else -1) else 0 :=
  (rfl)

variable [Fintype W]

/-- The petal part of `CᵀC` at two petal edges: the only outer end that can meet both is that of
the petal of `p`. -/
private theorem sum_glgIncidence_inr_inr (p p' : Σ x : W, Fin (a x) × Bool) :
    ∑ q : Σ x : W, Fin (a x), glgIncidence H a (.inr q) (.inr p) *
        glgIncidence H a (.inr q) (.inr p') =
      if p.1 = p'.1 ∧ (p.2.1 : ℕ) = (p'.2.1 : ℕ) then
        (if p.2.2 then 1 else -1) * (if p'.2.2 then 1 else -1) else 0 := by
  obtain ⟨x, i, b⟩ := p
  rw [Fintype.sum_eq_single ⟨x, i⟩ fun q hq ↦ ?_]
  · simp
  · refine mul_eq_zero_of_left (ite_eq_right_iff.2 fun ⟨h₁, h₂⟩ ↦ absurd ?_ hq) _
    obtain ⟨y, j⟩ := q
    dsimp only at h₁ h₂
    subst h₁
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h₂))

/-- **The incidence identity.** For the signed incidence matrix `C` of the petal multigraph,
`CᵀC = A(L(H; a)) + 2I` over `ℤ`: the diagonal entries count the two ends of an edge, two edges
of `H` or an edge and a petal edge share at most one end, and the two edges of one petal share
both ends with opposite signs at the outer one. -/
theorem glgIncidence_transpose_mul (H : SimpleGraph W) (a : W → ℕ)
    [DecidableRel (generalizedLineGraph H a).Adj] :
    (glgIncidence H a)ᵀ * glgIncidence H a = (generalizedLineGraph H a).adjMatrix ℤ + 2 := by
  classical
  ext (e | p) (f | p')
  · -- Two edges of `H`: this is the identity `UᵀU = 2I + A(L(H))` for the unsigned incidence
    -- matrix `U` of `H`.
    have h := congrFun (congrFun (H.transpose_mul_unsignedIncMatrix ℤ) e) f
    simp only [Matrix.mul_apply, transpose_apply, unsignedIncMatrix_apply] at h
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, glgIncidence_inl_inl,
      glgIncidence_inr_inl, mul_zero, sum_const_zero, add_zero, h, Matrix.add_apply,
      adjMatrix_apply, generalizedLineGraph_adj_inl_inl, Matrix.smul_apply, Matrix.one_apply,
      Matrix.ofNat_apply, Sum.inl.injEq]
    split_ifs <;> simp
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.ofNat_apply, Sum.inl_ne_inr]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_eq_single p.1 fun x hx ↦ by simp [hx]]
    simp [Matrix.ofNat_apply, Sum.inr_ne_inl]
  · simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, glgIncidence_inl_inr,
      sum_glgIncidence_inr_inr, Matrix.add_apply, adjMatrix_apply,
      generalizedLineGraph_adj_inr_inr, Matrix.ofNat_apply, Sum.inr.injEq]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    obtain ⟨x, i, b⟩ := p
    obtain ⟨y, j, c⟩ := p'
    dsimp only
    by_cases hxy : x = y
    · subst hxy
      by_cases hij : i = j
      · subst hij
        cases b <;> cases c <;> simp
      · have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        simp [hij', hij]
    · simp [hxy, Ne.symm hxy]

omit [Fintype W] in
/-- `A(L(H; a)) + 2I` is positive semidefinite over `ℝ`: it is the Gram matrix `CᵀC` of the
columns of the signed incidence matrix. -/
theorem posSemidef_adjMatrix_generalizedLineGraph_add_two [Finite W] (H : SimpleGraph W)
    (a : W → ℕ) [DecidableRel (generalizedLineGraph H a).Adj] :
    ((generalizedLineGraph H a).adjMatrix ℝ + 2).PosSemidef := by
  have := Fintype.ofFinite W
  have h : (generalizedLineGraph H a).adjMatrix ℝ + 2 =
      ((glgIncidence H a).map (Int.castRingHom ℝ))ᴴ *
        (glgIncidence H a).map (Int.castRingHom ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul,
      glgIncidence_transpose_mul]
    ext i j
    simp [Matrix.ofNat_apply, adjMatrix_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- **Generalized line graph eigenvalues are at least `-2`.** Every adjacency eigenvalue of a
generalized line graph of a finite graph is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_generalizedLineGraph (H : SimpleGraph W) [DecidableRel H.Adj]
    (a : W → ℕ) [DecidableRel (generalizedLineGraph H a).Adj]
    (i : Fin (Fintype.card (H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool)))) :
    -2 ≤ adjEigenvalues (generalizedLineGraph H a) i :=
  (forall_neg_two_le_adjEigenvalues_iff_posSemidef _).2
    (posSemidef_adjMatrix_generalizedLineGraph_add_two H a) i

/-! ### Degrees -/

/-- The row sums of the signed incidence matrix: `deg v + 2a_v` at a vertex `v` of `H`, and
`1 - 1 = 0` at the outer end of a petal. -/
private theorem glgIncidence_mulVec_one [DecidableRel H.Adj] :
    glgIncidence H a *ᵥ (fun _ ↦ 1) =
      Sum.elim (fun v ↦ (H.degree v + 2 * a v : ℤ)) fun _ ↦ 0 := by
  ext (v | q)
  · simp only [mulVec, dotProduct, mul_one, Fintype.sum_sum_type, glgIncidence_inl_inl,
      glgIncidence_inl_inr, Sum.elim_inl]
    rw [Fintype.sum_sigma, sum_boole]
    dsimp only
    rw [Fintype.sum_eq_single v fun x hx ↦ by simp [Ne.symm hx]]
    -- The edges of `H` at `v` are its incidence set, of size `deg v`.
    have hdeg : #{e : H.edgeSet | v ∈ (e : Sym2 W)} = H.degree v := by
      rw [← card_incidenceFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
      congr 1
      ext e
      simp [mem_incidenceFinset, incidenceSet, and_comm]
    simp only [hdeg, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨x, i⟩ := q
    simp only [mulVec, dotProduct, mul_one, Fintype.sum_sum_type, glgIncidence_inr_inl,
      sum_const_zero, glgIncidence_inr_inr, zero_add, Sum.elim_inr]
    rw [Fintype.sum_eq_add ⟨x, i, true⟩ ⟨x, i, false⟩ (by simp) fun p hp ↦ ?_]
    · simp
    · obtain ⟨y, j, c⟩ := p
      refine ite_eq_right_iff.2 fun ⟨h₁, h₂⟩ ↦ ?_
      dsimp only at h₁ h₂
      subst h₁
      obtain rfl : i = j := Fin.ext h₂
      cases c <;> simp at hp

/-- The degree of a vertex `u` of `L(H; a)` plus `2` is the sum, over the ends of `u` in the petal
multigraph, of the row sums of the signed incidence matrix. -/
private theorem degree_generalizedLineGraph_add_two [DecidableRel H.Adj]
    [DecidableRel (generalizedLineGraph H a).Adj] (u : H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool)) :
    ((generalizedLineGraph H a).degree u + 2 : ℤ) =
      ∑ v : W, glgIncidence H a (.inl v) u * (H.degree v + 2 * a v) := by
  have h := congrFun (congrArg (· *ᵥ (fun _ ↦ (1 : ℤ))) (glgIncidence_transpose_mul H a)) u
  simp only [← mulVec_mulVec, glgIncidence_mulVec_one, add_mulVec, Pi.add_apply] at h
  have h₁ : ((generalizedLineGraph H a).adjMatrix ℤ *ᵥ fun _ ↦ 1) u =
      (generalizedLineGraph H a).degree u := by
    simp [adjMatrix_mulVec_apply]
  have h₂ : ((2 : Matrix (H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool))
      (H.edgeSet ⊕ (Σ x : W, Fin (a x) × Bool)) ℤ) *ᵥ fun _ ↦ 1) u = 2 := by
    simp [Matrix.ofNat_mulVec]
  rw [h₁, h₂] at h
  rw [← h]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq W] in
/-- **The degree of an edge** `xy` of `H` in `L(H; a)` is `deg x + deg y - 2 + 2a_x + 2a_y`,
stated without subtraction. -/
theorem degree_generalizedLineGraph_inl [DecidableRel H.Adj]
    [DecidableRel (generalizedLineGraph H a).Adj] (e : H.edgeSet) {x y : W}
    (he : (e : Sym2 W) = s(x, y)) :
    (generalizedLineGraph H a).degree (.inl e) + 2 =
      H.degree x + H.degree y + 2 * a x + 2 * a y := by
  classical
  have hxy : x ≠ y := by
    rintro rfl
    exact H.not_isDiag_of_mem_edgeSet (he ▸ e.property) (Sym2.mk_isDiag_iff.2 rfl)
  have h := degree_generalizedLineGraph_add_two (H := H) (a := a) (.inl e)
  rw [Fintype.sum_eq_add x y hxy fun z hz ↦ by simp [he, hz.1, hz.2]] at h
  simp only [glgIncidence_inl_inl, he, Sym2.mem_mk_left, Sym2.mem_mk_right, ↓reduceIte,
    one_mul] at h
  zify
  linear_combination h

omit [DecidableEq W] in
/-- **The degree of a petal vertex** at `x` in `L(H; a)` is `deg x + 2a_x - 2`, stated without
subtraction. -/
theorem degree_generalizedLineGraph_inr [DecidableRel H.Adj]
    [DecidableRel (generalizedLineGraph H a).Adj] (p : Σ x : W, Fin (a x) × Bool) :
    (generalizedLineGraph H a).degree (.inr p) + 2 = H.degree p.1 + 2 * a p.1 := by
  classical
  have h := degree_generalizedLineGraph_add_two (H := H) (a := a) (.inr p)
  simp only [glgIncidence_inl_inr, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte] at h
  exact_mod_cast h

end Incidence

/-! ### Isomorphisms -/

/-- A generalized line graph with `a = 0` is the line graph: there are no petal vertices. -/
def generalizedLineGraphZeroIso (H : SimpleGraph W) :
    generalizedLineGraph H 0 ≃g H.lineGraph where
  toEquiv := @Equiv.sumEmpty _ _ ⟨fun ⟨_, i, _⟩ ↦ Fin.elim0 i⟩
  map_rel_iff' {u v} := by
    rcases u with u | ⟨_, i, _⟩
    · rcases v with v | ⟨_, j, _⟩
      · exact generalizedLineGraph_adj_inl_inl.symm
      · exact Fin.elim0 j
    · exact Fin.elim0 i

/-- `L(H; 0) ≃g L(H)` sends an edge of `H` to itself. -/
@[simp]
theorem generalizedLineGraphZeroIso_apply_inl (H : SimpleGraph W) (e : H.edgeSet) :
    generalizedLineGraphZeroIso H (.inl e) = e :=
  (rfl)

/-- The generalized line graph of the one-vertex graph with `m` petals is the cocktail party
graph `CP(m)`: the vertex `⟨(), i, b⟩` corresponds to `(i, b)`, with `Bool ≃ Fin 2`. -/
def generalizedLineGraphBotIso (m : ℕ) :
    generalizedLineGraph (⊥ : SimpleGraph Unit) (fun _ ↦ m) ≃g cocktailPartyGraph m where
  toEquiv := (@Equiv.emptySum _ _ ⟨fun e ↦ by simpa using e.property⟩).trans
    ((Equiv.uniqueSigma fun _ : Unit ↦ Fin m × Bool).trans
      (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm))
  map_rel_iff' {u v} := by
    rcases u with ⟨e, he⟩ | ⟨⟨⟩, i, b⟩
    · simp at he
    rcases v with ⟨e, he⟩ | ⟨⟨⟩, j, c⟩
    · simp at he
    simp [Fin.val_inj, Equiv.uniqueSigma_apply]

/-- `L(K₁; m) ≃g CP(m)` sends the vertex `⟨(), i, b⟩` to `(i, b)`, with `Bool ≃ Fin 2`. -/
@[simp]
theorem generalizedLineGraphBotIso_apply_inr (m : ℕ) (i : Fin m) (b : Bool) :
    generalizedLineGraphBotIso m (.inr ⟨(), i, b⟩) = (i, finTwoEquiv.symm b) :=
  (rfl)

/-- **Two special cases.** A generalized line graph with `a = 0` is the line graph, and that of
the one-vertex graph with `a = m` is the cocktail party graph `CP(m)`. -/
theorem nonempty_iso_generalizedLineGraph (H : SimpleGraph W) (m : ℕ) :
    Nonempty (generalizedLineGraph H 0 ≃g H.lineGraph) ∧
      Nonempty (generalizedLineGraph (⊥ : SimpleGraph Unit) (fun _ ↦ m) ≃g
        cocktailPartyGraph m) :=
  ⟨⟨generalizedLineGraphZeroIso H⟩, ⟨generalizedLineGraphBotIso m⟩⟩

/-- An isomorphism `e : H ≃g H'` induces an isomorphism `L(H; a' ∘ e) ≃g L(H'; a')`: edges go to
their images, and the petals at `x` to the petals at `e x`. -/
def Iso.generalizedLineGraph {H' : SimpleGraph W'} (e : H ≃g H') (a' : W' → ℕ) :
    H.generalizedLineGraph (a' ∘ e) ≃g H'.generalizedLineGraph a' where
  toEquiv := e.lineGraph.toEquiv.sumCongr
    (e.toEquiv.sigmaCongrLeft (β := fun y ↦ Fin (a' y) × Bool))
  map_rel_iff' {u v} := by
    rcases u with u | ⟨x, i, b⟩ <;> rcases v with v | ⟨y, j, c⟩
    · simpa using e.lineGraph.map_rel_iff
    · simp [Iso.lineGraph, Copy.lineGraph, Copy.toLineGraphEmbedding, Sym2.mem_map]
    · simp [Iso.lineGraph, Copy.lineGraph, Copy.toLineGraphEmbedding, Sym2.mem_map]
    · simp

/-- `L(H; a' ∘ e) ≃g L(H'; a')` sends an edge of `H` to its image under `e`. -/
@[simp]
theorem Iso.generalizedLineGraph_apply_inl {H' : SimpleGraph W'} (e : H ≃g H') (a' : W' → ℕ)
    (f : H.edgeSet) : e.generalizedLineGraph a' (.inl f) = .inl (e.lineGraph f) :=
  (rfl)

/-- `L(H; a' ∘ e) ≃g L(H'; a')` sends a petal vertex at `x` to the same petal vertex at `e x`. -/
@[simp]
theorem Iso.generalizedLineGraph_apply_inr {H' : SimpleGraph W'} (e : H ≃g H') (a' : W' → ℕ)
    (p : Σ x : W, Fin (a' (e x)) × Bool) :
    e.generalizedLineGraph a' (.inr p) = .inr ⟨e p.1, p.2⟩ :=
  (rfl)

/-- Permuting the petals at each vertex, and the two edges of each petal, is an automorphism of
`L(H; a)`: the vertex `⟨x, i, b⟩` goes to `⟨x, σ x i, τ x i b⟩`. -/
def generalizedLineGraphPetalIso (σ : ∀ x, Equiv.Perm (Fin (a x)))
    (τ : ∀ x, Fin (a x) → Equiv.Perm Bool) :
    H.generalizedLineGraph a ≃g H.generalizedLineGraph a where
  toEquiv := (Equiv.refl _).sumCongr
    (Equiv.sigmaCongrRight fun x ↦ Equiv.prodShear (σ x) (τ x))
  map_rel_iff' {u v} := by
    rcases u with u | ⟨x, i, b⟩ <;> rcases v with v | ⟨y, j, c⟩
    · simp
    · simp
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaCongrRight_apply,
        Equiv.prodShear_apply, generalizedLineGraph_adj_inr_inr]
      refine and_congr_right fun h ↦ ?_
      subst h
      simp only [ne_eq, Fin.val_inj, (σ x).injective.eq_iff]

/-- The petal automorphism fixes the edges of `H`. -/
@[simp]
theorem generalizedLineGraphPetalIso_apply_inl (σ : ∀ x, Equiv.Perm (Fin (a x)))
    (τ : ∀ x, Fin (a x) → Equiv.Perm Bool) (f : H.edgeSet) :
    generalizedLineGraphPetalIso σ τ (.inl f) = .inl f :=
  (rfl)

/-- The petal automorphism sends the vertex `⟨x, i, b⟩` to `⟨x, σ x i, τ x i b⟩`. -/
@[simp]
theorem generalizedLineGraphPetalIso_apply_inr (σ : ∀ x, Equiv.Perm (Fin (a x)))
    (τ : ∀ x, Fin (a x) → Equiv.Perm Bool) (x : W) (i : Fin (a x)) (b : Bool) :
    generalizedLineGraphPetalIso (H := H) σ τ (.inr ⟨x, i, b⟩) = .inr ⟨x, σ x i, τ x i b⟩ :=
  (rfl)

end SimpleGraph
