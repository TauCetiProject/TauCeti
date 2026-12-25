/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Grading.Collapsed
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain

/-!
# The collapsed bigrading of the unblocked grid complex `GC⁻` of a link

`Grading/Collapsed.lean` defines the collapsed Alexander grading
`A(x) = (M_O(x) - M_X(x)) / 2 - (n - ℓ) / 2` of a grid state of a diagram presenting an
`ℓ`-component link, an integer for every `ℓ`. This file extends the (`O`-Maslov, collapsed
Alexander) bigrading to the unblocked grid complex `GC⁻` of an arbitrary grid diagram, with the
same conventions as the bigrading `OddComponentGridDiagram.bigradedChainMinusGrading` of a diagram
with an odd number of components: each variable `V_c` has bidegree `(-2, -1)`, so the basis
element `V^e · x` has bidegree

`(M_O(x) - 2 |e|, A(x) - |e|)`

(`GridDiagram.collapsedMonomialBidegree`), and the unblocked differential has bidegree `(-1, 0)`
(`GridDiagram.unblockedDifferential_mem_collapsedBigradedChainMinusPiece`). Unlike the
knot-normalized bigrading, this one needs no hypothesis on the number of link components, which is
what the grid homology of a link with an even number of components is graded by.

For a diagram with an odd number `ℓ` of components the collapsed bigrading is the knot-normalized
one shifted by `(0, (ℓ - 1) / 2)`
(`OddComponentGridDiagram.collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece`), and for
a knot the two coincide (`GridDiagram.IsKnot.collapsedBigradedChainMinusPiece_eq`).

The pieces and the internal grading are the instance `deg = collapsedMonomialBidegree` of the
grading of `GC⁻` by monomial degrees, `GridChainMinus.monomialDegreeGrading`.

## Main definitions

* `TauCeti.GridDiagram.collapsedMonomialBidegree`: the collapsed bidegree of the basis element
  `V^e · x` of `GC⁻`.
* `TauCeti.GridDiagram.collapsedBigradedChainMinusPiece`: the homogeneous piece of `GC⁻` in one
  collapsed bidegree.
* `TauCeti.GridDiagram.collapsedBigradedChainMinusGrading`: the bundled collapsed bigrading.

## Main results

* `TauCeti.GridDiagram.collapsedAlexander_sub_card_OColumns`: a rectangle counted by `∂⁻` preserves
  the collapsed Alexander grading once its weight `V^{O(r)}` is charged `-1` per variable.
* `TauCeti.GridDiagram.unblockedDifferential_mem_collapsedBigradedChainMinusPiece`: the unblocked
  grid differential has collapsed bidegree `(-1, 0)`.
* `TauCeti.GridDiagram.monomial_smul_mem_collapsedBigradedChainMinusPiece` and
  `TauCeti.GridDiagram.X_smul_mem_collapsedBigradedChainMinusPiece`: the variable `V_c` has
  bidegree `(-2, -1)`; multiplication by it also reflects homogeneity
  (`TauCeti.GridDiagram.X_smul_mem_collapsedBigradedChainMinusPiece_iff`).
* `TauCeti.GridDiagram.isInternal_collapsedBigradedChainMinusPiece`: `GC⁻` is the internal direct
  sum of its collapsed homogeneous pieces, each finitely generated over the coefficient ring.
* `TauCeti.GridDiagram.support_decompose_collapsedBigradedChainMinusGrading_subset`: every monomial
  of a collapsed homogeneous component of a chain is a monomial of the chain.
* `TauCeti.GridDiagram.matrixMap_mem_collapsedBigradedChainMinusPiece_add`: a renamed matrix map,
  such as the comparison map of a grid move, shifts the collapsed bidegree by `δ` when each of its
  weighted transitions does.
* `TauCeti.OddComponentGridDiagram.collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece`
  and `TauCeti.GridDiagram.IsKnot.collapsedBigradedChainMinusPiece_eq`: comparison with the
  knot-normalized bigrading.
* `TauCeti.OddComponentGridDiagram.matrixMap_mem_bigradedChainMinusPiece_add`: the
  knot-normalized form of the renamed matrix map statement, derived from the collapsed one.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2: the collapsed grid complex of a link and its bigrading.
-/

public section

namespace TauCeti

open MvPolynomial

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) {x y : GridState n}

/-- The collapsed Alexander grading is unchanged across a rectangle counted by `∂⁻`, once its
weight `V^{O(r)}` is charged `-1` per variable: a rectangle with no `X`-marking raises the grading
by the number of `O`-markings it covers. -/
theorem collapsedAlexander_sub_card_OColumns {r : GridRectangleBetween x y}
    (hr : Disjoint r.toGridRectangle.coveredSquares G.XSet) :
    G.collapsedAlexander y - ((G.OColumns r.toGridRectangle).card : ℤ) =
      G.collapsedAlexander x := by
  have h := G.collapsedAlexander_sub_collapsedAlexander_eq_card_sub_card r
  rw [Finset.disjoint_iff_inter_eq_empty.mp hr.symm, Finset.card_empty, Nat.cast_zero,
    ← G.card_OColumns] at h
  omega

/-! ### The collapsed bidegree of a monomial generator -/

/-- The collapsed bidegree of the basis element `V^e · x` of the unblocked grid chain module
`GC⁻`.

Each variable `V_c` sits in `O`-Maslov degree `-2` and collapsed Alexander degree `-1`, so the
exponent vector `e` shifts the collapsed bidegree of the grid state `x` by `-|e|` times `(2, 1)`,
for `|e|` the total degree of `e`. -/
def collapsedMonomialBidegree (x : GridState n) (e : Fin n →₀ ℕ) : ℤ × ℤ :=
  G.collapsedBidegree x - (2 * (e.degree : ℤ), (e.degree : ℤ))

/-- The `O`-Maslov component of the collapsed bidegree of `V^e · x`. -/
@[simp]
theorem collapsedMonomialBidegree_fst (x : GridState n) (e : Fin n →₀ ℕ) :
    (G.collapsedMonomialBidegree x e).fst = G.maslovOℤ x - 2 * (e.degree : ℤ) := by
  rw [collapsedMonomialBidegree, Prod.fst_sub, collapsedBidegree_fst]

/-- The collapsed Alexander component of the collapsed bidegree of `V^e · x`. -/
@[simp]
theorem collapsedMonomialBidegree_snd (x : GridState n) (e : Fin n →₀ ℕ) :
    (G.collapsedMonomialBidegree x e).snd = G.collapsedAlexander x - (e.degree : ℤ) := by
  rw [collapsedMonomialBidegree, Prod.snd_sub, collapsedBidegree_snd]

/-- A grid-state generator carries the collapsed bidegree of its state. -/
@[simp]
theorem collapsedMonomialBidegree_zero (x : GridState n) :
    G.collapsedMonomialBidegree x 0 = G.collapsedBidegree x := by
  rw [collapsedMonomialBidegree]
  simp

/-- Multiplying the basis element `V^e · x` by the squarefree monomial `∏_{c ∈ S} V_c` and passing
to the state `y` lowers the collapsed bidegree by `δ` when the `O`-Maslov and collapsed Alexander
gradings of `y`, charged `-2` and `-1` per variable, lie `δ` below those of `x`. -/
theorem collapsedMonomialBidegree_add_sum_eq_sub (δ : ℤ × ℤ) {S : Finset (Fin n)}
    (hM : G.maslovOℤ y - 2 * (S.card : ℤ) = G.maslovOℤ x - δ.fst)
    (hA : G.collapsedAlexander y - (S.card : ℤ) = G.collapsedAlexander x - δ.snd)
    (e : Fin n →₀ ℕ) :
    G.collapsedMonomialBidegree y (e + ∑ c ∈ S, Finsupp.single c 1) =
      G.collapsedMonomialBidegree x e - δ := by
  rw [← collapsedBidegree_fst, ← collapsedBidegree_fst] at hM
  rw [← collapsedBidegree_snd, ← collapsedBidegree_snd] at hA
  simpa only [collapsedMonomialBidegree] using
    GridChainMinus.sub_two_mul_degree_add_sum_single δ hM hA e

/-- Multiplying the basis element `V^e · x` by the weight of a rectangle counted by `∂⁻` and
passing to the rectangle's target lowers the collapsed bidegree by `(1, 0)`. This is the whole
content of the statement that `∂⁻` has collapsed bidegree `(-1, 0)`. -/
theorem collapsedMonomialBidegree_add_of_mem_unblockedRectangles
    {r : GridRectangleBetween x y} (hr : r ∈ G.unblockedRectangles x y) (e : Fin n →₀ ℕ) :
    G.collapsedMonomialBidegree y
        (e + ∑ c ∈ G.OColumns r.toGridRectangle, Finsupp.single c 1) =
      G.collapsedMonomialBidegree x e - (1, 0) := by
  have hM := G.maslovOℤ_sub_two_mul_card_OColumns (G.isEmpty_of_mem_unblockedRectangles hr)
  have hA := G.collapsedAlexander_sub_card_OColumns (G.disjoint_XSet_of_mem_unblockedRectangles hr)
  exact G.collapsedMonomialBidegree_add_sum_eq_sub (1, 0) hM (hA.trans (sub_zero _).symm) e

/-- Only finitely many monomial generators `V^e · x` have a given collapsed bidegree: the state
ranges over a finite set, and the collapsed Alexander component fixes the total degree of `e`. -/
theorem finite_state_exponent_of_collapsedMonomialBidegree_eq (g : ℤ × ℤ) :
    {ix : Σ _ : GridState n, Fin n →₀ ℕ |
      G.collapsedMonomialBidegree ix.fst ix.snd = g}.Finite :=
  (GridChainMinus.finite_state_exponent_of_sub_degree_eq G.collapsedAlexander g.snd).subset
    fun ix (hix : G.collapsedMonomialBidegree _ _ = g) ↦
      (G.collapsedMonomialBidegree_snd ix.fst ix.snd).symm.trans (congrArg Prod.snd hix)

/-! ### The homogeneous pieces of `GC⁻` -/

/-- The homogeneous piece of the unblocked grid chain module `GC⁻` in collapsed bidegree `g`: the
chains all of whose monomials `V^e · x` have collapsed bidegree `g`.

The variables move the bidegree, so this is a submodule over the coefficient ring `R` only, not
over `R[V₀, …, V_{n-1}]`. -/
noncomputable def collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R] (g : ℤ × ℤ) :
    Submodule R (GridChainMinus R n) :=
  GridChainMinus.monomialDegreePiece R G.collapsedMonomialBidegree g

/-- The collapsed chain piece is the monomial-degree piece for `collapsedMonomialBidegree`. -/
theorem collapsedBigradedChainMinusPiece_eq_monomialDegreePiece (R : Type*) [CommSemiring R]
    (g : ℤ × ℤ) :
    G.collapsedBigradedChainMinusPiece R g =
      GridChainMinus.monomialDegreePiece R G.collapsedMonomialBidegree g := by
  rw [collapsedBigradedChainMinusPiece]

/-- Each collapsed homogeneous piece of `GC⁻` is finitely generated over the ground semiring. -/
instance finite_collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R] (g : ℤ × ℤ) :
    Module.Finite R (G.collapsedBigradedChainMinusPiece R g) :=
  GridChainMinus.finite_monomialDegreePiece R
    (G.finite_state_exponent_of_collapsedMonomialBidegree_eq g)

/-- A chain of `GC⁻` is homogeneous of collapsed bidegree `g` exactly when every monomial
occurring in it has collapsed bidegree `g`. -/
@[simp]
theorem mem_collapsedBigradedChainMinusPiece {R : Type*} [CommSemiring R] {g : ℤ × ℤ}
    {c : GridChainMinus R n} :
    c ∈ G.collapsedBigradedChainMinusPiece R g ↔
      ∀ x : GridState n, ∀ e ∈ (c x).support, G.collapsedMonomialBidegree x e = g :=
  GridChainMinus.mem_monomialDegreePiece

/-- A monomial multiple of a single grid-state generator is homogeneous of its own collapsed
bidegree. -/
theorem single_monomial_mem_collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R]
    (x : GridState n) (e : Fin n →₀ ℕ) (a : R) :
    (Finsupp.single x (monomial e a) : GridChainMinus R n) ∈
      G.collapsedBigradedChainMinusPiece R (G.collapsedMonomialBidegree x e) :=
  GridChainMinus.single_monomial_mem_monomialDegreePiece R G.collapsedMonomialBidegree x e a

/-- A grid-state generator of `GC⁻` is homogeneous of the collapsed bidegree of its state. -/
theorem single_one_mem_collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R]
    (x : GridState n) :
    (Finsupp.single x 1 : GridChainMinus R n) ∈
      G.collapsedBigradedChainMinusPiece R (G.collapsedBidegree x) := by
  have h := G.single_monomial_mem_collapsedBigradedChainMinusPiece R x 0 (1 : R)
  rwa [collapsedMonomialBidegree_zero, monomial_zero', C_1] at h

/-- **The unblocked grid differential has collapsed bidegree `(-1, 0)`**: it drops the
`O`-Maslov grading by one and preserves the collapsed Alexander grading. -/
theorem unblockedDifferential_mem_collapsedBigradedChainMinusPiece {R : Type*} [CommSemiring R]
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    G.unblockedDifferential R c ∈ G.collapsedBigradedChainMinusPiece R (g - (1, 0)) :=
  G.unblockedDifferential_mem_monomialDegreePiece (φ := (· - (1, 0)))
    (fun _ _ _ hr e ↦ G.collapsedMonomialBidegree_add_of_mem_unblockedRectangles hr e) hc

/-- The unblocked grid differential maps each collapsed homogeneous piece of `GC⁻` into the piece
one lower in the `O`-Maslov grading. -/
theorem map_unblockedDifferential_collapsedBigradedChainMinusPiece_le (R : Type*)
    [CommSemiring R] (g : ℤ × ℤ) :
    Submodule.map ((G.unblockedDifferential R).restrictScalars R)
        (G.collapsedBigradedChainMinusPiece R g) ≤
      G.collapsedBigradedChainMinusPiece R (g - (1, 0)) := by
  rintro _ ⟨c, hc, rfl⟩
  exact G.unblockedDifferential_mem_collapsedBigradedChainMinusPiece hc

/-- **A monomial of the polynomial ring has collapsed bidegree `-|d|` times `(2, 1)`**:
multiplying a homogeneous chain of `GC⁻` by `V^d` lowers its `O`-Maslov grading by `2 |d|` and
its collapsed Alexander grading by `|d|`. -/
theorem monomial_smul_mem_collapsedBigradedChainMinusPiece {R : Type*} [CommSemiring R]
    (d : Fin n →₀ ℕ) (a : R) {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    (monomial d a : MvPolynomial (Fin n) R) • c ∈
      G.collapsedBigradedChainMinusPiece R (g - (2 * (d.degree : ℤ), (d.degree : ℤ))) :=
  GridChainMinus.monomial_smul_mem_monomialDegreePiece d a
    (φ := (· - (2 * (d.degree : ℤ), (d.degree : ℤ))))
    (fun x e ↦ by
      simpa only [collapsedMonomialBidegree] using
        GridChainMinus.sub_two_mul_degree_add_left _ d e) hc

/-- **The variable `V_c` has collapsed bidegree `(-2, -1)`**: multiplying a homogeneous chain of
`GC⁻` by a polynomial variable lowers its `O`-Maslov grading by two and its collapsed Alexander
grading by one. -/
theorem X_smul_mem_collapsedBigradedChainMinusPiece {R : Type*} [CommSemiring R] (i : Fin n)
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) • c ∈
      G.collapsedBigradedChainMinusPiece R (g - (2, 1)) := by
  have h := G.monomial_smul_mem_collapsedBigradedChainMinusPiece (Finsupp.single i 1) (1 : R) hc
  rwa [Finsupp.degree_single, Nat.cast_one, mul_one, ← MvPolynomial.X] at h

-- Use this equivalence for explicit rewriting: simp expands membership and variable support
-- first, so its left-hand side is not in simp normal form.
/-- Multiplication by a variable reflects collapsed homogeneity as well as lowering the collapsed
bidegree by `(2, 1)`. -/
theorem X_smul_mem_collapsedBigradedChainMinusPiece_iff {R : Type*} [CommSemiring R] (i : Fin n)
    {g : ℤ × ℤ} {c : GridChainMinus R n} :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) • c ∈
        G.collapsedBigradedChainMinusPiece R (g - (2, 1)) ↔
      c ∈ G.collapsedBigradedChainMinusPiece R g :=
  GridChainMinus.X_smul_mem_monomialDegreePiece_iff i (φ := (· - (2, 1))) sub_left_injective
    fun x e ↦ by
      simpa only [collapsedMonomialBidegree, Finsupp.degree_single, Nat.cast_one, mul_one] using
        GridChainMinus.sub_two_mul_degree_add_left _ (Finsupp.single i 1) e

/-! ### `GC⁻` is the direct sum of its collapsed homogeneous pieces -/

/-- The collapsed homogeneous pieces of `GC⁻` span it. -/
theorem iSup_collapsedBigradedChainMinusPiece_eq_top (R : Type*) [CommSemiring R] :
    ⨆ g : ℤ × ℤ, G.collapsedBigradedChainMinusPiece R g = ⊤ :=
  GridChainMinus.iSup_monomialDegreePiece_eq_top R G.collapsedMonomialBidegree

/-- The collapsed homogeneous pieces of `GC⁻` are independent: every monomial of a chain has
exactly one collapsed bidegree. -/
theorem iSupIndep_collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R] :
    iSupIndep (G.collapsedBigradedChainMinusPiece R) :=
  GridChainMinus.iSupIndep_monomialDegreePiece R G.collapsedMonomialBidegree

/-- **The unblocked grid chain module of a link is bigraded**: `GC⁻` is the internal direct sum
of its collapsed homogeneous pieces, for any number of link components. -/
theorem isInternal_collapsedBigradedChainMinusPiece (R : Type*) [CommRing R] :
    DirectSum.IsInternal (G.collapsedBigradedChainMinusPiece R) :=
  GridChainMinus.isInternal_monomialDegreePiece R G.collapsedMonomialBidegree

/-- The internal (`O`-Maslov, collapsed Alexander) grading of the unblocked chain module `GC⁻`. -/
noncomputable def collapsedBigradedChainMinusGrading (R : Type*) [CommRing R] :
    InternalGrading R (GridChainMinus R n) (ℤ × ℤ) :=
  GridChainMinus.monomialDegreeGrading R G.collapsedMonomialBidegree

/-- The collapsed grading of `GC⁻` is the grading by the collapsed bidegree of monomials. -/
theorem collapsedBigradedChainMinusGrading_eq_monomialDegreeGrading (R : Type*) [CommRing R] :
    G.collapsedBigradedChainMinusGrading R =
      GridChainMinus.monomialDegreeGrading R G.collapsedMonomialBidegree :=
  (rfl)

/-- The pieces of the bundled collapsed grading are the collapsed homogeneous pieces. -/
@[simp]
theorem collapsedBigradedChainMinusGrading_piece (R : Type*) [CommRing R] (g : ℤ × ℤ) :
    (G.collapsedBigradedChainMinusGrading R).piece g = G.collapsedBigradedChainMinusPiece R g :=
  GridChainMinus.monomialDegreeGrading_piece R _ g

/-- Each piece of the bundled collapsed grading of `GC⁻` is finitely generated over the ground
ring. -/
instance finite_collapsedBigradedChainMinusGrading_piece (R : Type*) [CommRing R] (g : ℤ × ℤ) :
    Module.Finite R ((G.collapsedBigradedChainMinusGrading R).piece g) := by
  rw [collapsedBigradedChainMinusGrading_piece]
  infer_instance

/-- Every monomial of a collapsed homogeneous component of a chain of `GC⁻` is a monomial of the
chain. -/
theorem support_decompose_collapsedBigradedChainMinusGrading_subset (R : Type*) [CommRing R]
    (c : GridChainMinus R n) (g : ℤ × ℤ) (x : GridState n) :
    ((DirectSum.decompose (G.collapsedBigradedChainMinusGrading R).piece c g :
      GridChainMinus R n) x).support ⊆ (c x).support :=
  GridChainMinus.support_decompose_monomialDegreeGrading_subset R G.collapsedMonomialBidegree c g x

/-- The unblocked grid differential is homogeneous of collapsed bidegree `(-1, 0)`. -/
theorem isHomogeneous_unblockedDifferential_collapsedBigradedChainMinusGrading
    (R : Type*) [CommRing R] :
    LinearMap.IsHomogeneous (G.unblockedDifferential R)
      (G.collapsedBigradedChainMinusGrading R).piece
      (G.collapsedBigradedChainMinusGrading R).piece (-(1, 0)) := by
  rw [LinearMap.isHomogeneous_def]
  intro g c hc
  rw [collapsedBigradedChainMinusGrading_piece] at hc ⊢
  simpa only [sub_eq_add_neg] using G.unblockedDifferential_mem_collapsedBigradedChainMinusPiece hc

/-! ### Grading preservation by renamed matrix maps -/

/-- Renaming the input variables and multiplying by a squarefree weight raises the collapsed
bidegree by `δ` when the target state's `O`-Maslov and collapsed Alexander gradings rise by `δ`
plus twice and once the weight's size. -/
theorem collapsedMonomialBidegree_mapDomain_add_sum_eq_add (G' : GridDiagram n)
    (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) (S : Finset (Fin n)) (δ : ℤ × ℤ)
    (hM : G'.maslovOℤ y = G.maslovOℤ x + δ.fst + 2 * (S.card : ℤ))
    (hA : G'.collapsedAlexander y = G.collapsedAlexander x + δ.snd + S.card) :
    G'.collapsedMonomialBidegree y
      (Finsupp.mapDomain σ d + ∑ c ∈ S, Finsupp.single (σ c) 1) =
      G.collapsedMonomialBidegree x d + δ := by
  have hdeg : ((Finsupp.mapDomain σ d +
      ∑ c ∈ S, Finsupp.single (M := ℕ) (σ c) 1).degree : ℤ) =
      (d.degree : ℤ) + (S.card : ℤ) := by
    rw [map_add, map_sum, Finsupp.degree_mapDomain]
    simp
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, collapsedMonomialBidegree_fst, hdeg, hM]
    ring
  · simp only [Prod.snd_add, collapsedMonomialBidegree_snd, hdeg, hA]
    ring

/-- A renamed matrix map whose weighted transitions raise the collapsed bidegree by `δ` sends a
chain of collapsed bidegree `g` for the source diagram `G` to a chain of collapsed bidegree
`g + δ` for the target diagram `G'`. -/
theorem matrixMap_mem_collapsedBigradedChainMinusPiece_add (R : Type*) [CommSemiring R]
    (G' : GridDiagram n) (σ : Equiv.Perm (Fin n))
    (M : GridState n → GridState n → MvPolynomial (Fin n) R)
    (f : GridChainMinus R n → GridChainMinus R n)
    (hf : ∀ c y, f c y = c.sum fun x p => rename σ p * M x y) (δ : ℤ × ℤ)
    (hδ : ∀ x y, ∀ w ∈ (M x y).support, ∀ d : Fin n →₀ ℕ,
      G'.collapsedMonomialBidegree y (Finsupp.mapDomain σ d + w) =
        G.collapsedMonomialBidegree x d + δ)
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    f c ∈ G'.collapsedBigradedChainMinusPiece R (g + δ) := by
  rw [mem_collapsedBigradedChainMinusPiece] at hc ⊢
  intro y e he
  rw [hf] at he
  obtain ⟨x, d, hd, w, hw, rfl⟩ :=
    GridChain.exists_eq_mapDomain_add_of_mem_support_sum_rename_mul R c σ M he
  rw [hδ x y w hw d, hc x d hd]

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- For a diagram with an odd number `ℓ` of components, the collapsed bidegree of a monomial
generator is its knot-normalized bidegree shifted by `(0, (ℓ - 1) / 2)`. -/
theorem collapsedMonomialBidegree_eq_monomialBidegree_add (x : GridState n) (e : Fin n →₀ ℕ) :
    G.val.collapsedMonomialBidegree x e =
      G.monomialBidegree x e + (0, ((G.val.componentCount : ℤ) - 1) / 2) := by
  refine Prod.ext ?_ ?_
  · simp
  · simp only [GridDiagram.collapsedMonomialBidegree_snd, Prod.snd_add, monomialBidegree_snd,
      G.collapsedAlexander_eq_alexanderℤ_add]
    ring

/-- For a diagram with an odd number `ℓ` of components, the collapsed homogeneous pieces of
`GC⁻` are the knot-normalized ones, with the Alexander degree shifted by `(ℓ - 1) / 2`. -/
theorem collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece (R : Type*)
    [CommSemiring R] (g : ℤ × ℤ) :
    G.val.collapsedBigradedChainMinusPiece R (g + (0, ((G.val.componentCount : ℤ) - 1) / 2)) =
      G.bigradedChainMinusPiece R g := by
  ext c
  simp only [GridDiagram.mem_collapsedBigradedChainMinusPiece, mem_bigradedChainMinusPiece,
    G.collapsedMonomialBidegree_eq_monomialBidegree_add, add_left_inj]

/-! ### Grading preservation by renamed matrix maps, knot-normalized

These are the collapsed statements read through the piece shift
`collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece`; the source and target diagrams
may have different numbers of components, so the shift of each is accounted for separately. -/

/-- Renaming the input variables and multiplying by a squarefree weight raises the bidegree by
`δ` when the target state's Maslov and Alexander gradings rise by `δ` plus twice and once the
weight's size. -/
theorem monomialBidegree_mapDomain_add_sum_eq_add {x y : GridState n}
    (G' : OddComponentGridDiagram n) (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (δ : ℤ × ℤ)
    (hM : G'.val.maslovOℤ y = G.val.maslovOℤ x + δ.fst + 2 * (S.card : ℤ))
    (hA : G'.alexanderℤ y = G.alexanderℤ x + δ.snd + S.card) :
    G'.monomialBidegree y
      (Finsupp.mapDomain σ d + ∑ c ∈ S, Finsupp.single (σ c) 1) =
      G.monomialBidegree x d + δ := by
  have h := G.val.collapsedMonomialBidegree_mapDomain_add_sum_eq_add G'.val σ d S
    (δ + (0, ((G'.val.componentCount : ℤ) - 1) / 2) - (0, ((G.val.componentCount : ℤ) - 1) / 2))
    (by simpa using hM)
    (by
      simp only [G.collapsedAlexander_eq_alexanderℤ_add, G'.collapsedAlexander_eq_alexanderℤ_add,
        hA, Prod.snd_add, Prod.snd_sub]
      ring)
  rw [G.collapsedMonomialBidegree_eq_monomialBidegree_add,
    G'.collapsedMonomialBidegree_eq_monomialBidegree_add] at h
  exact add_right_cancel (h.trans (by abel))

/-- Renaming the input variables and multiplying by a squarefree weight preserves bidegree
when the target state's Maslov and Alexander gradings rise by twice and once the weight's size. -/
theorem monomialBidegree_mapDomain_add_sum {x y : GridState n} (G' : OddComponentGridDiagram n)
    (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) (S : Finset (Fin n))
    (hM : G'.val.maslovOℤ y = G.val.maslovOℤ x + 2 * (S.card : ℤ))
    (hA : G'.alexanderℤ y = G.alexanderℤ x + S.card) :
    G'.monomialBidegree y
      (Finsupp.mapDomain σ d + ∑ c ∈ S, Finsupp.single (σ c) 1) =
      G.monomialBidegree x d := by
  simpa using G.monomialBidegree_mapDomain_add_sum_eq_add G' σ d S 0 (by simpa using hM)
    (by simpa using hA)

section RenameMatrixMap

variable (R : Type*) [CommSemiring R] (G' : OddComponentGridDiagram n) (σ : Equiv.Perm (Fin n))
  (M : GridState n → GridState n → MvPolynomial (Fin n) R)
  (f : GridChainMinus R n → GridChainMinus R n)
  (hf : ∀ c y, f c y = c.sum fun x p => rename σ p * M x y)

include hf

/-- A renamed matrix map whose weighted transitions raise the bidegree by `δ` sends a chain
homogeneous of bidegree `g` for the source diagram `G` to a chain of bidegree `g + δ` for the
target diagram `G'`. -/
theorem matrixMap_mem_bigradedChainMinusPiece_add (δ : ℤ × ℤ)
    (hδ : ∀ x y, ∀ w ∈ (M x y).support, ∀ d : Fin n →₀ ℕ,
      G'.monomialBidegree y (Finsupp.mapDomain σ d + w) = G.monomialBidegree x d + δ)
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.bigradedChainMinusPiece R g) :
    f c ∈ G'.bigradedChainMinusPiece R (g + δ) := by
  rw [← G.collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece] at hc
  rw [← G'.collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece]
  have h := G.val.matrixMap_mem_collapsedBigradedChainMinusPiece_add R G'.val σ M f hf
    (δ + (0, ((G'.val.componentCount : ℤ) - 1) / 2) - (0, ((G.val.componentCount : ℤ) - 1) / 2))
    (fun x y w hw d ↦ by
      rw [G.collapsedMonomialBidegree_eq_monomialBidegree_add,
        G'.collapsedMonomialBidegree_eq_monomialBidegree_add, hδ x y w hw d]
      abel) hc
  convert h using 2
  abel

/-- A renamed matrix map whose weighted transitions preserve bidegree sends a chain homogeneous
for the source diagram `G` to a chain of the same bidegree for the target diagram `G'`. -/
theorem matrixMap_mem_bigradedChainMinusPiece
    (hgrade : ∀ x y, ∀ w ∈ (M x y).support, ∀ d : Fin n →₀ ℕ,
      G'.monomialBidegree y (Finsupp.mapDomain σ d + w) = G.monomialBidegree x d)
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.bigradedChainMinusPiece R g) :
    f c ∈ G'.bigradedChainMinusPiece R g := by
  simpa using G.matrixMap_mem_bigradedChainMinusPiece_add R G' σ M f hf 0
    (by simpa using hgrade) hc

end RenameMatrixMap

end OddComponentGridDiagram

namespace GridDiagram

variable {n : ℕ}

/-- For a knot the collapsed homogeneous pieces of `GC⁻` are the (`O`-Maslov, Alexander) ones. -/
theorem IsKnot.collapsedBigradedChainMinusPiece_eq {G : GridDiagram n} (hG : G.IsKnot)
    (R : Type*) [CommSemiring R] (g : ℤ × ℤ) :
    G.collapsedBigradedChainMinusPiece R g =
      hG.toOddComponentGridDiagram.bigradedChainMinusPiece R g := by
  have h := OddComponentGridDiagram.collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece
    hG.toOddComponentGridDiagram R g
  rwa [IsKnot.val_toOddComponentGridDiagram, G.isKnot_def.mp hG, Nat.cast_one, sub_self,
    Int.zero_ediv, Prod.mk_zero_zero, add_zero] at h

end GridDiagram

end TauCeti
