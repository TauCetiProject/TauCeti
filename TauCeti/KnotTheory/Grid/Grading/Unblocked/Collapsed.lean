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
one shifted by `(0, (ℓ - 1) / 2)` (`OddComponentGridDiagram.collapsedBigradedChainMinusPiece_add`),
and for a knot the two coincide.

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
  bidegree `(-2, -1)`.
* `TauCeti.GridDiagram.isInternal_collapsedBigradedChainMinusPiece`: `GC⁻` is the internal direct
  sum of its collapsed homogeneous pieces, each finitely generated over the coefficient ring.
* `TauCeti.OddComponentGridDiagram.collapsedBigradedChainMinusPiece_add`: comparison with the
  knot-normalized bigrading.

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

/-- Multiplying the basis element `V^e · x` by `V^d` lowers its collapsed bidegree by `|d|` times
`(2, 1)`. -/
theorem collapsedMonomialBidegree_add_left (x : GridState n) (d e : Fin n →₀ ℕ) :
    G.collapsedMonomialBidegree x (d + e) =
      G.collapsedMonomialBidegree x e - (2 * (d.degree : ℤ), (d.degree : ℤ)) := by
  have hdeg : ((d + e).degree : ℤ) = (d.degree : ℤ) + (e.degree : ℤ) := by
    rw [map_add]
    push_cast
    ring
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, collapsedMonomialBidegree_fst, hdeg]
    ring
  · simp only [Prod.snd_sub, collapsedMonomialBidegree_snd, hdeg]
    ring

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
  have hsum : ((e + ∑ c ∈ G.OColumns r.toGridRectangle,
      Finsupp.single (M := ℕ) c 1).degree : ℤ) =
      (e.degree : ℤ) + ((G.OColumns r.toGridRectangle).card : ℤ) := by
    rw [map_add, map_sum]
    simp
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, collapsedMonomialBidegree_fst, hsum]
    omega
  · simp only [Prod.snd_sub, collapsedMonomialBidegree_snd, hsum]
    omega

/-- Only finitely many monomial generators `V^e · x` have a given collapsed bidegree: the state
ranges over a finite set, and the collapsed Alexander component fixes the total degree of `e`. -/
theorem finite_state_exponent_of_collapsedMonomialBidegree_eq (g : ℤ × ℤ) :
    {ix : Σ _ : GridState n, Fin n →₀ ℕ |
      G.collapsedMonomialBidegree ix.fst ix.snd = g}.Finite := by
  refine (Set.finite_iUnion fun x : GridState n ↦
    (Finsupp.finite_of_degree_eq (G.collapsedAlexander x - g.snd).toNat).image
      (Sigma.mk x)).subset ?_
  rintro ⟨x, e⟩ (h : G.collapsedMonomialBidegree x e = g)
  have hs := congrArg Prod.snd h
  rw [collapsedMonomialBidegree_snd] at hs
  exact Set.mem_iUnion.mpr ⟨x, e, by dsimp; omega, rfl⟩

/-! ### The homogeneous pieces of `GC⁻` -/

/-- The homogeneous piece of the unblocked grid chain module `GC⁻` in collapsed bidegree `g`: the
chains all of whose monomials `V^e · x` have collapsed bidegree `g`.

The variables move the bidegree, so this is a submodule over the coefficient ring `R` only, not
over `R[V₀, …, V_{n-1}]`. -/
noncomputable def collapsedBigradedChainMinusPiece (R : Type*) [CommSemiring R] (g : ℤ × ℤ) :
    Submodule R (GridChainMinus R n) :=
  GridChainMinus.monomialDegreePiece R G.collapsedMonomialBidegree g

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
    (fun x e ↦ G.collapsedMonomialBidegree_add_left x d e) hc

/-- **The variable `V_c` has collapsed bidegree `(-2, -1)`**: multiplying a homogeneous chain of
`GC⁻` by a polynomial variable lowers its `O`-Maslov grading by two and its collapsed Alexander
grading by one. -/
theorem X_smul_mem_collapsedBigradedChainMinusPiece {R : Type*} [CommSemiring R] (i : Fin n)
    {g : ℤ × ℤ} {c : GridChainMinus R n} (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) • c ∈
      G.collapsedBigradedChainMinusPiece R (g - (2, 1)) := by
  have h := G.monomial_smul_mem_collapsedBigradedChainMinusPiece (Finsupp.single i 1) (1 : R) hc
  rwa [Finsupp.degree_single, Nat.cast_one, mul_one, ← MvPolynomial.X] at h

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

/-- The pieces of the bundled collapsed grading are the collapsed homogeneous pieces. -/
@[simp]
theorem collapsedBigradedChainMinusGrading_piece (R : Type*) [CommRing R] (g : ℤ × ℤ) :
    (G.collapsedBigradedChainMinusGrading R).piece g = G.collapsedBigradedChainMinusPiece R g :=
  GridChainMinus.monomialDegreeGrading_piece R _ g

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
theorem collapsedBigradedChainMinusPiece_add (R : Type*) [CommSemiring R] (g : ℤ × ℤ) :
    G.val.collapsedBigradedChainMinusPiece R (g + (0, ((G.val.componentCount : ℤ) - 1) / 2)) =
      G.bigradedChainMinusPiece R g := by
  ext c
  simp only [GridDiagram.mem_collapsedBigradedChainMinusPiece, mem_bigradedChainMinusPiece,
    G.collapsedMonomialBidegree_eq_monomialBidegree_add, add_left_inj]

end OddComponentGridDiagram

end TauCeti
