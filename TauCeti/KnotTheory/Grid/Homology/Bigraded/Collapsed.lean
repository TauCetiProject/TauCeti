/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic

/-!
# The collapsed bigrading of unblocked grid homology of a link

For a grid diagram `G` of size `n` presenting an `ℓ`-component link, the unblocked grid complex
`GC⁻` carries the (`O`-Maslov, collapsed Alexander) bigrading
`TauCeti.GridDiagram.collapsedBigradedChainMinusGrading`, with collapsed Alexander grading
`(M_O - M_X) / 2 - (n - ℓ) / 2`, for any number of components; the unblocked differential has
bidegree `(-1, 0)` for it. This file carries the bigrading to the unblocked grid homology `GH⁻`
(`TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyGrading`): the bidegree-`g` piece consists
of the classes of the cycles of collapsed bidegree `g`
(`TauCeti.GridDiagram.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff`), and `GH⁻` is the
internal direct sum of these pieces. This is the bigraded `GH⁻` of a link of Ozsváth–Stipsicz–Szabó,
Section 8.2; its invariance under grid moves is proved in
`TauCeti.KnotTheory.Grid.Homology.ComponentAction.Bigraded`.

* **The variables.** Each variable `V_c` lowers the bidegree by `(2, 1)`
  (`TauCeti.GridDiagram.X_smul_mem_collapsedBigradedUnblockedHomologyGrading_piece`). In the
  action of one variable per link component, a component variable acts as the variable of any
  column on that component (`TauCeti.GridDiagram.X_componentOfColumn_smul_unblockedHomology`), so
  it lowers the bidegree by `(2, 1)` as well.
* **Comparison maps.** A semilinear equivalence of `GC⁻` intertwining the differentials and
  identifying the collapsed homogeneous pieces induces, on homology, a map identifying the
  collapsed homogeneous pieces
  (`TauCeti.GridDiagram.unblockedHomologyEquiv_mem_collapsedBigradedPiece_iff`).
  This is the form in which the specified maps of grid moves are compared with the bigrading.
* **Odd numbers of components.** When `ℓ` is odd, the knot-normalized bigrading
  `TauCeti.OddComponentGridDiagram.bigradedUnblockedHomologyGrading` is also defined, and the
  collapsed bigrading is it with the Alexander degree shifted by `(ℓ - 1) / 2`
  (`TauCeti.OddComponentGridDiagram.collapsedBigradedUnblockedHomologyGrading_piece_add_eq`); for a
  knot the two coincide
  (`TauCeti.GridDiagram.IsKnot.collapsedBigradedUnblockedHomologyGrading_piece_eq`).

## Main definitions

* `TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyGrading`: the (`O`-Maslov, collapsed
  Alexander) grading of `GH⁻` of a grid diagram with any number of components.

## Main results

* `TauCeti.GridDiagram.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff`: a class has
  collapsed bidegree `g` exactly when it is the class of a cycle of collapsed bidegree `g`.
* `TauCeti.GridDiagram.X_smul_mem_collapsedBigradedUnblockedHomologyGrading_piece`: the variables
  have bidegree `(-2, -1)`.
* `TauCeti.GridDiagram.unblockedHomologyEquiv_mem_collapsedBigradedPiece_iff`:
  the comparison of homogeneous pieces along an equivalence of complexes.
* `TauCeti.OddComponentGridDiagram.collapsedBigradedUnblockedHomologyGrading_piece_add_eq` and
  `TauCeti.GridDiagram.IsKnot.collapsedBigradedUnblockedHomologyGrading_piece_eq`: comparison with
  the knot-normalized bigrading.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2: the collapsed grid complex of a link and its bigrading.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]

/-- The internal (`O`-Maslov, collapsed Alexander) grading of the unblocked grid homology `GH⁻` of a
grid diagram with any number of link components: its bidegree-`g` piece consists of the classes of
the cycles of `GC⁻` of collapsed bidegree `g`. -/
noncomputable def collapsedBigradedUnblockedHomologyGrading :
    InternalGrading R (G.unblockedHomology R) (ℤ × ℤ) :=
  ((G.collapsedBigradedChainMinusGrading R).homology
    (G.isHomogeneous_unblockedDifferential_collapsedBigradedChainMinusGrading R)
    (G.unblockedDifferential_comp_self_eq_zero R)).map
      ((G.unblockedHomologyIso R).symm.toLinearEquiv.restrictScalars R)

/-- A class of `GH⁻` has collapsed bidegree `g` exactly when it is the class of a cycle of
collapsed bidegree `g`. -/
theorem mem_collapsedBigradedUnblockedHomologyGrading_piece_iff {g : ℤ × ℤ}
    {y : G.unblockedHomology R} :
    y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g ↔
      ∃ z : LinearMap.ker (G.unblockedDifferential R),
        (z : GridChainMinus R n) ∈ G.collapsedBigradedChainMinusPiece R g ∧
          G.unblockedHomologyClass R z = y := by
  rw [collapsedBigradedUnblockedHomologyGrading, InternalGrading.mem_map_piece_iff,
    InternalGrading.mem_homology_piece_iff]
  simp only [collapsedBigradedChainMinusGrading_piece]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨z, hz, ?_⟩
    apply (ModuleCat.mono_iff_injective (G.unblockedHomologyIso R).hom).mp inferInstance
    rw [unblockedHomologyIso_hom_unblockedHomologyClass]
    exact hzy
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (G.unblockedHomologyIso_hom_unblockedHomologyClass R z).symm⟩

/-- The class of a cycle of collapsed bidegree `g` has collapsed bidegree `g`. -/
theorem unblockedHomologyClass_mem_collapsedBigradedUnblockedHomologyGrading_piece {g : ℤ × ℤ}
    {z : LinearMap.ker (G.unblockedDifferential R)}
    (hz : (z : GridChainMinus R n) ∈ G.collapsedBigradedChainMinusPiece R g) :
    G.unblockedHomologyClass R z ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g :=
  (G.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff R).mpr ⟨z, hz, rfl⟩

/-- Multiplication by a monomial of total degree `d.degree` lowers the collapsed bidegree of a
class of `GH⁻` by `(2 * d.degree, d.degree)`. -/
theorem monomial_smul_mem_collapsedBigradedUnblockedHomologyGrading_piece (d : Fin n →₀ ℕ)
    (a : R) {g : ℤ × ℤ} {y : G.unblockedHomology R}
    (hy : y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g) :
    (monomial d a : MvPolynomial (Fin n) R) • y ∈
      (G.collapsedBigradedUnblockedHomologyGrading R).piece
        (g - (2 * (d.degree : ℤ), (d.degree : ℤ))) := by
  rw [collapsedBigradedUnblockedHomologyGrading, InternalGrading.mem_map_piece_iff] at hy ⊢
  -- Transport the monomial action along the polynomial-linear identification of the homology.
  suffices h : (G.unblockedHomologyIso R).hom ((monomial d a) • y) ∈
      ((G.collapsedBigradedChainMinusGrading R).homology
        (G.isHomogeneous_unblockedDifferential_collapsedBigradedChainMinusGrading R)
        (G.unblockedDifferential_comp_self_eq_zero R)).piece
          (g - (2 * (d.degree : ℤ), (d.degree : ℤ))) by exact h
  rw [map_smul, sub_eq_add_neg]
  refine (G.collapsedBigradedChainMinusGrading R).smul_mem_homology_piece
    (G.isHomogeneous_unblockedDifferential_collapsedBigradedChainMinusGrading R)
    (G.unblockedDifferential_comp_self_eq_zero R) (fun p c hc ↦ ?_) hy
  simp only [collapsedBigradedChainMinusGrading_piece] at hc ⊢
  simpa only [sub_eq_add_neg] using G.monomial_smul_mem_collapsedBigradedChainMinusPiece d a hc

/-- Multiplication by a grid variable lowers the collapsed bidegree of a class of `GH⁻` by
`(2, 1)`. -/
theorem X_smul_mem_collapsedBigradedUnblockedHomologyGrading_piece (i : Fin n) {g : ℤ × ℤ}
    {y : G.unblockedHomology R}
    (hy : y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) • y ∈
      (G.collapsedBigradedUnblockedHomologyGrading R).piece (g - (2, 1)) := by
  have h := G.monomial_smul_mem_collapsedBigradedUnblockedHomologyGrading_piece R
    (Finsupp.single i 1) (1 : R) hy
  rwa [Finsupp.degree_single, Nat.cast_one, mul_one, ← MvPolynomial.X] at h

/-- **Comparison maps preserve the collapsed bigrading.** Let `e` be a semilinear equivalence from
`GC⁻(G)` to `GC⁻(G')` intertwining the unblocked differentials and identifying the collapsed
homogeneous pieces of every bidegree, and `f` an equivalence of the homologies sending the class of
each cycle `z` to the class of `e z`. Then `f` identifies the collapsed homogeneous pieces of `GH⁻`
of every bidegree. -/
theorem unblockedHomologyEquiv_mem_collapsedBigradedPiece_iff
    (G' : GridDiagram n)
    {σ σ' : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : GridChainMinus R n ≃ₛₗ[σ] GridChainMinus R n)
    (he : ∀ c, G'.unblockedDifferential R (e c) = e (G.unblockedDifferential R c))
    (f : G.unblockedHomology R ≃ₛₗ[σ] G'.unblockedHomology R)
    (hf : ∀ z : LinearMap.ker (G.unblockedDifferential R),
      f (G.unblockedHomologyClass R z) = G'.unblockedHomologyClass R
        ⟨e z, G.map_mem_ker_unblockedDifferential_of_intertwining R G' e he z.property⟩)
    (hg : ∀ g c, e c ∈ G'.collapsedBigradedChainMinusPiece R g ↔
      c ∈ G.collapsedBigradedChainMinusPiece R g)
    {g : ℤ × ℤ} {y : G.unblockedHomology R} :
    f y ∈ (G'.collapsedBigradedUnblockedHomologyGrading R).piece g ↔
      y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g := by
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := (G'.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff R).mp hy
    have hz : e.symm w ∈ LinearMap.ker (G.unblockedDifferential R) := by
      rw [LinearMap.mem_ker]
      apply e.injective
      rw [map_zero, ← he, LinearEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.mp w.property
    refine (G.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff R).mpr
      ⟨⟨e.symm w, hz⟩, (hg g _).mp (by simpa only [LinearEquiv.apply_symm_apply] using hw), ?_⟩
    apply f.injective
    rw [hf]
    simpa only [LinearEquiv.apply_symm_apply] using hwy
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (G.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff R).mp hy
    rw [hf]
    exact G'.unblockedHomologyClass_mem_collapsedBigradedUnblockedHomologyGrading_piece R
      ((hg g _).mpr hz)

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2]

/-- For a diagram with an odd number `ℓ` of components, the collapsed homogeneous pieces of `GH⁻`
are the knot-normalized ones, with the Alexander degree shifted by `(ℓ - 1) / 2`. -/
theorem collapsedBigradedUnblockedHomologyGrading_piece_add_eq (g : ℤ × ℤ) :
    (G.val.collapsedBigradedUnblockedHomologyGrading R).piece
        (g + (0, ((G.val.componentCount : ℤ) - 1) / 2)) =
      G.bigradedUnblockedHomologyPiece R g := by
  ext y
  rw [GridDiagram.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff,
    mem_bigradedUnblockedHomologyPiece_iff,
    collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece]

end OddComponentGridDiagram

namespace GridDiagram

variable {n : ℕ}

/-- For a knot the collapsed homogeneous pieces of `GH⁻` are the (`O`-Maslov, Alexander) ones. -/
theorem IsKnot.collapsedBigradedUnblockedHomologyGrading_piece_eq {G : GridDiagram n}
    (hG : G.IsKnot) (R : Type*) [CommRing R] [CharP R 2] (g : ℤ × ℤ) :
    (G.collapsedBigradedUnblockedHomologyGrading R).piece g =
      hG.toOddComponentGridDiagram.bigradedUnblockedHomologyPiece R g := by
  ext y
  rw [mem_collapsedBigradedUnblockedHomologyGrading_piece_iff,
    OddComponentGridDiagram.mem_bigradedUnblockedHomologyPiece_iff,
    hG.collapsedBigradedChainMinusPiece_eq]

end GridDiagram

end TauCeti
