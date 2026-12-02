/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Splitting
public import TauCeti.KnotTheory.Grid.Filtered.Alexander

/-!
# The associated graded of the Alexander filtration

The Alexander filtration on the filtered grid chain module has successive quotients
`F_a / F_{a-1}`. Each quotient is canonically isomorphic, over the coefficient ring, to the
Alexander-homogeneous piece of degree `a` of the unblocked grid chain module. The isomorphism
sends a class to its degree-`a` part; its inverse sends a homogeneous chain to its class.
It intertwines the differential induced by the filtered grid differential with the unblocked
differential restricted to the homogeneous piece. Thus the identification with the unblocked
complex is an actual linear equivalence, not just a congruence modulo lower filtration.

Each individual quotient is identified over `R`: multiplication by a polynomial variable has
Alexander degree `-1`, so the homogeneous piece is only an `R`-submodule of the chain module,
not a polynomial submodule. No characteristic assumption is needed for the identification or
the intertwining equation; square-zero requires characteristic two.

Both identifications are instances of the general ones for a filtration split by a family of
submodules (`TauCeti.IsFiltrationSplitting.gradedPieceEquiv` and
`TauCeti.IsFiltrationSplitting.gradedPieceEquiv_map`), applied to the splitting
`TauCeti.OddComponentGridDiagram.isFiltrationSplitting_alexanderFiltration` of the Alexander
filtration by the Alexander grading.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208, 2015, Chapter 13: the Alexander filtration and its associated
  graded grid complex.
-/

public section

namespace TauCeti.OddComponentGridDiagram

open MvPolynomial

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R]

private theorem topPart_mem (a : ℤ) (c : GridChainMinus R n) :
    (DirectSum.decompose (G.alexanderChainMinusGrading R).piece c a :
      GridChainMinus R n) ∈ G.alexanderChainMinusPiece R a := by
  simpa only [alexanderChainMinusGrading_piece] using
    (DirectSum.decompose (G.alexanderChainMinusGrading R).piece c a).property

private theorem sub_topPart_mem {a : ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.alexanderFiltration R a) :
    c - DirectSum.decompose (G.alexanderChainMinusGrading R).piece c a ∈
      G.alexanderFiltration R (a - 1) := by
  rw [mem_alexanderFiltration] at hc ⊢
  intro x e he
  rw [Finsupp.sub_apply, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub_apply,
    G.coeff_decompose_alexanderChainMinusGrading] at he
  by_cases h : G.alexanderℤ x - (e.degree : ℤ) = a
  · simp [h] at he
  · have hcoeff : (c x).coeff e ≠ 0 := by simpa [h] using he
    have := hc x e (MvPolynomial.mem_support_iff.mpr hcoeff)
    omega

/-- **The Alexander grading of `GC⁻` splits the Alexander filtration**: the Alexander-homogeneous
chains of degree `a` lie in `F_a`, a chain of `F_a` is the sum of its degree-`a` part and a chain of
`F_{a-1}`, and no nonzero homogeneous chain of degree `a` lies in `F_{a-1}`. -/
theorem isFiltrationSplitting_alexanderFiltration :
    IsFiltrationSplitting (G.alexanderChainMinusPiece R) (G.alexanderFiltration R) where
  le := G.alexanderChainMinusPiece_le_alexanderFiltration R
  le_sup a c hc := Submodule.mem_sup.mpr
    ⟨_, G.topPart_mem R a c, _, G.sub_topPart_mem R hc, add_sub_cancel _ _⟩
  disjoint a := Submodule.disjoint_def.mpr fun c hc hlow => by
    ext x e
    simp only [Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have he := MvPolynomial.mem_support_iff.mpr hne
    have h₁ := G.mem_alexanderChainMinusPiece.mp hc x e he
    have h₂ := mem_alexanderFiltration.mp hlow x e he
    omega

/-- The degree-`a` quotient of the Alexander filtration is canonically the degree-`a`
Alexander-homogeneous chain module. Its inverse sends a homogeneous chain to its quotient class. -/
noncomputable def alexanderFiltrationGradedEquiv (a : ℤ) :
    GradedPiece (G.alexanderFiltration R) a ≃ₗ[R] G.alexanderChainMinusPiece R a :=
  (G.isFiltrationSplitting_alexanderFiltration R).gradedPieceEquiv a

/-- The inverse equivalence sends a homogeneous chain to the class of that same chain in
`F_a / F_{a-1}`. -/
@[simp]
theorem alexanderFiltrationGradedEquiv_symm_apply (a : ℤ)
    (c : G.alexanderChainMinusPiece R a) :
    (G.alexanderFiltrationGradedEquiv R a).symm c =
      Submodule.Quotient.mk
        (⟨c, G.alexanderChainMinusPiece_le_alexanderFiltration R a c.property⟩ :
          G.alexanderFiltration R a) :=
  (G.isFiltrationSplitting_alexanderFiltration R).gradedPieceEquiv_symm_apply a c

/-- The class of a homogeneous chain is identified with that chain. -/
@[simp]
theorem alexanderFiltrationGradedEquiv_apply_mk (a : ℤ)
    (c : G.alexanderChainMinusPiece R a) :
    G.alexanderFiltrationGradedEquiv R a
      (Submodule.Quotient.mk
        (⟨c, G.alexanderChainMinusPiece_le_alexanderFiltration R a c.property⟩ :
          G.alexanderFiltration R a)) = c :=
  (G.isFiltrationSplitting_alexanderFiltration R).gradedPieceEquiv_mk a c

/-- On any representative, the canonical identification is the degree-`a` component of
the Alexander grading. This structural rewrite is not a simp lemma: coefficient simplification
uses `coeff_alexanderFiltrationGradedEquiv_mk` instead. -/
theorem coe_alexanderFiltrationGradedEquiv_mk (a : ℤ) (c : G.alexanderFiltration R a) :
    (G.alexanderFiltrationGradedEquiv R a (Submodule.Quotient.mk c) :
      GridChainMinus R n) =
        DirectSum.decompose (G.alexanderChainMinusGrading R).piece c a := by
  rw [alexanderFiltrationGradedEquiv,
    (G.isFiltrationSplitting_alexanderFiltration R).gradedPieceEquiv_mk_eq_of_sub_mem
      (c' := ⟨_, G.topPart_mem R a c⟩) (G.sub_topPart_mem R c.property)]

/-- The canonical identification retains exactly the monomials of Alexander degree `a`
in any representative of a quotient class. -/
@[simp]
theorem coeff_alexanderFiltrationGradedEquiv_mk (a : ℤ) (c : G.alexanderFiltration R a)
    (x : GridState n) (e : Fin n →₀ ℕ) :
    ((G.alexanderFiltrationGradedEquiv R a (Submodule.Quotient.mk c) :
      GridChainMinus R n) x).coeff e =
        if G.alexanderℤ x - (e.degree : ℤ) = a then (c.val x).coeff e else 0 := by
  rw [G.coe_alexanderFiltrationGradedEquiv_mk]
  exact G.coeff_decompose_alexanderChainMinusGrading R a c x e

/-- The filtered grid differential induced on `F_a / F_{a-1}`. -/
noncomputable def alexanderFiltrationGradedDifferential (a : ℤ) :
    GradedPiece (G.alexanderFiltration R) a →ₗ[MvPolynomial (Fin n) R]
      GradedPiece (G.alexanderFiltration R) a :=
  GradedPiece.map (G.val.filteredDifferential R)
    (fun _ _ hc => Submodule.mem_comap.mpr (G.filteredDifferential_mem_alexanderFiltration R hc)) a

/-- On quotient representatives the induced differential is the class of the filtered
rectangle-counting differential. -/
@[simp]
theorem alexanderFiltrationGradedDifferential_mk (a : ℤ) (c : G.alexanderFiltration R a) :
    G.alexanderFiltrationGradedDifferential R a (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk
        (⟨G.val.filteredDifferential R c,
          G.filteredDifferential_mem_alexanderFiltration R c.property⟩ :
            G.alexanderFiltration R a) :=
  GradedPiece.map_mk _ _ a c

/-- Under the canonical quotient identification, the associated graded differential is the
unblocked differential restricted to the Alexander-homogeneous piece. -/
@[simp]
theorem alexanderFiltrationGradedEquiv_differential (a : ℤ)
    (q : GradedPiece (G.alexanderFiltration R) a) :
    G.alexanderFiltrationGradedEquiv R a (G.alexanderFiltrationGradedDifferential R a q) =
      ⟨G.val.unblockedDifferential R (G.alexanderFiltrationGradedEquiv R a q),
        G.unblockedDifferential_mem_alexanderChainMinusPiece
          (G.alexanderFiltrationGradedEquiv R a q).property⟩ :=
  (G.isFiltrationSplitting_alexanderFiltration R).gradedPieceEquiv_map _
    (fun _ hc => G.unblockedDifferential_mem_alexanderChainMinusPiece hc)
    (fun _ hc => G.filteredDifferential_sub_unblockedDifferential_mem_alexanderFiltration R
      (G.alexanderChainMinusPiece_le_alexanderFiltration R a hc)) q

/-- The associated graded differential squares to zero in characteristic two. -/
theorem alexanderFiltrationGradedDifferential_comp_self_eq_zero [CharP R 2] (a : ℤ) :
    G.alexanderFiltrationGradedDifferential R a ∘ₗ
      G.alexanderFiltrationGradedDifferential R a = 0 :=
  GradedPiece.map_comp_self_eq_zero _ (G.val.filteredDifferential_comp_self_eq_zero R) a

end TauCeti.OddComponentGridDiagram
