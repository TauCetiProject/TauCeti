/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic

/-!
# The zero pattern of the componentwise torsion is a homotopy invariant

Let `C` and `C'` be based complexes over a commutative ring `A`, either `ℤ`-graded or
two-periodic, and let `f : A →+* Q` be a ring homomorphism into a reduced Artinian ring, the
finite product of its residue fields `Q ⧸ m`. The component of the componentwise torsion of `C` in
`Q ⧸ m` vanishes exactly when the coordinate base change of `C` to `Q ⧸ m` is not acyclic
(`HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff`). The torsion itself is not a
homotopy invariant, but this zero pattern is. A homotopy equivalence between `C` and `C'`, in any
bases, has a coordinate base change to each residue field, which is a homotopy equivalence and so
a quasi-isomorphism (`HomologicalComplex.acyclic_matrixBaseChange_iff_of_homotopyEquiv`). Hence
the torsions of `C` and `C'` vanish in the same components
(`HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv`); in particular
one is a unit, or is `0`, exactly when the other is.

This is what lets an identity between torsions be checked on the acyclic components only. Suppose
that `τ ζ` and `τ' ζ'`, for the torsions `τ` and `τ'` of two homotopy equivalent complexes and any
`ζ, ζ' ∈ Q`, agree in every component in which `τ` does not vanish. Then they are equal
(`HomologicalComplex.componentwiseParityTorsion_mul_eq_of_homotopyEquiv`): in the other components
both `τ` and `τ'` vanish, so both products do. Nothing is divided by a vanishing component, and
the components where the complexes are acyclic are kept rather than the whole value being replaced
by `0`.

For the Floer–Novikov torsion of a symplectomorphism this is the treatment of the nonacyclic
components at a bifurcation of the regular homotopy (Hutchings, Lee). The torsion `τ` of the
parity complex jumps by a factor at a birth or death, and the zeta function `ζ` of the closed
orbits jumps by the inverse factor, but the ratios only make sense in the acyclic components. The
complexes before and after the event are chain homotopy equivalent, so they have the same acyclic
components, and in the others `0 · ζ₊ = 0 · ζ₋ = 0`.

## Main results

* `HomologicalComplex.acyclic_matrixBaseChange_iff_of_homotopyEquiv` (in
  `TauCeti.Algebra.Homology.ModuleCat.MatrixBaseChange`): homotopy equivalent based complexes have
  coordinate base changes that are acyclic together.
* `HomologicalComplex.mk_componentwiseReidemeisterTorsion_eq_zero_iff_of_homotopyEquiv`,
  `HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv`: homotopy
  equivalent complexes have torsions vanishing in the same components.
* `HomologicalComplex.isUnit_componentwiseParityTorsion_iff_of_homotopyEquiv`,
  `HomologicalComplex.componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv` and their
  `ℤ`-graded analogues: one torsion is a unit, or `0`, exactly when the other is.
* `HomologicalComplex.componentwiseReidemeisterTorsion_mul_eq_of_homotopyEquiv`,
  `HomologicalComplex.componentwiseParityTorsion_mul_eq_of_homotopyEquiv`: products with the
  torsions of homotopy equivalent complexes are equal once they agree in the acyclic components.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (the torsion in the total ring of fractions, and its zero components).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (torsion of two-periodic Floer–Novikov complexes).
-/

public section

open CategoryTheory Module

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]

section Graded

variable {C C' : ChainComplex (ModuleCat A) ℤ} {n n' : ℤ → ℕ}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {c' : ∀ i, Basis (Fin (n' i)) A (C'.X i)} (f : A →+* Q)

/-- **The acyclic components are a homotopy invariant.** The componentwise torsions of homotopy
equivalent bounded complexes vanish in the same residue fields of `Q`, whatever their bases. -/
theorem mk_componentwiseReidemeisterTorsion_eq_zero_iff_of_homotopyEquiv (h : HomotopyEquiv C C')
    (hn : {i | n i ≠ 0}.Finite) (hn' : {i | n' i ≠ 0}.Finite) (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseReidemeisterTorsion c f) = 0 ↔
      Ideal.Quotient.mk m.asIdeal (C'.componentwiseReidemeisterTorsion c' f) = 0 := by
  rw [mk_componentwiseReidemeisterTorsion_eq_zero_iff hn,
    mk_componentwiseReidemeisterTorsion_eq_zero_iff hn',
    acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h]

/-- The componentwise torsion of a bounded complex is a unit exactly when that of a homotopy
equivalent bounded complex is. -/
theorem isUnit_componentwiseReidemeisterTorsion_iff_of_homotopyEquiv (h : HomotopyEquiv C C')
    (hn : {i | n i ≠ 0}.Finite) (hn' : {i | n' i ≠ 0}.Finite) :
    IsUnit (C.componentwiseReidemeisterTorsion c f) ↔
      IsUnit (C'.componentwiseReidemeisterTorsion c' f) := by
  rw [isUnit_componentwiseReidemeisterTorsion_iff hn,
    isUnit_componentwiseReidemeisterTorsion_iff hn']
  exact forall_congr' fun _ ↦ acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h

/-- The componentwise torsion of a bounded complex is `0` exactly when that of a homotopy
equivalent bounded complex is. -/
theorem componentwiseReidemeisterTorsion_eq_zero_iff_of_homotopyEquiv (h : HomotopyEquiv C C')
    (hn : {i | n i ≠ 0}.Finite) (hn' : {i | n' i ≠ 0}.Finite) :
    C.componentwiseReidemeisterTorsion c f = 0 ↔ C'.componentwiseReidemeisterTorsion c' f = 0 := by
  rw [componentwiseReidemeisterTorsion_eq_zero_iff hn,
    componentwiseReidemeisterTorsion_eq_zero_iff hn']
  exact forall_congr' fun _ ↦ (acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h).not

/-- **Identities with the torsion are checked on the acyclic components.** Let `τ` and `τ'` be the
componentwise torsions of homotopy equivalent bounded complexes. If `τ * ζ` and `τ' * ζ'` agree in
every residue field of `Q` in which `τ` does not vanish, they are equal: in the other residue
fields both products vanish. -/
theorem componentwiseReidemeisterTorsion_mul_eq_of_homotopyEquiv (h : HomotopyEquiv C C')
    (hn : {i | n i ≠ 0}.Finite) (hn' : {i | n' i ≠ 0}.Finite) {ζ ζ' : Q}
    (hζ : ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal (C.componentwiseReidemeisterTorsion c f) ≠ 0 →
        Ideal.Quotient.mk m.asIdeal (C.componentwiseReidemeisterTorsion c f * ζ) =
          Ideal.Quotient.mk m.asIdeal (C'.componentwiseReidemeisterTorsion c' f * ζ')) :
    C.componentwiseReidemeisterTorsion c f * ζ = C'.componentwiseReidemeisterTorsion c' f * ζ' :=
  IsArtinianRing.mul_eq_mul_of_forall_mk
    (fun m ↦ (mk_componentwiseReidemeisterTorsion_eq_zero_iff_of_homotopyEquiv f h hn hn' m).1) hζ

end Graded

section Periodic

variable {C C' : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n n' : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {c' : ∀ i, Basis (Fin (n' i)) A (C'.X i)} (f : A →+* Q)

/-- **The acyclic components are a homotopy invariant.** The componentwise torsions of homotopy
equivalent two-periodic complexes vanish in the same residue fields of `Q`, whatever their bases. -/
theorem mk_componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv (h : HomotopyEquiv C C')
    (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) = 0 ↔
      Ideal.Quotient.mk m.asIdeal (C'.componentwiseParityTorsion c' f) = 0 := by
  rw [mk_componentwiseParityTorsion_eq_zero_iff, mk_componentwiseParityTorsion_eq_zero_iff,
    acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h]

/-- The componentwise torsion of a two-periodic complex is a unit exactly when that of a homotopy
equivalent two-periodic complex is. -/
theorem isUnit_componentwiseParityTorsion_iff_of_homotopyEquiv (h : HomotopyEquiv C C') :
    IsUnit (C.componentwiseParityTorsion c f) ↔ IsUnit (C'.componentwiseParityTorsion c' f) := by
  rw [isUnit_componentwiseParityTorsion_iff, isUnit_componentwiseParityTorsion_iff]
  exact forall_congr' fun _ ↦ acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h

/-- The componentwise torsion of a two-periodic complex is `0` exactly when that of a homotopy
equivalent two-periodic complex is. -/
theorem componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv (h : HomotopyEquiv C C') :
    C.componentwiseParityTorsion c f = 0 ↔ C'.componentwiseParityTorsion c' f = 0 := by
  rw [componentwiseParityTorsion_eq_zero_iff, componentwiseParityTorsion_eq_zero_iff]
  exact forall_congr' fun _ ↦ (acyclic_matrixBaseChange_iff_of_homotopyEquiv _ h).not

/-- **Identities with the torsion are checked on the acyclic components.** Let `τ` and `τ'` be the
componentwise torsions of homotopy equivalent two-periodic complexes. If `τ * ζ` and `τ' * ζ'`
agree in every residue field of `Q` in which `τ` does not vanish, they are equal: in the other
residue fields both products vanish. -/
theorem componentwiseParityTorsion_mul_eq_of_homotopyEquiv (h : HomotopyEquiv C C') {ζ ζ' : Q}
    (hζ : ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) ≠ 0 →
        Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f * ζ) =
          Ideal.Quotient.mk m.asIdeal (C'.componentwiseParityTorsion c' f * ζ')) :
    C.componentwiseParityTorsion c f * ζ = C'.componentwiseParityTorsion c' f * ζ' :=
  IsArtinianRing.mul_eq_mul_of_forall_mk
    (fun m ↦ (mk_componentwiseParityTorsion_eq_zero_iff_of_homotopyEquiv f h m).1) hζ

end Periodic

end HomologicalComplex
