/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.DeterminantLine

/-!
# The determinant readout of the field components of a based two-periodic complex

Let `C` be a two-periodic complex of modules over a commutative ring `A`, with ordered bases
`c i : Basis (Fin (n i)) A (C.X i)`, and `φ : A →+* K` a ring homomorphism into a field. The
coordinate base change `HomologicalComplex.matrixBaseChange c φ` is a two-periodic complex of
finite-dimensional `K`-vector spaces `Kⁿ⁽ⁱ⁾`, so it has a determinant readout
`det Kⁿ⁽⁰⁾ ⊗ (det Kⁿ⁽¹⁾)^* ≃ det H₀ ⊗ (det H₁)^*`
(`HomologicalComplex.parityDetLineEquiv`), defined whether or not the base change is acyclic.
When `φ` is the map `A → Q → Q ⧸ m` to a field component of a reduced Artinian ring `Q`, such as
the total ring of fractions of a Novikov ring, this is the determinant-line refinement of the
component of the componentwise torsion `HomologicalComplex.componentwiseParityTorsion c f` in
`Q ⧸ m`. On an acyclic component the readout of the standard bases is that component times the
standard generator of the trivial homology lines
(`HomologicalComplex.parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul`).
On a component that is not acyclic the component of the torsion is `0`
(`HomologicalComplex.mk_componentwiseParityTorsion_eq_zero_iff`), while the readout is still an
isomorphism onto the determinant lines of the nonzero homology.

Changing the bases `c` of `C` to `c'` multiplies the readout of each field component by
`φ [c'₀ / c₀] · φ [c₁ / c'₁]`, through the isomorphism of the two coordinate base changes
(`HomologicalComplex.parityDetLineEquiv_matrixBaseChange_eq_mul_det`, in
`TauCeti.Algebra.Homology.ReidemeisterTorsion.DeterminantLine`); this also holds on the components
that are not acyclic, where the torsion is `0` and records nothing.

## Main results

* `HomologicalComplex.parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul`:
  on an acyclic field component the readout of the standard bases is the component of the
  componentwise torsion.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.3 (torsions over finite
  products of fields).
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2 (torsion of two-periodic complexes).
-/

public section

open CategoryTheory Module TauCeti

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ}

section Componentwise

variable {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {f : A →+* Q}

/-- **On an acyclic field component the determinant readout is the componentwise torsion.** Let
`m` be a maximal ideal of the reduced Artinian ring `Q` such that the coordinate base change of `C`
along `A → Q → Q ⧸ m` is acyclic. Let `ω₀`, `ω₁` be the exterior products of its standard bases,
`ξ₁` the functional on its odd determinant line with `ξ₁ ω₁ = 1`, and `η₀`, `η₁` the empty
exterior products `1` spanning the determinant lines of its trivial homology, with `ξ η₁ = 1`.
Then its readout sends `ω₀ ⊗ ξ₁` to the component in `Q ⧸ m` of the componentwise torsion of `C`
along `f`, times `η₀ ⊗ ξ`. -/
theorem parityDetLineEquiv_tmul_eq_mk_componentwiseParityTorsion_smul
    (m : MaximalSpectrum Q)
    (h : (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic)
    {ω₀ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 0)) =
      ExteriorAlgebra.ιMulti _ (n 0)
        (C.matrixBaseChangeBasis c ((Ideal.Quotient.mk m.asIdeal).comp f) 0))
    {ω₁ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1)) =
      ExteriorAlgebra.ιMulti _ (n 1)
        (C.matrixBaseChangeBasis c ((Ideal.Quotient.mk m.asIdeal).comp f) 1))
    {ξ₁ : Dual (Q ⧸ m.asIdeal)
      (detLine _ ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).X 1))}
    (hξ₁ : ξ₁ ω₁ = 1)
    {η₀ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 0)) = 1)
    {η₁ : detLine (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra (Q ⧸ m.asIdeal)
      ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1)) = 1)
    {ξ : Dual (Q ⧸ m.asIdeal)
      (detLine _ ((C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).homology 1))}
    (hξ : ξ η₁ = 1) :
    (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) =
      Ideal.Quotient.mk m.asIdeal (C.componentwiseParityTorsion c f) • (η₀ ⊗ₜ ξ) := by
  rw [mk_componentwiseParityTorsion]
  exact parityDetLineEquiv_tmul_eq_parityTorsion_smul h _ hω₀ hω₁ hξ₁ hη₀ hη₁ hξ

end Componentwise

end HomologicalComplex
