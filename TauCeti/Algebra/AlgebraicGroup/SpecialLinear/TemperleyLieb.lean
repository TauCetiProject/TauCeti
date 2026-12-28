/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Functor
public import TauCeti.CategoryTheory.Monoidal.Braided.InvolutionTwist

/-!
# Braidings of functors from the Temperley–Lieb category to the representations of `SL₂`

Let `R` be a commutative ring and `V` the standard representation of `SL₂` over `R`, with its
self-duality `TauCeti.SpecialLinear.standardPairing`, whose closed circle is `-2`. The flip of
`V ⊗ V` is the Kauffman crossing `𝟙 + ε ≫ η` of `V` at `A = 1`. Let `G` be a linear monoidal functor
from the Temperley–Lieb category at loop value `-2` to the representations of `SL₂` that sends the
self-duality of one strand to that of `V`.

* `G` is braided from the Kauffman braiding at `A = 1` to the flip
  (`TauCeti.SpecialLinear.braidedOfSendsSelfDuality`).
* If `2` is invertible, then `G` is braided from the Kauffman braiding at `A = -1` to the super
  braiding, which has the sign `-1` where the central element `-1` of `SL₂` acts by `-1` on both
  factors (`TauCeti.SpecialLinear.superBraidedOfSendsSelfDuality`).

Both are abbreviations for `TauCeti.TLCat.kauffmanBraidedOfSendsSelfDuality`.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.SpecialLinear

open TemperleyLieb

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule standardPairing

/-- The standard representation of `SL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- **The flip of `V ⊗ V` is the Kauffman crossing at `A = 1`**, for the standard representation `V`
of `SL₂`. -/
theorem braiding_standard_hom : (β_ V₂ V₂).hom = kauffmanCrossing V₂ (1 : Rˣ) := by
  rw [kauffmanCrossing_def, inv_one, Units.val_one, one_smul, one_smul,
    standardPairing_eq_detPairing]
  exact FGComoduleCat.braiding_hom_eq_id_add_detPairing (det_coefficientMatrix_basisFun R 2)

/-- The super braiding of the standard representation of `SL₂` with itself is the Kauffman crossing
at `A = -1`. -/
theorem superBraiding_standard_hom [Invertible (2 : R)] :
    ((superBraidedCategory R (centralInvolution R).hom
      (centralInvolution_hom_comp_hom R)).braiding V₂ V₂).hom = kauffmanCrossing V₂ (-1 : Rˣ) := by
  have hz : (centralInvolution R).hom.app V₂ = -𝟙 V₂ := by
    rw [centralInvolution_hom_app_standard, neg_smul, one_smul]
  rw [superBraidedCategory_braiding_hom, NatTrans.oddScale_eq_smul_id_of_odd _ hz hz,
    braiding_standard_hom, kauffmanCrossing_def, kauffmanCrossing_def]
  simp [add_comm]

variable {R} {G : TLCat R (-2 : R) ⥤ FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
  [G.Monoidal] [G.Additive] [G.Linear R]
  {e : G.obj (TLCat.of 1) ≅ FGComoduleCat.of (Fin 2 → R)}

/-- **A functor to the representations of `SL₂` is braided for the Kauffman braiding at `A = 1`** if
it sends the self-duality of one strand to that of the standard representation. -/
noncomputable abbrev braidedOfSendsSelfDuality
    (he : SendsSelfDuality G (FGComoduleCat.of (Fin 2 → R)) e) :
    letI := (1 : Rˣ).kauffmanBraiding jonesDelta_one.symm
    G.Braided :=
  TLCat.kauffmanBraidedOfSendsSelfDuality jonesDelta_one.symm he (braiding_standard_hom R)

/-- **A functor to the representations of `SL₂` is braided from the Kauffman braiding at `A = -1` to
the super braiding** if it sends the self-duality of one strand to that of the standard
representation. -/
noncomputable abbrev superBraidedOfSendsSelfDuality [Invertible (2 : R)]
    (he : SendsSelfDuality G (FGComoduleCat.of (Fin 2 → R)) e) :
    letI := (-1 : Rˣ).kauffmanBraiding jonesDelta_neg_one.symm
    letI := superBraidedCategory R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)
    G.Braided :=
  letI := superBraidedCategory R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)
  TLCat.kauffmanBraidedOfSendsSelfDuality jonesDelta_neg_one.symm he
    (superBraiding_standard_hom R)

end TauCeti.SpecialLinear
