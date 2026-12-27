/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
import all TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule

/-!
# The diagonal torus of `SL_{r+1}` on the standard representation

Restricted to the diagonal torus of `SL_{r+1}`, the standard representation is diagonal in the
standard basis: the `a`-th basis vector has weight `ε_a`, the `a`-th standard weight
`TauCeti.SpecialLinear.diagonalTorusWeight r a` in fundamental-weight coordinates. In terms of
comodules, corestricting the standard comodule of `O(SL_{r+1})` along the coordinate morphism of
the diagonal torus gives the diagonal comodule `TauCeti.Comodule.ofWeights` with these weights
(`TauCeti.SpecialLinear.corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights`).

Over a field, the formal character of the standard representation is therefore the sum of the
standard weights (`TauCeti.SpecialLinear.formalCharacter_standardComodule`). For `SL₂` the
character lattice is free on the fundamental weight, the standard weights are that weight and its
negative, and the formal character is `t + t⁻¹`
(`TauCeti.SpecialLinear.formalCharacter_standardComodule_two`).

This is the input for computing the torus weights of the representations built from the standard
one, such as its polynomial functions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, Chapter 1 (the
  root datum and the weights of `SL_n`) and Chapter 5 (formal characters).
-/

public section

namespace TauCeti.SpecialLinear

universe u

variable (r : ℕ) (R : Type u) [CommRing R]

/-- **The standard representation of `SL_{r+1}` is diagonal on the diagonal torus.** Corestricting
the standard comodule of `O(SL_{r+1})` along the coordinate morphism of the diagonal torus gives
the comodule which is diagonal in the standard basis, the `a`-th basis vector having the standard
weight `ε_a`. -/
theorem corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights :
    letI := standardComodule R (r + 1)
    Comodule.Corestrict (M := Fin (r + 1) → R) (diagonalTorusCoordinateMap r R).hom.toCoalgHom =
      Comodule.ofWeights (Pi.basisFun R (Fin (r + 1)))
        fun a ↦ SplitTorus.weightCharacter (diagonalTorusWeight.{u} r a) :=
  GeneralLinear.corestrict_corestrict_standardComodule_eq_ofWeights (coordinateMap R (r + 1)).hom
    (diagonalTorusCoordinateMap r R).hom (diagonalTorusWeight.{u} r)
    (hom_diagonalTorusCoordinateMap_comp_hom_coordinateMap r R)

/-! ### The formal character -/

section Character

variable (k : Type u) [Field k]

/-- **The formal character of the standard representation of `SL_{r+1}`** on the diagonal torus
is the sum of the standard weights `ε₀, …, ε_r`. -/
theorem formalCharacter_standardComodule :
    letI := standardComodule k (r + 1)
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
        (Fin (r + 1) → k) :=
      Comodule.Corestrict (M := Fin (r + 1) → k) (diagonalTorusCoordinateMap r k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (Fin (r + 1) → k) =
      ∑ a, MonoidAlgebra.single (SplitTorus.weightCharacter (diagonalTorusWeight.{u} r a)) 1 := by
  rw [corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights]
  exact Comodule.formalCharacter_ofWeights _ _

/-- **The standard representation of `SL₂` has formal character `t + t⁻¹`**: on the diagonal
torus `{diag(t, t⁻¹)}` its weights are the fundamental weight and its negative, each of
multiplicity one. -/
theorem formalCharacter_standardComodule_two :
    letI := standardComodule k 2
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ))) (Fin 2 → k) :=
      Comodule.Corestrict (M := Fin 2 → k) (diagonalTorusCoordinateMap 1 k).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) (Fin 2 → k) =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 1) 1 +
        MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ -1) 1 := by
  rw [formalCharacter_standardComodule, Fin.sum_univ_two, diagonalTorusWeight_one_zero,
    diagonalTorusWeight_one_one]

end Character

end TauCeti.SpecialLinear
