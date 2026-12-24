/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# The trivial representation of `SL₂` and the constant forms

The binary forms of degree zero are the constants, on which `SL₂` acts trivially. This file gives
the isomorphism from the unit object of the category of finitely generated representations of `SL₂`
to the binary forms of degree zero, over every commutative ring.

## Main definitions

* `TauCeti.SpecialLinear.unitIsoConstantForms`: the isomorphism `c ↦ C c`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] polynomialComodule

variable (R : Type u) [CommRing R]

/-- The constant polynomials, as a morphism from the trivial comodule. -/
private noncomputable def constantPolynomial :
    letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
    Comodule.Hom R (coordinateHopfAlgebra R 2) R (MvPolynomial (Fin 2) R) :=
  letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
  { LinearMap.toSpanSingleton R _ (1 : MvPolynomial (Fin 2) R) with
    map_coact := LinearMap.ext_ring <| by
      simp [Comodule.polynomial_coact_apply, Algebra.TensorProduct.one_def] }

private theorem constantPolynomial_apply (c : R) :
    letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
    constantPolynomial R c = MvPolynomial.C c :=
  (MvPolynomial.C_eq_smul_one (σ := Fin 2)).symm

/-- The constant forms, as a morphism from the trivial comodule. -/
private noncomputable def constantForm :
    letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
    Comodule.Hom R (coordinateHopfAlgebra R 2) R (binaryForms R 0) :=
  letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
  (constantPolynomial R).codRestrictOfInjective (Subcomodule.subtype _)
    (Subcomodule.subtype_injective _) fun c ↦ LinearMap.mem_range.mpr
      ⟨⟨MvPolynomial.C c, mem_binaryForms.mpr (MvPolynomial.isHomogeneous_C _ c)⟩,
        (Subcomodule.subtype_apply _ _).trans (constantPolynomial_apply R c).symm⟩

private theorem coe_constantForm (c : R) :
    letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
    (constantForm R c : MvPolynomial (Fin 2) R) = MvPolynomial.C c := by
  let _ := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
  rw [← Subcomodule.subtype_apply, constantForm, Comodule.Hom.codRestrictOfInjective_comp_apply,
    constantPolynomial_apply]

private theorem constantForm_bijective :
    letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
    Function.Bijective (constantForm R) := by
  let _ := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
  refine ⟨fun a b h ↦ MvPolynomial.C_injective (Fin 2) R ?_, fun f ↦ ?_⟩
  · rw [← coe_constantForm, ← coe_constantForm, h]
  · have hf : (f : MvPolynomial (Fin 2) R).totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr (mem_binaryForms.mp f.property)
    exact ⟨_, Subtype.ext ((coe_constantForm R _).trans
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf).symm)⟩

/-- **The trivial representation of `SL₂` is isomorphic to the binary forms of degree zero**, by
`c ↦ C c`, over every commutative ring. -/
noncomputable def unitIsoConstantForms :
    𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) ≅
      FGComoduleCat.of (binaryForms R 0) :=
  letI := Comodule.trivial (R := R) (C := coordinateHopfAlgebra R 2) (M := R)
  FGComoduleCat.isoOfLinearEquiv
    (M := 𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)))
    (N := FGComoduleCat.of (binaryForms R 0))
    (LinearEquiv.ofBijective (constantForm R).toLinearMap (constantForm_bijective R))
    (constantForm R).map_coact

variable {R}

@[simp]
theorem coe_unitIsoConstantForms_hom_apply (c : R) :
    (((unitIsoConstantForms R).hom c : binaryForms R 0) : MvPolynomial (Fin 2) R) =
      MvPolynomial.C c :=
  coe_constantForm R c

end TauCeti.SpecialLinear
