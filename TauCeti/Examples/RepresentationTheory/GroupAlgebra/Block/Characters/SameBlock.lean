/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.CharacterTable.SameBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.SameBlock
public import TauCeti.RingTheory.Cyclotomic.ComplexField
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField

/-!
# Regression examples: the principal block of `S₃` at a place over `2`

Let `M` be a maximal ideal of the algebraic integers that contains `2`, let `F = ℚ(ζ₆) ⊆ ℂ`, and let
`O` be the valuation ring of the completion of `F` at the place below `M`. By
`TauCeti.setOf_sameBlock_one_eq_complexBlockCharacters` the complex characters of the principal
block of `O[S₃]` are the irreducible characters congruent to the trivial one modulo `M`, so the
computations with `TauCeti.SameBlock` show that the sign character belongs to the principal block
and that the standard character does not.
-/

public section

open CategoryTheory IsLocalRing MonoidAlgebra TauCeti.Cyclotomic

namespace TauCeti.SameBlockExamples

/-- The symmetric group `S₃`. -/
local notation "S₃" => Equiv.Perm (Fin 3)

variable {M : Ideal (integralClosure ℤ ℂ)} [M.IsMaximal]

/-- The completion of `ℚ(ζ₆)` at the place below `M`. -/
local notation "Fᵥ" => IsDedekindDomain.HeightOneSpectrum.adicCompletion (complexField 6)
  (heightOneSpectrumUnder (complexField 6) M)

/-- The valuation ring of the completion of `ℚ(ζ₆)` at the place below `M`. -/
local notation "Oᵥ" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers (complexField 6)
  (heightOneSpectrumUnder (complexField 6) M)

private theorem scalarSchur (V : FDRep (complexField 6) S₃) (_ : Simple V) :
    Module.finrank (complexField 6) (V ⟶ V) = 1 :=
  finrank_end_eq_one_of_isPrimitiveRoot (complexField.isPrimitiveRoot_zeta 6)
    (Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)) V

/-- The sign character belongs to the principal block of `S₃` at a place over `2`. -/
theorem sign_mem_complexBlockCharacters_principal (h2 : (2 : integralClosure ℤ ℂ) ∈ M)
    {b : Subalgebra.center Oᵥ (MonoidAlgebra Oᵥ S₃)} (hb : IsBlockIdempotent b)
    (hb₀ : centerMapRingHom S₃ (residue Oᵥ) b = principalBlockIdempotent (ResidueField Oᵥ) S₃) :
    (fun σ : S₃ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) ∈
      complexBlockCharacters (complexField 6) Fᵥ (b : MonoidAlgebra Oᵥ S₃) := by
  refine (setOf_sameBlock_one_eq_complexBlockCharacters scalarSchur hb hb₀).subset ⟨?_, ?_⟩
  · exact MonoidHom.coe_mem_irreducibleCharacters
      ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign)
  · exact sameBlock_sign_one M h2

/-- The standard character `σ ↦ #fix(σ) - 1` does not belong to the principal block of `S₃` at a
place over `2`. -/
theorem standard_notMem_complexBlockCharacters_principal (h2 : (2 : integralClosure ℤ ℂ) ∈ M)
    {b : Subalgebra.center Oᵥ (MonoidAlgebra Oᵥ S₃)} (hb : IsBlockIdempotent b)
    (hb₀ : centerMapRingHom S₃ (residue Oᵥ) b = principalBlockIdempotent (ResidueField Oᵥ) S₃) :
    (fun σ : S₃ ↦ ((Finset.univ.filter fun i ↦ σ i = i).card : ℂ) - 1) ∉
      complexBlockCharacters (complexField 6) Fᵥ (b : MonoidAlgebra Oᵥ S₃) := by
  intro h
  exact not_sameBlock_standard_one M h2 (Ideal.IsMaximal.ne_top inferInstance)
    ((setOf_sameBlock_one_eq_complexBlockCharacters scalarSchur hb hb₀).superset h).2

end TauCeti.SameBlockExamples
