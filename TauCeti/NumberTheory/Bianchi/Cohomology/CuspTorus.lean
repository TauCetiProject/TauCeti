/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Unipotent
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Group cohomology for a Bianchi cusp torus

The unipotent stabilizer of a cusp of a neat Bianchi group is a lattice `ℤ ω₁ + ℤ ω₂` in `ℂ`, and
on `Eₙ = Symⁿ ℂ² ⊗ conj Symⁿ ℂ²` the period `ω` acts by `Symⁿ (1 + ω N) ⊗ Symⁿ (1 + conj ω N)`
for the raising operator `N`. This file computes the group cohomology of `ℤ²` with such
coefficients, which is the algebraic input for the cohomology of a cusp torus with coefficients in
`Eₙ`. Identifying the cohomology of the torus with this group cohomology is not part of this file.

The coefficients are those of `TauCeti.TameCohomology.finrank_H0_eq_one_of_unipotent` with
`a, b, c, d = ω₁, conj ω₁, ω₂, conj ω₂`. The determinant `ω₁ conj ω₂ - conj ω₁ ω₂` is nonzero
because `ω₁` and `ω₂` are linearly independent over `ℝ`
(`TauCeti.linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero`).

## Main results

* `TauCeti.Bianchi.finrank_H0_eq_one_of_unipotent_of_linearIndependent`,
  `TauCeti.Bianchi.finrank_H1_eq_two_of_unipotent_of_linearIndependent` and
  `TauCeti.Bianchi.finrank_H2_eq_one_of_unipotent_of_linearIndependent`: for complex numbers
  `ω₁`, `ω₂` linearly independent over `ℝ`, the cohomology has dimensions `1, 2, 1`.

## References

* T. Finis, F. Grunewald and P. Tirao, *The cohomology of lattices in `SL(2, ℂ)`*, Experiment.
  Math. 19 (2010), Section 1, equations (1.2)–(1.8).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200 (2024),
  123–152, arXiv:2201.11190v2, Corollary 1.3 and equation (2).
-/

public section

open Module SymmetricPower LinearMap TensorProduct ComplexConjugate

namespace TauCeti.Bianchi

open _root_.groupCohomology TauCeti.GraphOfGroups TauCeti.TameCohomology

variable {Γ M M' : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {N : End ℂ M} {N' : End ℂ M'} {n m : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator ((1 : ℕ) : ℤ) 1} ≃* Γ)
  (ρ : Representation ℂ Γ (Sym[ℂ]^n M ⊗[ℂ] Sym[ℂ]^m M')) {ω₁ ω₂ : ℂ}

/-- **`H⁰` for a Bianchi cusp torus.** Let `ω₁`, `ω₂` be complex numbers, linearly independent
over `ℝ`, and let `τ` act on `Symⁿ M ⊗ Symᵐ M'` by `Symⁿ (1 + ω₁ N) ⊗ Symᵐ (1 + conj ω₁ N')` and
`F` by `Symⁿ (1 + ω₂ N) ⊗ Symᵐ (1 + conj ω₂ N')`. Then the invariants form a line. With `M'` the
conjugate of `M` and `m = n`, this is the computation needed for `Eₙ` on a cusp torus with periods
`ω₁`, `ω₂`, once that cohomology is identified with group cohomology (not done here). -/
theorem finrank_H0_eq_one_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H0 (Rep.of ρ)) = 1 :=
  finrank_H0_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

/-- **`H¹` for a Bianchi cusp torus.** With the action of
`TauCeti.Bianchi.finrank_H0_eq_one_of_unipotent_of_linearIndependent`, `H¹` has dimension
two. -/
theorem finrank_H1_eq_two_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H1 (Rep.of ρ)) = 2 :=
  finrank_H1_eq_two_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

/-- **`H²` for a Bianchi cusp torus.** With the action of
`TauCeti.Bianchi.finrank_H0_eq_one_of_unipotent_of_linearIndependent`, `H²` is a line. -/
theorem finrank_H2_eq_one_of_unipotent_of_linearIndependent (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hM : finrank ℂ M = 2) (hM' : finrank ℂ M' = 2)
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (hN' : IsNilpotent N') (hN'0 : N' ≠ 0)
    (hτ : ρ (e (.of false)) = TensorProduct.map (map (1 + ω₁ • N)) (map (1 + conj ω₁ • N')))
    (hF : ρ (e (.of true)) = TensorProduct.map (map (1 + ω₂ • N)) (map (1 + conj ω₂ • N'))) :
    finrank ℂ (H2 (Rep.of ρ)) = 1 :=
  finrank_H2_eq_one_of_unipotent e ρ hM hM' hN hN0 hN' hN'0
    (linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero.1 hω) hτ hF

end TauCeti.Bianchi
