/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.BaseChange
public import TauCeti.Algebra.Lie.Sl2.Straightening

/-!
# Opposite-root straightening over the full Chevalley lattice

In every rank, rationalized opposite Chevalley root vectors satisfy the `sl₂`
relations with their actual coroot in the full cocharacter lattice. This module proves
their divided-power straightening formula, using
`TauCeti.Sl2.dividedPower_ι_e_mul_dividedPower_ι_f`.

For coefficient integrality, combine the `TauCeti.UniversalEnvelopingAlgebra` theorem
`ringChoose_add_intCast_mem_closure_kostantCartanGenerators_of_mem_span`
in `Kostant.CartanLattice` with `tmul_cartan_mem_span_tmul_cartan_basis`
in `Chevalley.BaseChange`. These results retain all central toral directions and require
no integral splitting of the coroot.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open scoped TensorProduct

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

attribute [local instance] TauCeti.moduleNNRat

open TauCeti.Associative Finset

local notation "ιℚ" => _root_.UniversalEnvelopingAlgebra.ι ℚ

/-- The opposite-root straightening formula in the rational enveloping algebra of the
full Chevalley Lie algebra. The middle argument is the actual coroot in `Y`.
This calculation works in every rank. -/
theorem dividedPower_root_mul_dividedPower_root_reflectionPerm (i : ι) (m n : ℕ) :
    dividedPower m (ιℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i)) *
        dividedPower n (ιℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) =
      ∑ k ∈ range (min m n + 1),
        dividedPower (n - k) (ιℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))) *
          Ring.choose (ιℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i)) -
            (m + n : ℕ) + (2 * k : ℕ)) k *
          dividedPower (m - k) (ιℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i)) := by
  apply TauCeti.Sl2.dividedPower_ι_e_mul_dividedPower_ι_f
  · exact tmul_root_lie_tmul_root_reflectionPerm c i
  · exact tmul_cartan_coroot_lie_tmul_root c i
  · exact tmul_cartan_coroot_lie_tmul_root_reflectionPerm c i

end RootPairing.ChevalleyLieAlgebra
