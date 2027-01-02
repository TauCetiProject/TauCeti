/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TwistedCharacter
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Twisted
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Twisted characters are twisted class functions

Let `M` be a representation of an affine group `G = Spec H` over `k`, let `F` be a linear
endomorphism of `M`, and let `σ` be an endomorphism of `G`. If `F g = σ(g) F` on `M` for all points
`g`, then the twisted character of `F`, the trace of `u F` for the universal point `u`, is a twisted
class function for `σ`. If `H ⊗ M` is free over `H`, then this is the function `g ↦ tr(g F | M)`. If
`M` is free of finite rank over `k`, then all coefficients of the characteristic polynomial of `u F`
are twisted class functions.

## Main results

* `TauCeti.Comodule.twistedCharacter_mem_twistedClassFunctions`: twisted characters are twisted
  class functions.
* `TauCeti.Comodule.coeff_twistedCharpoly_mem_twistedClassFunctions`: so are the coefficients of the
  twisted characteristic polynomial.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open Module TensorProduct WithConv

namespace TauCeti.Comodule

variable {k H M : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] {σ : H →ₐc[k] H} {F : End k M}

/-- **Twisted characters are twisted class functions.** Let `F` be a morphism from `M` to its twist
by `σ`, that is `F g = σ(g) F` for all points `g`. Then the twisted character of `F` is a twisted
class function for `σ`. If `H ⊗ M` is not free over `H`, then it is zero. -/
theorem twistedCharacter_mem_twistedClassFunctions
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) :
    twistedCharacter k H M F ∈ σ.twistedClassFunctions := by
  by_cases hfree : Module.Free H (H ⊗[k] M)
  swap
  · rw [twistedCharacter_eq_zero_of_not_free hfree]
    exact zero_mem _
  rw [BialgHom.mem_twistedClassFunctions_iff_forall]
  intro A _ _ g x
  rw [AlgHom.apply_twistedCharacter, AlgHom.apply_twistedCharacter,
    endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearMap.trace_linearEquiv_conj]

/-- **The coefficients of the twisted characteristic polynomial are twisted class functions**, if
`F` is a morphism from `M` to its twist by `σ`. -/
theorem coeff_twistedCharpoly_mem_twistedClassFunctions {k H M : Type*} [CommSemiring k]
    [CommRing H] [HopfAlgebra k H] [AddCommMonoid M] [Module k M] [Comodule k H M]
    [Module.Free k M] [Module.Finite k M] {σ : H →ₐc[k] H} {F : End k M}
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F) (n : ℕ) :
    (twistedCharpoly k H M F).coeff n ∈ σ.twistedClassFunctions := by
  rw [BialgHom.mem_twistedClassFunctions_iff_forall_commRing]
  intro A _ _ g x
  rw [AlgHom.apply_coeff_twistedCharpoly, AlgHom.apply_coeff_twistedCharpoly,
    endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearEquiv.charpoly_conj]

end TauCeti.Comodule
