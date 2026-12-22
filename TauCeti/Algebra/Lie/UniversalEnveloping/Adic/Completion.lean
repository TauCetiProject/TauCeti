/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.PBW
public import TauCeti.RingTheory.FilteredAlgebra.ExtendedIdeal

import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Integral adic completion of a universal enveloping algebra

For an ideal `I` of the scalar ring, `I.envelopingAdicCompletion L` is the integral inverse limit of
`U(L) / Iⁿ U(L)`. In particular `I = Ideal.span {π}` gives the integral scalar-adic
completed enveloping `R`-algebra of a Lie lattice. The positive-order quotient convention
of `AlgFiltration` retains
`U(L) / I^(k+1) U(L)` at order `k`.

When the underlying `R`-module of the Lie algebra is free, its PBW basis makes the ordinary
enveloping algebra free over `R`.
Thus `I`-adic separatedness of `R` implies separatedness of the enveloping algebra, giving an
embedding into its completion without finite-rank or noetherian hypotheses.
See `TauCeti.Algebra.Lie.UniversalEnveloping.Adic.PBW` for finitely supported PBW coordinates
in `R / Iⁿ` on the finite-order quotients and coordinatewise reduction between finite orders.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 and §10.4.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §§3–4.
-/

public section

namespace Ideal

universe u v

variable {R : Type u} [CommRing R] (I : Ideal R) (L : Type v)
  [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- The integral scalar-adic completed enveloping algebra, on the carrier of compatible
families in the finite-order quotient rings. -/
abbrev envelopingAdicCompletion := (I.envelopingAdicFiltration L).completion

/-- The canonical algebra map into the integral scalar-adic completed enveloping algebra. -/
abbrev envelopingAdicToCompletionₐ : U →ₐ[R] I.envelopingAdicCompletion L :=
  I.extendedIdealToCompletionₐ U

/-- The canonical map into the integral completion is injective when `L` is free as an
`R`-module and `R` is `I`-adically separated. Finite rank and completeness are not needed. -/
theorem envelopingAdicToCompletionₐ_injective [Module.Free R L] [IsHausdorff I R] :
    Function.Injective (I.envelopingAdicToCompletionₐ L) := by
  classical
  let b := Module.Free.chooseBasis R L
  let : LinearOrder (Module.Free.ChooseBasisIndex R L) :=
    IsWellOrder.linearOrder WellOrderingRel
  let : Module.Free R U := Module.Free.of_basis b.pbwBasis
  let : IsHausdorff I U := IsHausdorff.of_free I U
  exact I.extendedIdealToCompletionₐ_injective_of_isHausdorff

end Ideal
