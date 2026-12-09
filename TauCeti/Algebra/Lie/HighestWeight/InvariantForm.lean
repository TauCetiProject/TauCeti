/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import Mathlib.Algebra.Lie.InvariantForm
import TauCeti.Algebra.Lie.HighestWeight.Endomorphism
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility

/-!
# Invariant forms on cyclic highest weight modules

This file provides the flip-scalar restriction criterion for invariant forms on
finite-dimensional cyclic highest weight modules over a characteristic-zero splitting field.
The flip scalar is detected on any subspace with nonzero restriction, without stability under
the whole Lie algebra.

Irreducibility is supplied by `HighestWeight.CompleteReducibility`, scalar endomorphisms by
`HighestWeight.Endomorphism`, and nondegeneracy and proportionality by `Algebra.Lie.Dual`.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, Proposition 32.14.
-/

public section

open LieAlgebra _root_.LieModule Module

namespace TauCeti

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M] {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}

/-- In the characteristic-zero splitting Cartan setting, the flip scalar of an invariant form on
a finite-dimensional cyclic highest weight module is detected on any subspace with nonzero
restriction, in particular on a distinguished principal `sl₂` summand. -/
theorem IsHighestWeightVector.flip_eq_smul_iff_restrict_of_lieInvariant
    (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)
    {B : LinearMap.BilinForm K M} (hBL : B.lieInvariant L)
    (W : Submodule K M) (hW : B.restrict W ≠ 0) (s : K) :
    B.flip = s • B ↔ (B.restrict W).flip = s • B.restrict W := by
  have _i := isIrreducible_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen
  exact LinearMap.BilinForm.flip_eq_smul_iff_restrict_of_lieInvariant_of_isIrreducible
    (hv.exists_eq_smul_id hgen) hBL W hW s

end TauCeti
