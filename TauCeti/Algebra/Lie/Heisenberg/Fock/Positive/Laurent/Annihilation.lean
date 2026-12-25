/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Laurent.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Annihilation

/-!
# Strictly positive modes and the Laurent annihilation factor

Strictly positive modes commute with every Laurent coefficient of the annihilation
factor. This gives the vanishing contribution of this factor to the oscillator field's
positive-mode commutator in Laurent series form.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Every positive mode commutes with every coefficient of the full positive Laurent factor. -/
theorem annihilation_positiveExponentialLaurent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) (p : HeisenbergFockSpace R H) :
    (positiveExponentialLaurent B h p).map (annihilation B n u).toLinearMap =
      positiveExponentialLaurent B h (annihilation B n u p) := by
  ext k
  simp only [HahnSeries.map_coeff, Derivation.coeFn_coe]
  rw [positiveExponentialLaurent_coeff, positiveExponentialLaurent_coeff]
  split_ifs with hk
  · have he := congrArg (fun f : Polynomial (HeisenbergFockSpace R H) ↦ f.coeff (-k).toNat)
      (annihilation_positiveExponential B n u h p)
    simpa only [Derivation.coeff_mapCoeffsToPolynomial] using he
  · exact map_zero _

end TauCeti.HeisenbergFockSpace
