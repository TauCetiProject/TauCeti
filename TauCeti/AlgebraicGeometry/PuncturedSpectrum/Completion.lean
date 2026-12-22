/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum

/-!
# Punctured spectrum of the completion

For a Noetherian local ring `(R, 𝔪)` (more generally, one whose maximal ideal `𝔪` is finitely
generated), the `𝔪`-adic completion `R̂` is a local `R`-algebra whose maximal ideal is generated
by `𝔪` (Mathlib's `AdicCompletion.maximalIdeal_eq_map_of_fg`). Hence the closed point is the only
point of `Spec R̂` over the closed point of `Spec R`, and the punctured spectrum of `R̂` is the
preimage of the punctured spectrum of `R`. The analogues for the henselization and the strict
henselization are in `TauCeti.AlgebraicGeometry.PuncturedSpectrum.Henselization`.

## Main results

* `TauCeti.IsLocalRing.preimage_puncturedSpectrum_adicCompletion`: for a Noetherian local ring,
  the punctured spectrum of the `𝔪`-adic completion is the preimage of that of `R`.

## References

* K. Česnavičius, *Purity for the Brauer group*, Duke Math. J. 168 (2019), §1.5.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Proposition 10.16.
-/

public section

open AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- For a Noetherian local ring `R`, the punctured spectrum of the `𝔪`-adic completion is the
preimage of the punctured spectrum of `R`. -/
theorem preimage_puncturedSpectrum_adicCompletion [IsNoetherianRing R] :
    Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))) ⁻¹ᵁ
        puncturedSpectrum R =
      puncturedSpectrum (AdicCompletion (maximalIdeal R) R) :=
  preimage_puncturedSpectrum_of_map_eq
    (AdicCompletion.maximalIdeal_eq_map_of_fg (IsNoetherian.noetherian _)).symm

end TauCeti.IsLocalRing
