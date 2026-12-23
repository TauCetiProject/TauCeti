/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Algebra.PeriodicSequences

/-!
# Periodic sequences over a perfect ring

For a commutative semiring `R` and a commutative `R`-algebra `S` of exponential characteristic
`p`, the ring `TauCeti.periodicSequences R S` of periodic sequences has exponential characteristic
`p` (`TauCeti.periodicSequences.expChar`), and it is perfect when `S` is
(`TauCeti.periodicSequences.perfectRing`): Frobenius acts termwise, and a sequence is periodic
exactly when its termwise image under the bijection Frobenius of `S` is.

## Main results

* `TauCeti.periodicSequences.expChar`: `periodicSequences R S` has the exponential characteristic
  of `S`.
* `TauCeti.periodicSequences.perfectRing`: `periodicSequences R S` is perfect when `S` is.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.perfectRing`). Generalized
  from `O♭`-algebras to algebras over any commutative semiring.
-/

public section

namespace TauCeti.periodicSequences

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (p : ℕ) [ExpChar S p]

/-- The ring of periodic sequences over `S` has the exponential characteristic of `S`: it is a
subring of `ℕ → S`, into which `S` embeds by constants. -/
instance expChar : ExpChar (periodicSequences R S) p :=
  have : ExpChar (ℕ → S) p :=
    expChar_of_injective_ringHom (f := Pi.constRingHom ℕ S) Function.const_injective p
  (periodicSequences R S).val.toRingHom.expChar Subtype.val_injective p

/-- If `S` is perfect of exponential characteristic `p`, so is the ring of periodic sequences over
`S`: Frobenius acts termwise, and a sequence is periodic exactly when its termwise image is. -/
instance perfectRing [PerfectRing S p] : PerfectRing (periodicSequences R S) p where
  bijective_frobenius := by
    let e : (ℕ → S) ≃ (ℕ → S) := (Equiv.refl ℕ).arrowCongr (frobeniusEquiv S p).toEquiv
    have h_mem (f : ℕ → S) : f ∈ periodicSequences R S ↔ e f ∈ periodicSequences R S := by
      simp only [mem_periodicSequences_iff]
      refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · simp [e, h k]
      · exact (frobeniusEquiv S p).injective (by simpa [e] using h k)
    exact (e.subtypeEquiv h_mem).bijective

end TauCeti.periodicSequences
