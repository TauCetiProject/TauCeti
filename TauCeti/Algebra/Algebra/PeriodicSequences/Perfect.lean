/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Algebra.PeriodicSequences

/-!
# Periodic sequences over a perfect semiring

For a commutative semiring `R` and an `R`-algebra `S`, the semiring
`TauCeti.periodicSequences R S` of periodic sequences, a subalgebra of `ℕ → S`, is perfect when `S`
is, that is, when `x ↦ x ^ p` is a bijection of `S` (`TauCeti.periodicSequences.perfectRing`): the
`p`-th power acts termwise, and a sequence is periodic exactly when its termwise image under this
bijection is.

## Main results

* `TauCeti.periodicSequences.perfectRing`: `periodicSequences R S` is perfect when `S` is.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.perfectRing`). Generalized
  from commutative `O♭`-algebras to algebras over any commutative semiring.
-/

public section

namespace TauCeti.periodicSequences

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] (p : ℕ)

/-- If `x ↦ x ^ p` is a bijection of `S`, it is one of the semiring of periodic sequences over `S`:
it acts termwise, and a sequence is periodic exactly when its termwise image is. -/
instance perfectRing [PerfectRing S p] : PerfectRing (periodicSequences R S) p where
  bijective_frobenius := by
    let e₀ : S ≃ S := .ofBijective (fun x ↦ x ^ p) PerfectRing.bijective_frobenius
    let e : (ℕ → S) ≃ (ℕ → S) := (Equiv.refl ℕ).arrowCongr e₀
    have h_mem (f : ℕ → S) : f ∈ periodicSequences R S ↔ e f ∈ periodicSequences R S := by
      simp only [mem_periodicSequences_iff]
      refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · simp [e, e₀, h k]
      · exact e₀.injective (by simpa [e] using h k)
    exact (e.subtypeEquiv h_mem).bijective

end TauCeti.periodicSequences
