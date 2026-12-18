/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.FieldTheory.PExtension.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Valuations on a `P`-closed field

Every valuation on a `P`-closed field has a `P`-closed residue field and a value group divisible
by every `P`-number. Applied to a coarsening, the first result lets one continue by induction
with the induced valuation on its residue field. The second supplies divisibility at the final
residue prime even when the coarse residue field has characteristic zero.

The residue statement holds for any integrally closed local domain with the given fraction
field. Mathlib's `Polynomial.lifts_and_natDegree_eq_and_monic` and Gauss's lemma let us test
closedness one irreducible polynomial at a time, without any separability hypothesis.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), proof of Theorem 2.6.6, p. 112.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

variable {P : Set ℕ} {K : Type*} [Field K]

/-- The residue field of an integrally closed local domain with `P`-closed fraction field is
`P`-closed. In particular, for any `V : ValuationSubring K`, use `h.residueField V`. -/
theorem IsPClosed.residueField (h : IsPClosed P K) (R : Type*) [CommRing R] [IsLocalRing R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K] :
    IsPClosed P (ResidueField R) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  refine isPClosed_iff_forall_monic_irreducible.mpr fun f hf hirr hd ↦ ?_
  obtain ⟨g, rfl, hdeg, hg⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective residue_surjective f) hf
  have hgirr : Irreducible (g.map (algebraMap R K)) :=
    hg.irreducible_iff_irreducible_map_fraction_map.mp
      (Monic.irreducible_of_irreducible_map (residue R) g hg hirr)
  have heq := (hg.natDegree_map (algebraMap R K)).trans hdeg
  rw [← heq] at hd ⊢
  exact h.natDegree_eq_one hgirr hd

/-- The value group of any valuation on a `P`-closed field is divisible by each `P`-number. -/
theorem IsPClosed.surjective_pow_valueGroup (h : IsPClosed P K) (V : ValuationSubring K)
    {n : ℕ} (hn : IsPNumber P n) :
    Function.Surjective fun γ : V.ValueGroupˣ ↦ γ ^ n := by
  intro γ
  obtain ⟨a, ha⟩ := V.valuation_surjective γ
  obtain ⟨b, rfl⟩ := h.surjective_pow hn a
  rw [map_pow] at ha
  exact (exists_unit_eq_pow_iff.mpr ⟨V.valuation b, ha.symm⟩).imp fun _ he ↦ he.symm

end TauCeti
