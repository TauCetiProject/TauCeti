/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.PValuation.PadicallyClosed
import TauCeti.NumberTheory.Padics.ValuationSubring
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Invariants
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Finite extensions of `ℚ_p` are p-valued and p-adically closed

Let `F` be a finite extension of `ℚ_[p]` of degree `n`. The `p`-adic integers, the valuation
subring of Mathlib's `Padic.mulValuation`, form a henselian discrete valuation ring, so they have a
unique prolongation `W` to `F`, the integral closure of `ℤ_p` in `F`. It is free of rank `n` over
`ℤ_p`, so `W / pW` is an `n`-dimensional `𝔽_p`-vector space, with `p ^ n` elements: in the sense
of Prestel and Roquette, `F` with `W` is a p-valued field of p-rank `n`, and it is p-adically
closed of p-rank `n`.

The `p`-adic integers themselves, and likewise the valuation subring `ℤ_(p)` of `ℚ` for
Mathlib's `Rat.padicValuation p`, are p-valuations of p-rank `1`. They have ramification index
and residue degree `1`, so they are of type `(1, 1)`.

## Main results

* `TauCeti.Padic.isPValuation_mulValuation_valuationSubring`,
  `TauCeti.Rat.isPValuation_padicValuation_valuationSubring`: the valuation subrings of
  `Padic.mulValuation` and of `Rat.padicValuation p` are p-valuations of p-rank `1`. By
  `TauCeti.IsPValuation.ncard_Ico_eq_one` and `TauCeti.IsPValuation.natCard_residueField_eq` they
  have `e = f = d = 1`, and so they are of type `(1, 1)`.
* `TauCeti.Padic.isPValuation_of_comap_eq`: a valuation subring of a finite extension `F` of `ℚ_[p]`
  prolonging the `p`-adic integers is a p-valuation of p-rank `[F : ℚ_[p]]`.
* `TauCeti.Padic.existsUnique_comap_eq_isPValuation`: such a valuation subring exists and is unique.
* `TauCeti.Padic.isPadicallyClosed_of_comap_eq`: such a valuation subring is p-adically closed of
  p-rank `[F : ℚ_[p]]`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §§2–3.
-/

public section

namespace TauCeti.Padic

open _root_.Padic

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

variable (p) in
/-- The valuation subring `ℤ_[p]` of `Padic.mulValuation` is a p-valuation of p-rank `1`. -/
theorem isPValuation_mulValuation_valuationSubring :
    IsPValuation p 1 (mulValuation (p := p)).valuationSubring :=
  ⟨Fact.out, inferInstance, one_pos, by
    rw [natCard_mulValuation_valuationSubring_quotient_span_p, pow_one]⟩

variable (p) in
-- The check for `ℚ_p` with `ℤ_[p]`: `e = f = d = 1`, so it is of type `(1, 1)`.
example :
    (Set.Ico ((mulValuation (p := p)).valuationSubring.valuation p) 1).ncard = 1 ∧
      Nat.card (IsLocalRing.ResidueField (mulValuation (p := p)).valuationSubring) = p ∧
      IsPValuationOfType p 1 1 (mulValuation (p := p)).valuationSubring :=
  have h := isPValuation_mulValuation_valuationSubring p
  ⟨h.ncard_Ico_eq_one, h.natCard_residueField_eq, h.isPValuationOfType⟩

/-- **Finite extensions of `ℚ_p` are p-valued.** A valuation subring `W` of a finite extension `F`
of `ℚ_[p]` that prolongs the `p`-adic integers is a p-valuation of p-rank `[F : ℚ_[p]]`. -/
theorem isPValuation_of_comap_eq {W : ValuationSubring F}
    (hW : W.comap (algebraMap ℚ_[p] F) = (mulValuation (p := p)).valuationSubring) :
    IsPValuation p (Module.finrank ℚ_[p] F) W := by
  simpa only [one_mul] using (isPValuation_mulValuation_valuationSubring p).of_comap_eq hW

variable (p F) in
/-- A finite extension `F` of `ℚ_[p]` has a unique valuation subring prolonging the `p`-adic
integers, and it is a p-valuation of p-rank `[F : ℚ_[p]]`. -/
theorem existsUnique_comap_eq_isPValuation :
    ∃! W : ValuationSubring F, W.comap (algebraMap ℚ_[p] F) =
      (mulValuation (p := p)).valuationSubring ∧ IsPValuation p (Module.finrank ℚ_[p] F) W := by
  obtain ⟨W, hW, huniq⟩ :=
    ValuationSubring.existsUnique_comap_eq_of_henselianRing (L := F)
      (mulValuation (p := p)).valuationSubring
  exact ⟨W, ⟨hW, isPValuation_of_comap_eq hW⟩, fun W' hW' ↦ huniq W' hW'.1⟩

/-- **Finite extensions of `ℚ_p` are p-adically closed.** A valuation subring `W` of a finite
extension `F` of `ℚ_[p]` that prolongs the `p`-adic integers is p-adically closed of p-rank
`[F : ℚ_[p]]`: no proper algebraic extension of `F` in the universe of `F` carries a p-valuation
of p-rank `[F : ℚ_[p]]` prolonging `W`. -/
theorem isPadicallyClosed_of_comap_eq {W : ValuationSubring F}
    (hW : W.comap (algebraMap ℚ_[p] F) = (mulValuation (p := p)).valuationSubring) :
    IsPadicallyClosed p (Module.finrank ℚ_[p] F) W := by
  -- `ℤ_p` is p-valued of p-rank `[ℚ_p : ℚ_p] = 1`, as a prolongation of itself to `ℚ_p`.
  have h := isPValuation_of_comap_eq (F := ℚ_[p]) (W := (mulValuation (p := p)).valuationSubring)
    (by rw [Algebra.algebraMap_self, ValuationSubring.comap_id])
  rw [Module.finrank_self] at h
  simpa only [one_mul] using IsPadicallyClosed.of_comap_eq h hW

end TauCeti.Padic

namespace TauCeti.Rat

variable (p : ℕ) [Fact p.Prime]

/-- The valuation subring `ℤ_(p)` of `Rat.padicValuation p` is a p-valuation of p-rank `1`. -/
theorem isPValuation_padicValuation_valuationSubring :
    IsPValuation p 1 (Rat.padicValuation p).valuationSubring :=
  ⟨Fact.out, inferInstance, one_pos, by
    rw [Rat.natCard_padicValuation_valuationSubring_quotient_span_p, pow_one]⟩

end TauCeti.Rat
