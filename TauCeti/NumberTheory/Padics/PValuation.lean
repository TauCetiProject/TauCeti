/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.PValuation.PadicallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.NumberTheory.Padics.ValuationSubring
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.Integral.ResidueDegree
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

Two quadratic extensions show the extreme splittings of `d = e · f`, checked at the end of the
file. In `ℚ_p(√p)`, the root field of the Eisenstein polynomial `X ^ 2 - p`, the prolongation of
`ℤ_p` is totally ramified: `d = 2`, `e = 2` and `f = 1`. In the root field of a monic quadratic
polynomial over `ℤ_p` whose reduction modulo `p` is irreducible, the prolongation is unramified:
`d = 2`, `e = 1` and `f = 2`.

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
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter I, §6.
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

/-! ### The checks `ℚ_p(√p)` and the unramified quadratic extension

In `ℚ_p(√p)`, the root field of the Eisenstein polynomial `X ^ 2 - p`, the value of `√p` is a
square root of `|p|`, so `e = 2`, `f = 1` and `d = 2`. In the root field of a monic quadratic
polynomial over `ℤ_p` whose reduction is irreducible over the residue field `𝔽_p`, the residue
field contains a root of that reduction, so `f = 2`, `e = 1` and `d = 2`. -/

section Checks

open Polynomial IsLocalRing

variable (p)

-- `X ^ 2 - p` is irreducible over `ℚ_[p]`, being Eisenstein at `p` over `ℤ_[p]`.
example : Irreducible (X ^ 2 - C (p : ℚ_[p])) := by
  simpa [Polynomial.map_sub, map_natCast] using
    (isEisensteinAt_X_pow_sub_C_of_irreducible PadicInt.irreducible_p two_pos
      ).irreducible_map_of_isFractionRing (K := ℚ_[p]) (by rw [natDegree_X_pow_sub_C]; omega)

-- The check for `ℚ_p(√p)`: `d = 2`, `e = 2` and `f = 1`.
example [Fact (Irreducible (X ^ 2 - C (p : ℚ_[p])))]
    {W : ValuationSubring (AdjoinRoot (X ^ 2 - C (p : ℚ_[p])))}
    (hW : W.comap (algebraMap ℚ_[p] _) = (mulValuation (p := p)).valuationSubring) :
    IsPValuation p 2 W ∧ (Set.Ico (W.valuation p) 1).ncard = 2 ∧
      Nat.card (ResidueField W) = p := by
  have hf : X ^ 2 - C (p : ℚ_[p]) ≠ 0 := X_pow_sub_C_ne_zero two_pos _
  have := (AdjoinRoot.powerBasis hf).finite
  have h := isPValuation_of_comap_eq hW
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C] at h
  have hroot := AdjoinRoot.eval₂_root (X ^ 2 - C (p : ℚ_[p]))
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot
  have hx : W.valuation (AdjoinRoot.root _) ^ 2 = W.valuation p := by
    rw [← map_pow, hroot, map_natCast (AdjoinRoot.of (X ^ 2 - C (p : ℚ_[p])))]
  exact ⟨h, h.ncard_Ico_eq_of_valuation_pow_eq hx, h.natCard_residueField_eq_of_valuation_pow_eq hx⟩

-- There is a monic quadratic polynomial over `ℤ_p` with irreducible reduction modulo `p`, and it
-- is irreducible over `ℚ_[p]`.
example : ∃ g : (mulValuation (p := p)).valuationSubring[X], g.Monic ∧ g.natDegree = 2 ∧
    Irreducible (g.map (residue _)) ∧ Irreducible (g.map (algebraMap _ ℚ_[p])) := by
  have := (isPValuation_mulValuation_valuationSubring p).finite_residueField
  obtain ⟨g₀, hm₀, hirr₀, hdeg₀⟩ := TauCeti.exists_monic_irreducible_natDegree_eq
    (ResidueField (mulValuation (p := p)).valuationSubring) 2 two_pos
  obtain ⟨g, hg₀, hdeg, hg⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts _ |>.mpr (map_surjective _ residue_surjective g₀)) hm₀
  subst hg₀
  exact ⟨g, hg, hdeg.trans hdeg₀, hirr₀, (hg.irreducible_iff_irreducible_map_fraction_map).mp
    (Monic.irreducible_of_irreducible_map _ _ hg hirr₀)⟩

-- The check for the unramified quadratic extension: `d = 2`, `e = 1` and `f = 2`.
example {g : (mulValuation (p := p)).valuationSubring[X]} (hg : g.Monic) (hdeg : g.natDegree = 2)
    (hirr : Irreducible (g.map (residue _))) [Fact (Irreducible (g.map (algebraMap _ ℚ_[p])))]
    {W : ValuationSubring (AdjoinRoot (g.map (algebraMap _ ℚ_[p])))}
    (hW : W.comap (algebraMap ℚ_[p] _) = (mulValuation (p := p)).valuationSubring) :
    IsPValuation p 2 W ∧ (Set.Ico (W.valuation p) 1).ncard = 1 ∧
      Nat.card (ResidueField W) = p ^ 2 := by
  have hf : g.map (algebraMap _ ℚ_[p]) ≠ 0 := (hg.map _).ne_zero
  have := (AdjoinRoot.powerBasis hf).finite
  have h := isPValuation_of_comap_eq hW
  rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, hg.natDegree_map, hdeg] at h
  have := h.finite_residueField
  have hk := W.natCard_pow_natDegree_le_natCard_residueField hW hg hirr
    (AdjoinRoot.eval₂_root (g.map (algebraMap _ ℚ_[p])))
  rw [(isPValuation_mulValuation_valuationSubring p).natCard_residueField_eq, hdeg] at hk
  exact ⟨h, h.ncard_Ico_eq_one_of_pow_le hk, h.natCard_residueField_eq_of_pow_le hk⟩

end Checks

end TauCeti.Padic

namespace TauCeti.Rat

variable (p : ℕ) [Fact p.Prime]

/-- The valuation subring `ℤ_(p)` of `Rat.padicValuation p` is a p-valuation of p-rank `1`. -/
theorem isPValuation_padicValuation_valuationSubring :
    IsPValuation p 1 (Rat.padicValuation p).valuationSubring :=
  ⟨Fact.out, inferInstance, one_pos, by
    rw [Rat.natCard_padicValuation_valuationSubring_quotient_span_p, pow_one]⟩

end TauCeti.Rat
