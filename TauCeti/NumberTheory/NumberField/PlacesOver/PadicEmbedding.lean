/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Place
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring

/-!
# Finite places given by `p`-adic embeddings

Let `L` be a field algebraic over `ℚ`, of finite or infinite degree. A finite place `w` of `L` over
a prime number `p` is `x ↦ ‖e x‖` for an embedding `e : L →+* ℚ_pᵃˡᵍ`. This is the `p`-adic
counterpart of the description of the infinite places by complex embeddings
(`AbsoluteValue.Place.exists_forall_apply_eq_norm`). It reduces questions about `w` to questions
about a subfield of `ℚ_pᵃˡᵍ`.

## Main results

* `AbsoluteValue.valuationSubring_eq_comap_integerValuationSubring`: the valuation subring of
  `x ↦ ‖e x‖` is the preimage of the ring of integers of `ℚ_pᵃˡᵍ`.
* `AbsoluteValue.Place.exists_forall_apply_eq_norm_padicAlgCl`: every finite place of `L` over `p`
  is given by an embedding in `ℚ_pᵃˡᵍ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §8.
-/

public section

namespace AbsoluteValue

/-- The valuation subring of a nonarchimedean absolute value `x ↦ ‖e x‖`, for an embedding `e` in
`ℚ_pᵃˡᵍ`, is the preimage under `e` of the ring of integers of `ℚ_pᵃˡᵍ`. -/
theorem valuationSubring_eq_comap_integerValuationSubring {L : Type*} [Field L] {p : ℕ}
    [Fact p.Prime] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {e : L →+* PadicAlgCl p}
    (he : ∀ x, w x = ‖e x‖) :
    w.valuationSubring hw = (PadicAlgCl.integerValuationSubring p).comap e := by
  ext x
  rw [ValuationSubring.mem_comap, PadicAlgCl.mem_integerValuationSubring,
    mem_valuationSubring_iff, he]

namespace Place

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] {p : ℕ} [Fact p.Prime]

/-- **Finite places are given by `p`-adic embeddings.** A place `w` of an algebraic extension `L`
of `ℚ` that restricts to the `p`-adic absolute value on `ℚ` is `x ↦ ‖e x‖` for an embedding
`e : L →+* PadicAlgCl p`. -/
theorem exists_forall_apply_eq_norm_padicAlgCl {w : Place L}
    (hw : w.val.under ℚ = Rat.AbsoluteValue.padic p) :
    ∃ e : L →+* PadicAlgCl p, ∀ x, w x = ‖e x‖ := by
  have hwn : IsNonarchimedean w.val := w.isNonarchimedean_iff.mpr ⟨p, inferInstance, hw⟩
  -- the valuation subring of `w` is induced by an embedding `e`
  have hp : (w.val.valuationSubring hwn).valuation (p : L) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_valuationSubring_iff]
    exact apply_natCast_lt_one_of_under_eq_padic hw
  obtain ⟨v, hv, hpv⟩ := ValuationSubring.exists_liesOver_of_valuation_natCast_lt_one (K := ℚ) _
    (Fact.out : p.Prime).ne_zero hp
  obtain ⟨e, he⟩ := hv.exists_comap_integerValuationSubring_eq p hpv
  -- so `w` is the place given by `e`, since both are normalised on `ℚ`
  have hu := LiesOver.under_eq (NumberField.place e) (Rat.AbsoluteValue.padic p)
  let u : Place L := ⟨NumberField.place e, hu ▸ .padic p⟩
  have hun : IsNonarchimedean u.val := u.isNonarchimedean_iff.mpr ⟨p, inferInstance, hu⟩
  obtain rfl : w = u := eq_of_valuationSubring_eq hwn hun <| by
    rw [← he, valuationSubring_eq_comap_integerValuationSubring hun (NumberField.place_apply e)]
  exact ⟨e, NumberField.place_apply e⟩

end Place

end AbsoluteValue
