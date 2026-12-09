/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.AddCharacter.LiftTrace
public import TauCeti.NumberTheory.MulChar.LiftNorm
import TauCeti.FieldTheory.Finite.ArtinSchreier
import TauCeti.NumberTheory.MulChar.Orthogonality

/-!
# The point count for the Kloosterman family

Over an extension of a finite field of cardinality `q`, the equation `y ^ q - y = c` has
`q` solutions if `c` has trace zero, and none otherwise. Additive and multiplicative character
orthogonality express the associated curve count as a sum of twisted Kloosterman sums.
The identity holds in a coefficient domain containing enough roots of unity for the characters
of the quotient of the units by their `d`-th powers.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Chapter 11, §11.7.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, §5.5.
-/

public section

namespace TauCeti

open Finset

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
  {R : Type*} [CommRing R] [IsDomain R]

open scoped Classical in
/-- Counting `y ^ q - y = a z ^ d + b z ^ (-d)` over the nonzero `z` gives a sum
of Kloosterman sums, with additive characters from `F` and `d`-torsion twists on `E`. -/
theorem natCard_sigma_pow_card_sub_eq_sum_kloostermanSum [Fintype (MulChar E R)]
    {ψ : AddChar F R} (hψ : ψ ≠ 1) (a b : E) (d : ℕ)
    [HasEnoughRootsOfUnity R (Monoid.exponent (Eˣ ⧸ (powMonoidHom d : Eˣ →* Eˣ).range))] :
    (Nat.card (Σ z : Eˣ, {y : E // y ^ Fintype.card F - y =
      a * ((z ^ d : Eˣ) : E) + b * (((z ^ d)⁻¹ : Eˣ) : E)}) : R) =
      ∑ t : F, ∑ χ : MulChar E R with χ ^ d = 1,
        kloostermanSum χ ((ψ.mulShift t).liftTrace E) a b := by
  classical
  let := Fintype.ofFinite E
  rw [Nat.card_sigma, Nat.cast_sum]
  simp_rw [FiniteField.natCard_pow_card_sub_eq_sum_addChar hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [kloostermanSum_def, AddChar.liftTrace_apply, AddChar.mulShift_apply]
  exact sum_comp_pow_eq_sum_filter_mulChar d
    (fun x : Eˣ ↦ ψ (t * Algebra.trace F E (a * ↑x + b * ↑x⁻¹)))

open scoped Classical in
/-- If `d ∣ #F - 1`, all twists in the curve count come from `F` by the norm. The trivial
additive character contributes the constant term `#E - 1`. -/
theorem natCard_sigma_pow_card_sub_eq_sum_kloostermanSum_liftNorm [Fintype (MulChar F R)]
    {ψ : AddChar F R} (hψ : ψ ≠ 1) (a b : E) {d : ℕ} (hd : d ∣ Nat.card F - 1)
    [HasEnoughRootsOfUnity R (Monoid.exponent (Eˣ ⧸ (powMonoidHom d : Eˣ →* Eˣ).range))] :
    (Nat.card (Σ z : Eˣ, {y : E // y ^ Fintype.card F - y =
      a * ((z ^ d : Eˣ) : E) + b * (((z ^ d)⁻¹ : Eˣ) : E)}) : R) =
      ↑(Nat.card E - 1) + ∑ t : F with t ≠ 0, ∑ χ : MulChar F R with χ ^ d = 1,
        kloostermanSum (χ.liftNorm E) ((ψ.mulShift t).liftTrace E) a b := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (MulChar E R)
  trans ∑ t : F, ∑ χ : MulChar F R with χ ^ d = 1,
    kloostermanSum (χ.liftNorm E) ((ψ.mulShift t).liftTrace E) a b
  · rw [natCard_sigma_pow_card_sub_eq_sum_kloostermanSum hψ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (MulChar.sum_filter_liftNorm_of_dvd hd
      (fun χ ↦ kloostermanSum χ ((ψ.mulShift t).liftTrace E) a b)).symm
  · rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun t : F ↦ t = 0)]
    congr 1
    rw [Finset.sum_eq_single (0 : F)]
    · rw [AddChar.mulShift_zero, AddChar.liftTrace_one, Finset.sum_eq_single (1 : MulChar F R)]
      · simp [Fintype.card_units]
      · intro χ _ hχ
        exact kloostermanSum_addChar_one_eq_zero (mt MulChar.liftNorm_eq_one_iff.mp hχ) a b
      · simp
    · intro t ht hne
      exact (hne (mem_filter.mp ht).2).elim
    · simp

end TauCeti
