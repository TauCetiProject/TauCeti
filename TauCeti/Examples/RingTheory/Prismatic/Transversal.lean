/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.Prismatic.QDeRham
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.DeltaRing.Distinguished.Regular
import TauCeti.RingTheory.Prismatic.Transversal.Regular

/-!
# Checks for regular sequences in transversal prisms

* In `ℤ_p⟦q - 1⟧`, the ring of the `q`-de Rham prism, `(p, [p]_{q ^ (p ^ r)})` is a regular
  sequence for every `r`, and `([p]_{q ^ (p ^ r)}, [p]_{q ^ (p ^ s)})` is one for `r ≠ s`. In
  particular `([p]_q, [p]_{q ^ p})` is a regular sequence.
* For the generator `d = p` of a crystalline prism on a nonzero ring, the sequence `(p, d)` is not
  regular.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525, Lemma 2.1.7.
-/

public section

open TauCeti.QCrys RingTheory.Sequence

namespace TauCeti.Examples.TransversalPrism

variable (p : ℕ) [hp : Fact p.Prime]

section QDeRham

/-- The element `q = 1 + t` of `ℤ_[p]⟦t⟧`, so that `t = q - 1`. -/
local notation "q" => (1 + PowerSeries.X : PowerSeries ℤ_[p])

/-- For the `q`-de Rham `δ`-structure, `φ^r([p]_q) = [p]_{q ^ (p ^ r)}`. -/
theorem frobenius_pow_qInteger (r : ℕ) :
    letI := DeltaRing.qDeRham p
    (DeltaRing.frobenius p (PowerSeries ℤ_[p]) ^ r) (qInteger q p) = qInteger (q ^ p ^ r) p := by
  let := DeltaRing.qDeRham p
  have hq : DeltaRing.frobenius p (PowerSeries ℤ_[p]) q = q ^ p := by
    rw [DeltaRing.frobenius_apply, DeltaRing.delta_one_add_X_qDeRham, mul_zero, add_zero]
  rw [map_qInteger, pow_apply_of_apply_eq_pow hq]

/-- `(p, [p]_q)` is a regular sequence in `ℤ_[p]⟦q - 1⟧`. -/
theorem isRegular_natCast_qInteger :
    RingTheory.Sequence.IsRegular (PowerSeries ℤ_[p])
      [(p : PowerSeries ℤ_[p]), qInteger q p] := by
  let := DeltaRing.qDeRham p
  let P := Prism.qDeRham p
  refine (isRegular_iff_isWeaklyRegular_of_subset_jacobson_annihilator ?_).mpr ?_
  · simpa using ⟨Ideal.ringJacobson_le_jacobson P.natCast_mem_jacobson,
      Ideal.ringJacobson_le_jacobson (P.ideal_le_jacobson
        (Prism.qDeRham_ideal (p := p) ▸ Ideal.mem_span_singleton_self _))⟩
  · simpa using (Prism.Orientation.qDeRham p).isTransversal_iff_isWeaklyRegular.mp
      Prism.isTransversal_qDeRham

/-- `(p, [p]_{q ^ (p ^ r)})` is a regular sequence in `ℤ_[p]⟦q - 1⟧`. -/
example (r : ℕ) :
    RingTheory.Sequence.IsRegular (PowerSeries ℤ_[p])
      [(p : PowerSeries ℤ_[p]), qInteger (q ^ p ^ r) p] := by
  let := DeltaRing.qDeRham p
  rw [← frobenius_pow_qInteger]
  exact (DeltaRing.isFrobeniusLift_frobenius p _).isRegular_natCast_pow_apply
    (isRegular_natCast_qInteger p) r

/-- `([p]_{q ^ (p ^ r)}, [p]_{q ^ (p ^ s)})` is a regular sequence in `ℤ_[p]⟦q - 1⟧` for
`r ≠ s`. -/
theorem isRegular_qInteger_qInteger {r s : ℕ} (hrs : r ≠ s) :
    RingTheory.Sequence.IsRegular (PowerSeries ℤ_[p])
      [qInteger (q ^ p ^ r) p, qInteger (q ^ p ^ s) p] := by
  let := DeltaRing.qDeRham p
  rw [← frobenius_pow_qInteger, ← frobenius_pow_qInteger]
  exact (Prism.qDeRham p).isRegular_frobenius_pow_frobenius_pow
    DeltaRing.isDistinguished_qInteger_qDeRham (isRegular_natCast_qInteger p) hrs

/-- `([p]_q, [p]_{q ^ p})` is a regular sequence in `ℤ_[p]⟦q - 1⟧`. -/
example : RingTheory.Sequence.IsRegular (PowerSeries ℤ_[p])
    [qInteger q p, qInteger (q ^ p) p] := by
  simpa using isRegular_qInteger_qInteger p zero_ne_one

end QDeRham

section Crystalline

variable {p} {B : Type*} [CommRing B] [DeltaRing p B] {P : Prism p B}

/-- For the generator `d = p` of a crystalline prism on a nonzero ring, `(p, d)` is not a regular
sequence. -/
example [Nontrivial B] (h : P.IsCrystalline) :
    ¬ RingTheory.Sequence.IsRegular B [(p : B), (Prism.Orientation.crystalline h).gen] :=
  fun hreg ↦ h.not_isTransversal
    ((Prism.Orientation.crystalline h).isTransversal_iff_isWeaklyRegular.mpr
      hreg.toIsWeaklyRegular)

end Crystalline

end TauCeti.Examples.TransversalPrism
