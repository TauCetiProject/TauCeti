/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.QInteger
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.RingTheory.PowerSeries.QInteger
import TauCeti.RingTheory.Polynomial.QInteger
import TauCeti.RingTheory.Prismatic.Bounded.Basic
import TauCeti.RingTheory.Prismatic.QDeRham
import TauCeti.RingTheory.Prismatic.Transversal

/-!
# Checks for the ideal of the `q`-de Rham prism

The `q`-de Rham prism is `ℤ_p⟦q - 1⟧` with `φ(q) = q ^ p` and ideal `([p]_q)`. Writing `t = q - 1`
for the variable of `ℤ_[p]⟦t⟧`, so that `q = 1 + t`:

* in `ℤ[X]` with `q = X`, `[p]_q` is the `p`-th cyclotomic polynomial;
* `[p]_q` has constant coefficient `p`, so `([p]_q) ≠ (q - 1)`;
* `p ∈ ([p]_q, [p]_{q ^ p})`, the condition `p ∈ I + φ(I) A` for `I = ([p]_q)`;
* `p ∉ (q - 1, q ^ p - 1)`, so the same condition fails for `I = (q - 1)`, and `(q - 1)` is not
  the ideal of a prism;
* `p` is a nonzerodivisor modulo every power of `[p]_q`;
* `ℤ_p⟦q - 1⟧` is classically `(p, [p]_q)`-adically complete;
* `ℤ_p⟦q - 1⟧` is not a perfect `δ`-ring;
* `ℤ_p⟦q - 1⟧ ⧸ ([p]_q) ≃ ℤ_p[ζ]` by `q ↦ ζ`, for a primitive `p`-th root of unity `ζ` in an
  extension field of `ℚ_p`; for `p = 2` this is `ℤ_2⟦q - 1⟧ ⧸ (1 + q) ≃ ℤ_2`, `q ↦ -1`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 1.3, Example 2.20 (2), Lemma 2.25, Lemma 3.1, Lemma 3.7 and Notation 16.1.
-/

public section

open Polynomial PowerSeries TauCeti.QCrys

namespace TauCeti.Examples.QDeRham

variable (p : ℕ) [hp : Fact p.Prime]

/-- In `ℤ[X]` with `q = X`, `[p]_q` is the `p`-th cyclotomic polynomial. -/
example : qInteger (Polynomial.X : ℤ[X]) p = cyclotomic p ℤ :=
  qInteger_X_eq_cyclotomic p

/-- The element `q = 1 + t` of `ℤ_[p]⟦t⟧`, so that `t = q - 1`. -/
noncomputable abbrev q : PowerSeries ℤ_[p] := 1 + PowerSeries.X

/-- `p` is not a multiple of `t = q - 1` in `ℤ_[p]⟦t⟧`. -/
theorem natCast_notMem_span_X : (p : PowerSeries ℤ_[p]) ∉ Ideal.span {PowerSeries.X} := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_natCast]
  exact_mod_cast hp.out.ne_zero

/-- **`([p]_q) ≠ (q - 1)`** in `ℤ_[p]⟦q - 1⟧`: `[p]_q` has constant coefficient `p ≠ 0`. -/
theorem span_qInteger_ne_span_sub_one :
    Ideal.span {qInteger (q p) p} ≠ Ideal.span {q p - 1} := by
  intro h
  have hmem : qInteger (q p) p ∈ Ideal.span {PowerSeries.X} := by
    rw [show (PowerSeries.X : PowerSeries ℤ_[p]) = q p - 1 by simp [q], ← h]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, constantCoeff_qInteger_one_add_X] at hmem
  exact hp.out.ne_zero (by exact_mod_cast hmem)

/-- **`p ∈ ([p]_q, [p]_{q ^ p})`** in `ℤ_[p]⟦q - 1⟧`: the condition `p ∈ I + φ(I) A` for
`I = ([p]_q)` and `φ(q) = q ^ p`. -/
example : (p : PowerSeries ℤ_[p]) ∈ Ideal.span {qInteger (q p) p, qInteger (q p ^ p) p} :=
  natCast_mem_span_qInteger_qInteger_pow (q p) p

/-- **`(q - 1)` is not the ideal of a prism**: `p ∉ (q - 1) + φ(q - 1) A = (q - 1, q ^ p - 1)`,
as `q ^ p - 1 = [p]_q (q - 1)`. -/
example : (p : PowerSeries ℤ_[p]) ∉ Ideal.span {q p - 1} ⊔ Ideal.span {q p ^ p - 1} := by
  have hX : q p - 1 = PowerSeries.X := by simp [q]
  have hle : Ideal.span {q p ^ p - 1} ≤ Ideal.span {q p - 1} := by
    rw [Ideal.span_singleton_le_span_singleton, ← qInteger_mul_sub_one]
    exact dvd_mul_left _ _
  rw [sup_eq_left.mpr hle, hX]
  exact natCast_notMem_span_X p

/-- **`ℤ_[p]⟦q - 1⟧ ⧸ ([p]_q) ^ n` has no `p`-torsion**, for every `n`. -/
example (n : ℕ) :
    IsLeftRegular (p : PowerSeries ℤ_[p] ⧸ Ideal.span {qInteger (q p) p} ^ n) := by
  let := DeltaRing.qDeRham p
  rw [← Prism.qDeRham_ideal]
  exact Prism.isTransversal_qDeRham.isLeftRegular_natCast_quotient_ideal_pow n

/-- **`ℤ_[p]⟦q - 1⟧` is classically `(p, [p]_q)`-adically complete**, as the ring of a bounded
prism. -/
example : IsAdicComplete
    (Ideal.span {(p : PowerSeries ℤ_[p])} ⊔ Ideal.span {qInteger (q p) p}) (PowerSeries ℤ_[p]) := by
  let := DeltaRing.qDeRham p
  rw [← Prism.qDeRham_ideal]
  exact Prism.isBounded_qDeRham.isAdicComplete

/-- **The `q`-de Rham prism is not perfect.** -/
example : letI := DeltaRing.qDeRham p; ¬ DeltaRing.IsPerfect p (PowerSeries ℤ_[p]) :=
  DeltaRing.not_isPerfect_qDeRham

/-- **`ℤ_[p]⟦q - 1⟧ ⧸ ([p]_q) ≃ ℤ_p[ζ]`** by `q ↦ ζ`, for a primitive `p`-th root of unity `ζ` in a
field `L` over `ℤ_[p]`. Such a field contains `ℚ_p`. -/
example {L : Type*} [Field L] [Algebra ℤ_[p] L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) :
    letI := DeltaRing.qDeRham p
    ∃ e : (PowerSeries ℤ_[p] ⧸ (Prism.qDeRham p).ideal) ≃ₐ[ℤ_[p]] Algebra.adjoin ℤ_[p] {ζ},
      (e (Ideal.Quotient.mk _ (q p)) : L) = ζ := by
  let := DeltaRing.qDeRham p
  have hζ' : IsPrimitiveRoot
      (⟨ζ, Algebra.self_mem_adjoin_singleton ℤ_[p] ζ⟩ : Algebra.adjoin ℤ_[p] {ζ}) p :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  exact ⟨Prism.qDeRhamReductionEquiv hζ' (Algebra.adjoin_singleton_subtype_mk_eq_top ζ),
    by simp [q]⟩

/-- **The case `p = 2`**: `ℤ_2⟦q - 1⟧ ⧸ (1 + q) ≃ ℤ_2` by `q ↦ -1`. -/
example :
    letI := DeltaRing.qDeRham 2
    ∃ e : (PowerSeries ℤ_[2] ⧸ (Prism.qDeRham 2).ideal) ≃ₐ[ℤ_[2]] ℤ_[2],
      e (Ideal.Quotient.mk _ (q 2)) = -1 := by
  let := DeltaRing.qDeRham 2
  exact ⟨Prism.qDeRhamReductionEquiv (IsPrimitiveRoot.neg_one 0 (by decide))
    (Subsingleton.elim _ _), by simp [q]⟩

end TauCeti.Examples.QDeRham
