/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Adjoining roots of finitely many elements

For finitely many elements of a field `F` and `0 < n`, there is a finite extension of `F` in
which each of them has an `n`-th root: adjoin the roots inside an algebraic closure.

Nothing here is specific to purely inseparable extensions or to a characteristic exponent; the
result is stated for an arbitrary positive power. It supplies the finite extension `k'` of the
coefficient field in `TauCeti.IsIntegralClosure.finite_mvPolynomial_of_isPurelyInseparable`
(`TauCeti/RingTheory/IntegralClosure/PurelyInseparable.lean`).

## Main results

* `TauCeti.exists_finiteDimensional_forall_exists_pow_eq_indexed`: adjoin roots of a finite
  family with a positive exponent specified at each index.
* `TauCeti.exists_finiteDimensional_forall_exists_pow_eq`: a finite extension of `F` containing
  `n`-th roots of finitely many given elements of `F`.

## Provenance

The construction is the finite root-adjoining step appearing in Stacks, Lemma 10.161.13
(tag 032O), in the proof that the normalization of a polynomial ring in a finite purely
inseparable extension of its fraction field is finite.
-/

public section

universe u

namespace TauCeti

/-- A finite family of elements has roots of prescribed positive orders in a common finite
extension inside the algebraic closure. -/
theorem exists_finiteDimensional_forall_exists_pow_eq_indexed (F : Type u) [Field F]
    {ι : Type*} [Finite ι] (c : ι → F) (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E),
      ∀ i, ∃ d : E, d ^ n i = algebraMap F E (c i) := by
  classical
  choose d hd using fun i : ι ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (c i)) (hn i)
  exact ⟨IntermediateField.adjoin F (Set.range d),
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x,
    fun i ↦ ⟨⟨d i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩,
      Subtype.ext (by simpa using hd i)⟩⟩

/-- For finitely many elements `s` of a field `F` and `0 < n`, there is a finite extension `E` of
`F` in which every `c ∈ s` has an `n`-th root. The extension is obtained by adjoining chosen
`n`-th roots inside an algebraic closure; nothing is asserted about `E / F` beyond finiteness (in
particular it need not be purely inseparable). -/
theorem exists_finiteDimensional_forall_exists_pow_eq (F : Type u) [Field F] (s : Finset F)
    {n : ℕ} (hn : 0 < n) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
      FiniteDimensional F E ∧ ∀ c ∈ s, ∃ d : E, d ^ n = algebraMap F E c := by
  obtain ⟨E, hE, hroot⟩ := exists_finiteDimensional_forall_exists_pow_eq_indexed F
    (fun c : s ↦ c.val) (fun _ ↦ n) (fun _ ↦ hn)
  exact ⟨E, inferInstance, inferInstance, hE, fun c hc ↦ hroot ⟨c, hc⟩⟩

end TauCeti
