/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.VirtualCharacter

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality

/-!
# Irreducibility of Green's label characters `Ξ_c`

For a finite field `k`, an algebraically closed extension `K / k`, and a multiplicative character
`T : MulChar K ℂ`, combining virtual-character membership
(`MulChar.labelChar_mem_virtualCharSubring`) with orthonormality
(`rankInner_labelChar_eq_ite_normalize`) and positivity of `Ξ_c(1)`
(`toClassFunction_labelChar_one_re_pos`) proves that `Ξ_c|_{GL_n(k)}` is an irreducible character
of `GL_n(k)` for every squarefree `c` with `c(0) ≠ 0` and `|n| = deg c`, provided `T` is injective
on `{x | x ^ (|k| ^ deg P - 1) = 1}` for every irreducible factor `P` of `c`.

## Main results

* `TauCeti.HallAlgebra.toClassFunction_labelChar_mem_irreducibleCharacters`: irreducibility of
  `Ξ_c|_{GL_n(k)}`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean`
  (`New.IsLabel.isIrreducibleChar_labelChar`) in grh-lean (https://github.com/lsernau/grh-lean at
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Irreducibility of Green's label characters `Ξ_c`.** Let `c ∈ k[X]` be squarefree with
`c(0) ≠ 0`, let `n` be a finite type of cardinality `deg c`, and suppose `T : MulChar K ℂ` is
injective on `{x | x ^ (|k| ^ deg P - 1) = 1}` for every irreducible factor `P` of `c`. Then the
restriction of `Ξ_c` to `GL_n(k)` is an irreducible character of `GL_n(k)`. -/
theorem toClassFunction_labelChar_mem_irreducibleCharacters (T : MulChar K ℂ) {c : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = c.natDegree) :
    ((labelChar T c).toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k) := by
  classical
  let _ := Fintype.ofFinite k
  have h_virt : ((labelChar T c).toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) :=
    toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring c) n
  have h_norm : ClassFunction.characterPairing ((labelChar T c).toClassFunction n)
      ((labelChar T c).toClassFunction n) = 1 := by
    have h_inner := rankInner_labelChar_eq_ite_normalize T hT hc_sq hc0
      (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne') hc0
    rw [ite_eq_left rfl, ← hn, ← expect_toClassFunction_eq_rankInner n] at h_inner
    rw [ClassFunction.characterPairing_apply, ← h_inner, Finset.expect_eq_sum_div_card,
      div_eq_inv_mul, Finset.card_univ, Fintype.card_eq_nat_card]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← conj_apply_of_mem_virtualCharacters h_virt g, mul_comm]
  let : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi | hi⟩ := exists_eq_irreducibleCharacter_or_neg h_virt h_norm
  · exact hi ▸ irreducibleCharacter_mem ℂ i
  · exfalso
    have h_pos := toClassFunction_labelChar_one_re_pos T (fun h ↦ hc0 (by simp [h]))
      (IsAlgClosed.splits _) hn
    have h_neg : (((labelChar T c).toClassFunction n).val 1).re = -(characterDegree ℂ i : ℝ) := by
      rw [hi, Pi.neg_apply, irreducibleCharacter_one]
      simp
    linarith [Nat.cast_nonneg (α := ℝ) (characterDegree ℂ i)]

end TauCeti.HallAlgebra
