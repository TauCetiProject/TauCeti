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
* `TauCeti.HallAlgebra.toClassFunction_greenTau_mem_irreducibleCharacters`: irreducibility of
  `τ_P|_{GL_n(k)}` for irreducible `P` with `P(0) ≠ 0`, the case `c = P`.
* `TauCeti.HallAlgebra.eq_of_toClassFunction_labelChar_eq`: if `T` is injective on the
  `(|k| ^ deg P - 1)`-th roots of unity and every irreducible factor `P ∣ c₁` has a root in `K`,
  then distinct monic squarefree labels `c₁` of degree `|n|` with `c₁(0) ≠ 0` cannot agree on
  `GL_n(k)` with another monic `c₂` with `c₂(0) ≠ 0`.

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
    rwa [ite_eq_left rfl, ← hn, ← characterPairing_toClassFunction_eq_rankInner h_virt] at h_inner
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

/-- **Irreducibility of Green's cuspidal functions `τ_P`.** Let `P ∈ k[X]` be irreducible with
`P(0) ≠ 0`, let `n` be a finite type of cardinality `deg P`, and suppose `T : MulChar K ℂ` is
injective on `{x | x ^ (|k| ^ deg P - 1) = 1}`. Then the restriction of `τ_P` to `GL_n(k)` is an
irreducible character of `GL_n(k)`. -/
theorem toClassFunction_greenTau_mem_irreducibleCharacters (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = P.natDegree) :
    ((greenTau T P).toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k) := by
  rw [← labelChar_eq_greenTau T hP]
  refine toClassFunction_labelChar_mem_irreducibleCharacters T (fun Q hQ hQP ↦ ?_)
    hP.squarefree hP0 hn
  rwa [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hQ.associated_of_dvd hP hQP))]

omit [IsAlgClosed K] in
/-- If `c₁ ∈ k[X]` is a monic squarefree polynomial of degree `|n|` with `c₁(0) ≠ 0`, `T` is
injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}` and every irreducible factor `P ∣ c₁` has a
root in `K`, and `c₂ ∈ k[X]` is monic with `c₂(0) ≠ 0` such that `Ξ_{c₁}` and `Ξ_{c₂}` agree on
`GL_n(k)`, then `c₁ = c₂`. -/
theorem eq_of_toClassFunction_labelChar_eq (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {c₁ c₂ : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c₁ →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hroot : ∀ P : k[X], Irreducible P → P ∣ c₁ → ∃ x : K, aeval x P = 0)
    (hm₁ : c₁.Monic) (hsq₁ : Squarefree c₁) (hc0₁ : c₁.coeff 0 ≠ 0)
    (hn₁ : c₁.natDegree = Fintype.card n) (hm₂ : c₂.Monic) (hc0₂ : c₂.coeff 0 ≠ 0)
    (heq : (labelChar T c₁).toClassFunction n = (labelChar T c₂).toClassFunction n) :
    c₁ = c₂ := by
  classical
  let _ := Fintype.ofFinite k
  have h1 := rankInner_labelChar_eq_ite_normalize T hT hsq₁ hc0₁ hroot hc0₂
  have h2 := rankInner_labelChar_eq_ite_normalize T hT hsq₁ hc0₁ hroot hc0₁
  rw [hm₁.normalize_eq_self, hm₂.normalize_eq_self] at h1
  rw [hm₁.normalize_eq_self, ite_eq_left rfl] at h2
  have h_eq : rankInner (Fintype.card n) (labelChar T c₁) (labelChar T c₂) =
      rankInner (Fintype.card n) (labelChar T c₁) (labelChar T c₁) := by
    rw [← expect_toClassFunction_eq_rankInner n, ← expect_toClassFunction_eq_rankInner n, heq]
  rw [← hn₁] at h_eq
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact zero_ne_one (h1.symm.trans (h_eq.trans h2))

end TauCeti.HallAlgebra
