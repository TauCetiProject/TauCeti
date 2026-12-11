/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Signed Laurent alternants

For a labelling `ε : ι → S` (e.g. a sign vector) and an exponent `κ : ι → ℤ`, the signed
alternant is the Laurent polynomial `∑ sgn(w) x ^ (κ ∘ w)` in `AddMonoidAlgebra R (ι → ℤ)`, summed
over the permutations `w` of `ι` that preserve `ε`. For constant `ε` it is the full alternant over
all permutations (`TauCeti.signedAlternant_const`).

This differs from `TauCeti.alternant`, the determinant `det (X_i ^ α_j)` in `MvPolynomial` with
natural exponents and all permutations, and from `TauCeti.weylNumerator`, the alternating sum over
the Weyl group of an abstract root pairing. Here exponents are integers and the group is the
stabiliser of `ε` in the symmetric group (the Weyl group of `U(p) × U(q)` inside that of `U(p+q)`).

## Main definitions

* `TauCeti.signedAlternant R ε κ`: the Laurent polynomial `∑_{ε ∘ w = ε} sgn(w) x ^ (κ ∘ w)`.
* `TauCeti.IsWeylAntisymm ε t`: `t (γ ∘ w) = sgn(w) t γ` for every `w` with `ε ∘ w = ε`.

## Main results

* `TauCeti.coeff_signedAlternant`: the coefficient at `γ` is the sum of `sgn(w)` over the `w`
  with `ε ∘ w = ε` and `κ ∘ w = γ`.
* `TauCeti.coeff_signedAlternant_self`: if `i ↦ (ε i, κ i)` is injective, the coefficient at `κ`
  is `1`.
* `TauCeti.exists_of_coeff_signedAlternant_ne_zero`: the exponents of the signed alternant of
  `κ` are the `κ ∘ w` with `ε ∘ w = ε`.
* `TauCeti.signedAlternant_comp_perm`: reindexing `κ` by `w` with `ε ∘ w = ε` multiplies the
  signed alternant by `sgn(w)`.
* `TauCeti.isWeylAntisymm_signedAlternant`: the coefficients of a signed alternant are
  antisymmetric.
* `TauCeti.eq_smul_of_coeff_eq_on`: antisymmetric Laurent polynomials whose exponents all have
  conjugates in a set `L` and that agree on `L` up to a scalar are proportional.

## References

* grh-lean, `Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` (`New.Orbital.alternant`,
  `New.Orbital.IsWeylAntisymm`, `alternant_apply`, `isWeylAntisymm_alternant`) and
  `Lib/DiscreteSeries/Character/FormalDegree.lean` (`coeff_alternant_self`,
  `eq_smul_of_coeff_eq_of_level_le`),
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean
  and
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open AddMonoidAlgebra Equiv Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*}

/-- A function `t` on `ℤ^ι` is **Weyl antisymmetric** for the labelling `ε` if
`t (γ ∘ w) = sgn(w) t γ` for every permutation `w` that preserves `ε`. -/
def IsWeylAntisymm {R : Type*} [Mul R] [IntCast R] (ε : ι → S) (t : (ι → ℤ) → R) : Prop :=
  ∀ w : Perm ι, ε ∘ w = ε → ∀ γ : ι → ℤ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ

theorem isWeylAntisymm_iff {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → ℤ) → R} :
    IsWeylAntisymm ε t ↔
      ∀ w : Perm ι, ε ∘ w = ε → ∀ γ : ι → ℤ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  Iff.rfl

theorem IsWeylAntisymm.apply {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → ℤ) → R}
    (ht : IsWeylAntisymm ε t) {w : Perm ι} (hw : ε ∘ w = ε) (γ : ι → ℤ) :
    t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  ht w hw γ

section Ring

variable (R : Type*) [Ring R] [DecidableEq S]

/-- The **signed alternant** `∑ sgn(w) x ^ (κ ∘ w)` of `κ : ι → ℤ`, summed over the permutations
`w` that preserve the labelling `ε`, that is, over the stabiliser of `ε` in `Perm ι`. -/
noncomputable def signedAlternant (ε : ι → S) (κ : ι → ℤ) : AddMonoidAlgebra R (ι → ℤ) :=
  ∑ w ∈ univ.filter fun w : Perm ι ↦ ε ∘ w = ε, single (κ ∘ w) ((Perm.sign w : ℤ) : R)

variable {R}

theorem signedAlternant_def (ε : ι → S) (κ : ι → ℤ) :
    signedAlternant R ε κ =
      ∑ w ∈ univ.filter (fun w : Perm ι ↦ ε ∘ w = ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R) :=
  (rfl)

/-- For a constant labelling the signed alternant is the full alternant. -/
theorem signedAlternant_const (s : S) (κ : ι → ℤ) :
    signedAlternant R (fun _ ↦ s) κ = ∑ w : Perm ι, single (κ ∘ w) ((Perm.sign w : ℤ) : R) := by
  simp [signedAlternant, comp_def]

/-- The coefficient of `x ^ γ` in the signed alternant of `κ` is the sum of the signs of the
permutations `w` with `ε ∘ w = ε` and `κ ∘ w = γ`. -/
theorem coeff_signedAlternant (ε : ι → S) (κ γ : ι → ℤ) :
    (signedAlternant R ε κ).coeff γ =
      ∑ w ∈ univ.filter fun w : Perm ι ↦ ε ∘ w = ε ∧ κ ∘ w = γ, ((Perm.sign w : ℤ) : R) := by
  rw [signedAlternant, coeff_sum, Finsupp.finsetSum_apply, sum_filter, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp_all [coeff_single]

/-- If `i ↦ (ε i, κ i)` is injective, the coefficient of `x ^ κ` in the signed alternant of `κ`
is `1`. -/
@[simp]
theorem coeff_signedAlternant_self {ε : ι → S} {κ : ι → ℤ} (hεκ : Injective fun i ↦ (ε i, κ i)) :
    (signedAlternant R ε κ).coeff κ = 1 := by
  rw [coeff_signedAlternant, sum_eq_single_of_mem 1 (by simp) fun w hw hne ↦ absurd (Perm.ext
    fun a ↦ hεκ (Prod.ext (congrFun (mem_filter.1 hw).2.1 a) (congrFun (mem_filter.1 hw).2.2 a)))
    hne]
  simp

/-- If the coefficient of `x ^ γ` in the signed alternant of `κ` is nonzero, then `γ = κ ∘ w` for
some permutation `w` with `ε ∘ w = ε`. -/
theorem exists_of_coeff_signedAlternant_ne_zero {ε : ι → S} {κ γ : ι → ℤ}
    (h : (signedAlternant R ε κ).coeff γ ≠ 0) : ∃ w : Perm ι, ε ∘ w = ε ∧ κ ∘ w = γ := by
  rw [coeff_signedAlternant] at h
  obtain ⟨w, hw, -⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, (mem_filter.1 hw).2⟩

/-- Reindexing `κ` by a permutation `w` with `ε ∘ w = ε` multiplies the signed alternant by
`sgn(w)`. -/
theorem signedAlternant_comp_perm {ε : ι → S} {w : Perm ι} (hw : ε ∘ w = ε) (κ : ι → ℤ) :
    signedAlternant R ε (κ ∘ w) = ((Perm.sign w : ℤ) : R) • signedAlternant R ε κ := by
  rw [signedAlternant, signedAlternant, smul_sum]
  refine sum_equiv (Equiv.mulLeft w) (fun u ↦ ?_) fun u _ ↦ ?_
  · simp [Perm.coe_mul, ← comp_assoc, hw]
  · simp [smul_single, Perm.sign_mul, ← mul_assoc, ← Int.cast_mul, Perm.coe_mul, comp_assoc]

/-- The coefficients of a signed alternant are Weyl antisymmetric. -/
theorem isWeylAntisymm_signedAlternant (ε : ι → S) (κ : ι → ℤ) :
    IsWeylAntisymm ε (signedAlternant R ε κ).coeff := by
  intro w hw γ
  have hcancel (f g : ι → ℤ) : f ∘ w = g ∘ w ↔ f = g := w.surjective.injective_comp_right.eq_iff
  rw [coeff_signedAlternant, coeff_signedAlternant, mul_sum]
  refine (sum_equiv (Equiv.mulRight w) (fun u ↦ ?_) fun u _ ↦ ?_).symm
  · have key : (ε ∘ u) ∘ w = ε ∘ w ↔ ε ∘ u = ε := w.surjective.injective_comp_right.eq_iff
    rw [hw] at key
    simp only [mem_filter_univ, Equiv.coe_mulRight, Perm.coe_mul, ← comp_assoc, hcancel, key]
  · simp [Perm.sign_mul, mul_comm]

end Ring

/-- Let `P` and `Q` be Weyl antisymmetric, and let each of their exponents have a conjugate in
the set `L`. If `P` and `c • Q` agree at every exponent in `L`, they are equal. -/
theorem eq_smul_of_coeff_eq_on {R : Type*} [Ring R] {ε : ι → S} {L : Set (ι → ℤ)} {c : R}
    {P Q : AddMonoidAlgebra R (ι → ℤ)} (hP : IsWeylAntisymm ε P.coeff)
    (hQ : IsWeylAntisymm ε Q.coeff)
    (hP_low : ∀ γ : ι → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm ι, ε ∘ w = ε ∧ γ ∘ w ∈ L)
    (hQ_low : ∀ γ : ι → ℤ, Q.coeff γ ≠ 0 → ∃ w : Perm ι, ε ∘ w = ε ∧ γ ∘ w ∈ L)
    (h_low : ∀ γ ∈ L, P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ : ∃ w : Perm ι, ε ∘ w = ε ∧ γ ∘ w ∈ L := by
    by_cases P_γ : P.coeff γ = 0
    · exact hQ_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ])
    · exact hP_low γ P_γ
  have conj_eq : (Perm.sign w : ℤ) * P.coeff γ = c * ((Perm.sign w : ℤ) * Q.coeff γ) := by
    rw [← hP w hw γ, ← hQ w hw γ, h_low _ low_w]
  have hsq : ((Perm.sign w : ℤ) : R) * (Perm.sign w : ℤ) = 1 := by
    simp [← Int.cast_mul]
  apply ne
  simpa [(Int.cast_commute _ c).left_comm, ← mul_assoc, hsq] using
    congrArg ((Perm.sign w : ℤ) * · : R → R) conj_eq

end TauCeti
