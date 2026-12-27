/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Skew finite adeles of a CM field large at given places

Let `E` be a CM field and `A` a finite set of finite places. There is a skew finite adele `z`
(`conj z = -z`) that vanishes outside `A ∪ conj A` and has valuation `> 1` at every place of
`A ∪ conj A` (`NumberField.IsCMField.exists_star_eq_neg_and_one_lt_valued`): a nonzero skew element
of `E`, cut to `A ∪ conj A` and divided by a natural number that is small enough there.

## Main results

* `NumberField.IsCMField.exists_star_eq_neg_and_one_lt_valued`: a skew finite adele supported on
  `A ∪ conj A` and of valuation `> 1` there.

## Attribution

Adapted from `New.SiegelWeil.exists_skew_adele` in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

open FiniteAdeleRing in
/-- **A large skew adele.** For a finite set `A` of finite places there is a finite adele `z` with
`conj z = -z` that vanishes outside `A ∪ conj A` and has valuation `> 1` at every place of
`A ∪ conj A`. -/
theorem exists_star_eq_neg_and_one_lt_valued {A : Set (HeightOneSpectrum (𝓞 E))}
    (hA : A.Finite) :
    ∃ z : 𝔸ᶠ[E], star z = -z ∧ (∀ w ∉ A ∪ conjPlace ⁻¹' A, z w = 0) ∧
      ∀ w ∈ A ∪ conjPlace ⁻¹' A, 1 < Valued.v (z w) := by
  classical
  -- a nonzero skew element `j` of `E`
  obtain ⟨j, hj⟩ :=
    TauCeti.exists_unit_star_eq_neg (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  set T := A ∪ conjPlace ⁻¹' A
  have : Finite T := hA.union_preimage_conjPlace.to_subtype
  -- `z = e_T j / N`, where `N` carries `(ϖ_w j)⁻¹` into `Ô` at each `w ∈ T`, so that
  -- `|N|_w ≤ |ϖ_w j|_w < |j|_w`
  choose ϖ hϖ using fun w : HeightOneSpectrum (𝓞 E) ↦ exists_unit_valued_eq_exp E w (-1)
  obtain ⟨N, hN, h_int⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    fun w : T ↦ single E w.val (((ϖ w.val : w.val.adicCompletion E)) *
      algebraMap E (w.val.adicCompletion E) j)⁻¹
  refine ⟨indicatorOne T * algebraMap E 𝔸ᶠ[E] ((j : E) / N), ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [star_mul', star_indicatorOne_union_preimage_conjPlace, ← algebraMap_star_comm, star_div₀,
      hj, star_natCast, neg_div, map_neg, mul_neg]
  · rw [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_notMem hw, zero_mul]
  · set φ := algebraMap E (w.adicCompletion E)
    have hj' : φ j ≠ 0 := (map_ne_zero φ).2 j.ne_zero
    have hN' : (N : w.adicCompletion E) ≠ 0 := by
      rw [← map_natCast φ]
      exact (map_ne_zero φ).2 (Nat.cast_ne_zero.2 hN)
    have hNw : (N : 𝔸ᶠ[E]) w = (N : w.adicCompletion E) :=
      (proj_apply (K := E) w (N : 𝔸ᶠ[E])).symm.trans (map_natCast _ N)
    have h_w := (mul_single_inv_mem_integralAdeles_iff
      (mul_ne_zero (ϖ w).ne_zero hj') (N : 𝔸ᶠ[E])).1 (h_int ⟨w, hw⟩)
    rw [hNw, map_mul, hϖ] at h_w
    rw [FiniteAdeleRing.mul_apply, indicatorOne_apply_of_mem hw, one_mul,
      algebraMap_apply_eq_algebraMap, map_div₀, map_natCast, map_div₀,
      lt_div_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hN')), one_mul]
    exact h_w.trans_lt (mul_lt_of_lt_one_left
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hj'))
      (WithZero.exp_lt_one_iff.2 (by norm_num)))

end NumberField.IsCMField
