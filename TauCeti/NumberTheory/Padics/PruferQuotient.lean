/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Prufer
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The primary rational circle as a p-adic quotient

Rational inclusion identifies the Prüfer group `prufer p` with `ℚ_p/ℤ_p`.

## Main definitions

* `TauCeti.ratCirclePrimaryEquivPadicQuotient`: the additive equivalence from the Prüfer group
  to the quotient of the p-adic field by its integers.

## Main results

* `TauCeti.ratCirclePrimaryEquivPadicQuotient_apply` and
  `TauCeti.ratCirclePrimaryEquivPadicQuotient_symm_mk`: forward and inverse equations on rational
  representatives.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

private theorem ratCircleToPadicQuotient_eq_zero {q : ℚ}
    (hq : (q : AddCircle (1 : ℚ)) ∈ prufer p)
    (h : ratCircleToPadicQuotient p q = 0) : (q : AddCircle (1 : ℚ)) = 0 := by
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp hq
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨a, ha⟩ := hn
  rw [ratCircleToPadicQuotient_coe, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp h
  simpa using Padic.addCircle_coe_eq_coe_of_eq_add_algebraMap
    (p := p) (r := q) (s := 0) (k := n) (n := a)
    (by simpa [nsmul_eq_mul] using ha.symm)
    (by simpa using hz.symm)

private theorem exists_rat_primary_representative (x : ℚ_[p]) :
    ∃ q : ℚ, (q : AddCircle (1 : ℚ)) ∈ prufer p ∧
      Submodule.Quotient.mk (q : ℚ_[p]) =
        (Submodule.Quotient.mk x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1 / (‖x‖ + 1)) (Padic.norm_p_lt_one (p := p))
  have hnorm : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h := (lt_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp hn
    nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg (p : ℚ_[p])) n]
  obtain ⟨a, _, ha⟩ := Padic.exists_nat_lt_pow_quotient_mk_eq x n hnorm
  refine ⟨(a : ℚ) / (p : ℚ) ^ n, ?_, ?_⟩
  · apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨n, ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero))]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a, by simp⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using ha

/-- Rational inclusion identifies the `p`-primary component of the rational circle with
`ℚ_p/ℤ_p`. -/
noncomputable def ratCirclePrimaryEquivPadicQuotient :
    prufer p ≃+
      ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  AddEquiv.ofBijective ((ratCircleToPadicQuotient p).comp
    (prufer p).subtype) <| by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at hx
      apply Subtype.ext
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x : AddCircle (1 : ℚ))
      rw [← hq] at hx ⊢
      exact ratCircleToPadicQuotient_eq_zero p (hq.symm ▸ x.property) hx
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨q, hq, heq⟩ := exists_rat_primary_representative p y
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        ratCircleToPadicQuotient_coe]
      exact heq

/-- The equivalence sends the class of a rational number to its class in `ℚ_p/ℤ_p`. -/
theorem ratCirclePrimaryEquivPadicQuotient_apply (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ prufer p) :
    ratCirclePrimaryEquivPadicQuotient p ⟨q, hq⟩ =
      Submodule.Quotient.mk (q : ℚ_[p]) := by
  calc
    _ = ((ratCircleToPadicQuotient p).comp (prufer p).subtype) ⟨q, hq⟩ :=
      AddEquiv.ofBijective_apply _ _ _
    _ = _ := by
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply]
      exact ratCircleToPadicQuotient_coe p q

/-- The inverse equivalence sends a primary rational representative back to its class in
the primary component of `ℚ/ℤ`. -/
theorem ratCirclePrimaryEquivPadicQuotient_symm_mk (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ prufer p) :
    (ratCirclePrimaryEquivPadicQuotient p).symm
      (Submodule.Quotient.mk (q : ℚ_[p])) = ⟨q, hq⟩ := by
  apply (ratCirclePrimaryEquivPadicQuotient p).injective
  rw [AddEquiv.apply_symm_apply, ratCirclePrimaryEquivPadicQuotient_apply]

end TauCeti
