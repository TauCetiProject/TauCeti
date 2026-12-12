/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.ProductColength
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Valuation
public import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# The strict half-valuation colength bound in the algebraic p-adic field

Let `a² = p` in the algebraic closure of `ℚ_[p]`. For the additive valuation normalized by
`v(p) = 1`, the product of the ideal `(a)` and the maximal ideal has colength bound `z` exactly
when `1 / 2 < v(z)`. The admissible valuations have greatest lower bound `1 / 2`, and none
equals it.
-/

public section

open IsLocalRing
open scoped NormedField Valued

namespace PadicAlgCl

variable {p : ℕ} [Fact p.Prime]

local notation "vₚ" =>
  AddValuation.ofNorm (p : ℝ) (Iff.mpr Nat.one_lt_cast (Nat.Prime.one_lt (Fact.out : Nat.Prime p)))

/-- A square root of the residue prime has normalized additive valuation one half. -/
theorem ofNorm_eq_half_of_sq_eq_prime {a : PadicAlgCl p} (ha : a ^ 2 = p) :
    vₚ a = ((1 / 2 : ℝ) : WithTop ℝ) := by
  have h : vₚ a + vₚ a = 1 := by
    rw [← two_nsmul, ← AddValuation.map_pow, ha, ofNorm_p]
  generalize vₚ a = t at h ⊢
  induction t using WithTop.recTopCoe with
  | top => simp at h
  | coe t =>
    rw [← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_eq_coe] at h
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by linarith)

/-- The admissible colength bounds for the product of a square-root prime ideal with the
maximal ideal have normalized additive valuation strictly above one half. -/
theorem colengthDvd_top_prod_iff_half_lt_ofNorm {a z : 𝒪[PadicAlgCl p]}
    (ha : (a : PadicAlgCl p) ^ 2 = p) :
    (⊤ : Submodule 𝒪[PadicAlgCl p] (𝒪[PadicAlgCl p] × 𝒪[PadicAlgCl p])).ColengthDvd
      (Submodule.prod (Ideal.span {a}) 𝓂[PadicAlgCl p]) z ↔
        ((1 / 2 : ℝ) : WithTop ℝ) < vₚ (z : PadicAlgCl p) := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact (Fact.out : p.Prime).ne_zero (by simpa using ha.symm)
  rw [Valuation.colengthDvd_top_prod_span_maximalIdeal_iff Valued.v ha₀,
    ← ofNorm_eq_half_of_sq_eq_prime ha, AddValuation.ofNorm_lt_ofNorm_iff]
  simp only [TauCeti.NormedField.v_eq_valuation, NormedField.valuation_apply,
    ← NNReal.coe_lt_coe, coe_nnNorm]

/-- One half is the unattained infimum of the admissible normalized additive valuations. -/
theorem isGLB_half_ofNorm_colengthDvd_top_prod {a : 𝒪[PadicAlgCl p]}
    (ha : (a : PadicAlgCl p) ^ 2 = p) :
    let S := (fun z : 𝒪[PadicAlgCl p] ↦ vₚ (z : PadicAlgCl p)) '' {z |
      (⊤ : Submodule 𝒪[PadicAlgCl p] (𝒪[PadicAlgCl p] × 𝒪[PadicAlgCl p])).ColengthDvd
        (Submodule.prod (Ideal.span {a}) 𝓂[PadicAlgCl p]) z}
    IsGLB S ((1 / 2 : ℝ) : WithTop ℝ) ∧ ((1 / 2 : ℝ) : WithTop ℝ) ∉ S := by
  dsimp only
  have hstrict := fun {z : 𝒪[PadicAlgCl p]}
      (hz : (⊤ : Submodule 𝒪[PadicAlgCl p] (_ × _)).ColengthDvd
        (Submodule.prod (Ideal.span {a}) 𝓂[PadicAlgCl p]) z) ↦
    (colengthDvd_top_prod_iff_half_lt_ofNorm ha).mp hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hstrict hz).le
  · intro b hb
    by_contra! h
    obtain ⟨s, hs, hsb⟩ := exists_between h
    lift s to ℝ using hsb.ne_top
    have hnorm := (AddValuation.ofNorm_eq_coe_iff _).mp (ofNorm_eq_half_of_sq_eq_prime ha)
    have ht : (p : ℝ) ^ (-s) < ‖(a : PadicAlgCl p)‖ := by
      rw [hnorm]
      exact Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
        (neg_lt_neg (WithTop.coe_lt_coe.mp hs))
    obtain ⟨_, ⟨z, hz, rfl⟩, hz', _⟩ :=
      (Valued.integer.isLUB_norm_colengthDvd_top_prod_span_maximalIdeal a).exists_between ht
    exact hsb.not_ge ((hb ⟨z, hz, rfl⟩).trans ((AddValuation.ofNorm_le_coe_iff _).2 hz'.le))
  · rintro ⟨z, hz, he⟩
    exact (hstrict hz).ne he.symm

end PadicAlgCl
