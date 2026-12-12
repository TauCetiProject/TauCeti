/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic

/-!
# Products of standard parabolic subgroups

The set product `W_J W_K` has two length-additive parametrizations: an element of `W_J`
followed by a minimal representative in `W_K`, or a minimal representative in `W_J` followed
by an element of `W_K`. The subgroups need not be nested and their set product need not be a
subgroup. These parametrizations allow weighted sums over the product to be expanded from
either side, as in the algebraic Garnir relation for Hecke algebras.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

open scoped Pointwise

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (J K : Set B)

/-- Multiplication parametrizes `W_J W_K` by `W_J` and the elements of `W_K` with no left
descent in `J`. This is a length-additive factorization, without a nesting assumption. -/
noncomputable def parabolicProdEquivMulParabolic :
    cs.parabolic J × {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i} ≃
      {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)} :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1 : W) * p.2.val,
    Set.mul_mem_mul p.1.property p.2.val.property⟩) <| by
    constructor
    · intro p p' h
      have he := (cs.parabolicProdEquiv J).injective
        (a₁ := (p.1, ⟨p.2.val.val, p.2.property⟩))
        (a₂ := (p'.1, ⟨p'.2.val.val, p'.2.property⟩))
        (by simpa only [parabolicProdEquiv_apply] using congrArg Subtype.val h)
      have h₁ := congrArg Subtype.val (congrArg Prod.fst he)
      have h₂ := congrArg Subtype.val (congrArg Prod.snd he)
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext (Subtype.ext h₂))
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
      let p := (cs.parabolicProdEquiv J).symm y
      have hyuv : y = (p.1 : W) * p.2 := by
        simpa only [parabolicProdEquiv_apply] using
          ((cs.parabolicProdEquiv J).apply_symm_apply y).symm
      have hvK : (p.2 : W) ∈ cs.parabolic K :=
        ((cs.mul_mem_parabolic_iff_of_length_eq_add
          (cs.length_mul_of_forall_not_isLeftDescent p.1.property p.2.property)).mp
            (hyuv ▸ hy)).2
      refine ⟨(⟨x * p.1, mul_mem hx p.1.property⟩, ⟨⟨p.2, hvK⟩, p.2.property⟩),
        Subtype.ext ?_⟩
      simp only [hyuv, mul_assoc]

/-- The product parametrization multiplies its two factors. -/
@[simp]
theorem parabolicProdEquivMulParabolic_apply
    (p : cs.parabolic J × {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}) :
    (cs.parabolicProdEquivMulParabolic J K p : W) = (p.1 : W) * p.2.val :=
  (rfl)

/-- Multiplication parametrizes `W_J W_K` by the minimal representatives for `W_K` lying in
`W_J`, followed by elements of `W_K`. -/
noncomputable def minimalCosetRepProdParabolicEquivMulParabolic :
    {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)} × cs.parabolic K ≃
      {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)} :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1.val : W) * p.2,
    Set.mul_mem_mul p.1.val.property p.2.property⟩) <| by
    constructor
    · intro p p' h
      have he := (cs.minimalCosetRepProdParabolicEquiv K).injective
        (a₁ := (⟨p.1.val.val, p.1.property⟩, p.2))
        (a₂ := (⟨p'.1.val.val, p'.1.property⟩, p'.2))
        (by simpa only [minimalCosetRepProdParabolicEquiv_apply] using congrArg Subtype.val h)
      have h₁ := congrArg Subtype.val (congrArg Prod.fst he)
      have h₂ := congrArg Subtype.val (congrArg Prod.snd he)
      exact Prod.ext (Subtype.ext (Subtype.ext h₁)) (Subtype.ext h₂)
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
      let p := (cs.minimalCosetRepProdParabolicEquiv K).symm x
      have hxuv : x = (p.1 : W) * p.2 := by
        simpa only [minimalCosetRepProdParabolicEquiv_apply] using
          ((cs.minimalCosetRepProdParabolicEquiv K).apply_symm_apply x).symm
      have huJ : (p.1 : W) ∈ cs.parabolic J :=
        ((cs.mul_mem_parabolic_iff_of_length_eq_add
          (cs.length_mul_of_isMinimalCosetRep p.1.property p.2.property)).mp
            (hxuv ▸ hx)).1
      refine ⟨(⟨⟨p.1, huJ⟩, p.1.property⟩, ⟨p.2 * y, mul_mem p.2.property hy⟩),
        Subtype.ext ?_⟩
      simp only [hxuv, mul_assoc]

/-- The right product parametrization multiplies its two factors. -/
@[simp]
theorem minimalCosetRepProdParabolicEquivMulParabolic_apply
    (p : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)} × cs.parabolic K) :
    (cs.minimalCosetRepProdParabolicEquivMulParabolic J K p : W) = (p.1.val : W) * p.2 :=
  (rfl)

end CoxeterSystem
