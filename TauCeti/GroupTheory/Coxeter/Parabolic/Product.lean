/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic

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

/-- If lengths add, a product belongs to a standard parabolic subgroup exactly when both
factors do. This expresses that every subword of a reduced parabolic word is parabolic. -/
theorem mul_mem_parabolic_iff_of_length_eq_add {J : Set B} {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    u * v ∈ cs.parabolic J ↔ u ∈ cs.parabolic J ∧ v ∈ cs.parabolic J := by
  refine ⟨fun huv ↦ ?_, fun huv ↦ mul_mem huv.1 huv.2⟩
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, rfl⟩ := cs.exists_isReduced v
  have hab : cs.IsReduced (α ++ β) := by
    rw [IsReduced, cs.wordProd_append, h, hα.eq, hβ.eq, List.length_append]
  have hall := cs.simple_mem_parabolic_of_isReduced (α ++ β) hab
    (by rwa [cs.wordProd_append])
  have hprod (ω : List B) (hω : ∀ i ∈ ω, cs.simple i ∈ cs.parabolic J) :
      cs.wordProd ω ∈ cs.parabolic J := by
    exact list_prod_mem fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hω i hi
  exact ⟨hprod α fun i hi ↦ hall i (List.mem_append_left _ hi),
    hprod β fun i hi ↦ hall i (List.mem_append_right _ hi)⟩

/-- Multiplication parametrizes `W_J W_K` by `W_J` and the elements of `W_K` with no left
descent in `J`. This is a length-additive factorization, without a nesting assumption. -/
noncomputable def parabolicProductEquiv :
    cs.parabolic J × {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i} ≃
      {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)} :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1 : W) * p.2.val,
    Set.mul_mem_mul p.1.property p.2.val.property⟩) <| by
    constructor
    · intro p p' h
      have heq : cs.parabolicProdEquiv J (p.1, ⟨p.2.val, p.2.property⟩) =
          cs.parabolicProdEquiv J (p'.1, ⟨p'.2.val, p'.2.property⟩) := by
        simp only [parabolicProdEquiv_apply]
        exact congrArg Subtype.val h
      have he := (cs.parabolicProdEquiv J).injective heq
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact Prod.ext h₁ (Subtype.ext (Subtype.ext (congrArg
        (fun z : {v : W // ∀ i ∈ J, ¬ cs.IsLeftDescent v i} ↦ (z : W)) h₂)))
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
      obtain ⟨⟨u, v⟩, ⟨hu, hv, hyuv⟩, -⟩ := cs.existsUnique_mem_parabolic_mul J y
      have hvK : v ∈ cs.parabolic K :=
        ((cs.mul_mem_parabolic_iff_of_length_eq_add
          (cs.length_mul_of_forall_not_isLeftDescent hu hv)).mp (hyuv ▸ hy)).2
      refine ⟨(⟨x * u, mul_mem hx hu⟩, ⟨⟨v, hvK⟩, hv⟩), Subtype.ext ?_⟩
      simp only [hyuv, mul_assoc]

/-- The product parametrization multiplies its two factors. -/
@[simp]
theorem parabolicProductEquiv_apply
    (p : cs.parabolic J × {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}) :
    (cs.parabolicProductEquiv J K p : W) = (p.1 : W) * p.2.val :=
  (rfl)

/-- Multiplication parametrizes `W_J W_K` by the minimal representatives for `W_K` lying in
`W_J`, followed by elements of `W_K`. -/
noncomputable def parabolicProductEquivRight :
    {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)} × cs.parabolic K ≃
      {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)} :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1.val : W) * p.2,
    Set.mul_mem_mul p.1.val.property p.2.property⟩) <| by
    constructor
    · intro p p' h
      have heq : cs.minimalCosetRepProdParabolicEquiv K (⟨p.1.val, p.1.property⟩, p.2) =
          cs.minimalCosetRepProdParabolicEquiv K (⟨p'.1.val, p'.1.property⟩, p'.2) := by
        simp only [minimalCosetRepProdParabolicEquiv_apply]
        exact congrArg Subtype.val h
      have he := (cs.minimalCosetRepProdParabolicEquiv K).injective heq
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact Prod.ext (Subtype.ext (Subtype.ext (congrArg
        (fun z : {u : W // cs.IsMinimalCosetRep K u} ↦ (z : W)) h₁))) h₂
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
      obtain ⟨⟨u, v⟩, ⟨hu, hv, hxuv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul K x
      have huJ : u ∈ cs.parabolic J :=
        ((cs.mul_mem_parabolic_iff_of_length_eq_add
          (cs.length_mul_of_isMinimalCosetRep hu hv)).mp (hxuv ▸ hx)).1
      refine ⟨(⟨⟨u, huJ⟩, hu⟩, ⟨v * y, mul_mem hv hy⟩), Subtype.ext ?_⟩
      simp only [hxuv, mul_assoc]

/-- The right product parametrization multiplies its two factors. -/
@[simp]
theorem parabolicProductEquivRight_apply
    (p : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)} × cs.parabolic K) :
    (cs.parabolicProductEquivRight J K p : W) = (p.1.val : W) * p.2 :=
  (rfl)

end CoxeterSystem
