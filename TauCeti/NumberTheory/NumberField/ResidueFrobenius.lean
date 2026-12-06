/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.Over

/-!
# Frobenius on a finite-index order

## Provenance

Adapted from Xiangmiao Yin’s [finite-index and finite-exception arguments](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Residue.lean)
for Cox, Theorem 11.1(ii).
-/

public section

open NumberField

namespace NumberField

/-- A positive multiple of the ambient ring lies in any subalgebra of finite additive index. -/
theorem exists_pos_nsmul_mem (A : Type*) [CommRing A] (S : Subalgebra ℤ A)
    [Finite (A ⧸ S.toSubmodule)] :
    ∃ d : ℕ, 0 < d ∧ ∀ x : A, d • x ∈ S := by
  have : Finite (A ⧸ S.toSubmodule.toAddSubgroup) := ‹Finite (A ⧸ S.toSubmodule)›
  exact ⟨S.toSubmodule.toAddSubgroup.index,
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite,
    fun x => S.toSubmodule.toAddSubgroup.nsmul_index_mem x⟩

/-- Source: Cox, Exercise 11.21(b), p. 248, extend Frobenius from generators. -/
theorem pow_eq_on_adjoin {A F : Type*} [CommRing A] [CommRing F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (f : A →+* F) (s : Set A)
    (hs : ∀ x ∈ s, (f x) ^ p = f x) :
    ∀ x ∈ Algebra.adjoin ℤ s, (f x) ^ p = f x := by
  have hint : ∀ n : ℤ, (n : F) ^ p = n := fun n ↦ by
    rw [← map_intCast (ZMod.castHom (dvd_refl p) F) n, ← map_pow, ZMod.pow_card]
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap n => simpa using hint n
  | add x y _ _ hx hy => rw [map_add, add_pow_char, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, mul_pow, hx, hy]

/-- Source: Cox, Exercise 11.21(b), p. 248, cancel an index prime to `p`. -/
theorem pow_eq_of_nsmul_mem {A F : Type*} [CommRing A] [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (f : A →+* F) (S : Subalgebra ℤ A)
    (d : ℕ) (hd : ¬ p ∣ d) (hS : ∀ x ∈ S, (f x) ^ p = f x)
    (hindex : ∀ x : A, d • x ∈ S) (x : A) : (f x) ^ p = f x := by
  have hint : ∀ n : ℕ, (n : F) ^ p = n := fun n ↦ by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) F) n, ← map_pow, ZMod.pow_card]
  have hd0 : (d : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact hd
  have h := hS _ (hindex x)
  rw [nsmul_eq_mul, map_mul, map_natCast, mul_pow, hint] at h
  exact mul_left_cancel₀ hd0 h

/-- Source: Cox, p. 238, paragraph after (11.30): the residue field is `F_p`. -/
theorem card_eq_prime_of_forall_pow_eq (F : Type*) [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hF : ∀ x : F, x ^ p = x) :
    Nat.card F = p := by
  classical
  have hp := (Fact.out : p.Prime)
  set q : Polynomial F := Polynomial.X ^ p - Polynomial.X with hq
  have hq0 : q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp.one_lt
  have hroots : ∀ x : F, x ∈ q.roots := fun x => by
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot, hq, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hF, sub_self]
  have hfin : (Set.univ : Set F).Finite :=
    q.roots.toFinset.finite_toSet.subset fun x _ => Multiset.mem_toFinset.mpr (hroots x)
  have : Finite F := Set.finite_univ_iff.mp hfin
  let : Fintype F := Fintype.ofFinite F
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]
    calc Fintype.card F ≤ q.roots.toFinset.card :=
          Finset.card_le_card_of_injOn id (fun x _ => Multiset.mem_toFinset.mpr (hroots x))
            (fun _ _ _ _ h => h)
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = p := Polynomial.natDegree_X_pow_sub_X hp.one_lt
  · have h := Nat.card_le_card_of_injective (ZMod.castHom (dvd_refl p) F)
      (ZMod.castHom (dvd_refl p) F).injective
    rwa [Nat.card_zmod] at h

/-- A prime over the rational prime `p` has residue characteristic `p`. -/
theorem residue_charP {L : Type*} [Field L] {p : ℕ} (_hp : p.Prime)
    (P : Ideal (𝓞 L))
    (hP : P ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 L)) :
    CharP ((𝓞 L) ⧸ P) p := by
  have := hP.2
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem,
    show (n : 𝓞 L) = algebraMap ℤ (𝓞 L) (n : ℤ) by simp, ← Ideal.mem_comap, ← Ideal.under_def,
    ← Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]
  exact Int.natCast_dvd_natCast

/-- Cox, p. 238: residue degree one is equivalent to a residue field of cardinality `p`. -/
theorem inertiaDeg_eq_one_iff_card {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L))
    (hP : P ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 L)) :
    P.inertiaDeg ℤ = 1 ↔
      Nat.card ((𝓞 L) ⧸ P) = p := by
  have := hP.2
  have := hP.1
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.pow_inertiaDeg p P]
  constructor
  · intro h
    rw [h, pow_one]
  · intro h
    exact Nat.pow_right_injective hp.two_le (by simpa using h)

/-- Cox, pp. 238–239: residue degree one is equivalent to identity rational Frobenius. -/
theorem inertiaDeg_eq_one_iff_forall_pow_eq {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L))
    (hP : P ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 L)) :
    P.inertiaDeg ℤ = 1 ↔
      ∀ x : (𝓞 L) ⧸ P, x ^ p = x := by
  have := Fact.mk hp
  have := residue_charP hp P hP
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    have h := (hP.2 : (⊥ : Ideal (𝓞 L)).LiesOver (Ideal.span {(p : ℤ)})).over
    rw [Ideal.under_def, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ _),
      Ideal.span_singleton_eq_bot] at h
    exact hp.ne_zero (by exact_mod_cast h)
  have : P.IsMaximal := hP.1.isMaximal hP0
  let : Field ((𝓞 L) ⧸ P) := Ideal.Quotient.field P
  rw [inertiaDeg_eq_one_iff_card hp P hP]
  constructor
  · intro h x
    have : Finite ((𝓞 L) ⧸ P) := Nat.finite_of_card_ne_zero (h ▸ hp.ne_zero)
    have : Fintype ((𝓞 L) ⧸ P) := Fintype.ofFinite _
    have hcard : Fintype.card ((𝓞 L) ⧸ P) = p := by rw [← Nat.card_eq_fintype_card, h]
    rw [← hcard]
    exact FiniteField.pow_card x
  · exact card_eq_prime_of_forall_pow_eq _ p

/-- Cox, (11.33): a Frobenius identity passes to any compatible quotient upstairs. -/
theorem quotient_pow_eq_of_le_comap {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (P : Ideal A) (Q : Ideal B) (hPQ : P ≤ Q.comap f)
    (p : ℕ) (x : A) (hx : (Ideal.Quotient.mk P x) ^ p = Ideal.Quotient.mk P x) :
    (Ideal.Quotient.mk Q (f x)) ^ p = Ideal.Quotient.mk Q (f x) := by
  have h := congrArg (Ideal.quotientMap Q f hPQ) hx
  rwa [map_pow, Ideal.quotientMap_mk] at h

end NumberField
