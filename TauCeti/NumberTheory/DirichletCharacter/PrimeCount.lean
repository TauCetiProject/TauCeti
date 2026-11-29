/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# Character-weighted prime counts on reduced classes

A prime sum on a progression can be split along the finer residue classes of a multiple of its
modulus. For a Dirichlet character weight only the reduced classes contribute, even in windows
that contain primes dividing the finer modulus.
-/

public section

open Finset

namespace DirichletCharacter

open scoped Classical in
/-- Split a character-weighted prime sum in `(y, x]` over the reduced classes above the given
class. Non-reduced classes contribute zero even if they contain primes. -/
theorem sum_primesLE_sdiff_filter_eq_sum_primeCountAP_sub {R : Type*} [CommRing R]
    {m n : ℕ} [NeZero n] (χ : DirichletCharacter R n) (h : m ∣ n) (a : (ZMod m)ˣ)
    {y x : ℝ} (hyx : ⌊y⌋₊ ≤ ⌊x⌋₊) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊) with ((p : ℕ) : ZMod m) = (a : ZMod m),
      χ (p : ZMod n) =
      ∑ b with ZMod.unitsMap h b = a,
        ((Chebyshev.primeCountAP n b x : R) - (Chebyshev.primeCountAP n b y : R)) * χ b := by
  classical
  let P := Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊
  let Q := P.filter fun (p : ℕ) ↦ (p : ZMod m) = (a : ZMod m) ∧ IsUnit (p : ZMod n)
  let B := (univ : Finset (ZMod n)ˣ).filter fun b ↦ ZMod.unitsMap h b = a
  let e : (ZMod n)ˣ ↪ ZMod n := ⟨Units.val, Units.val_injective⟩
  have hmaps (p : ℕ) (hp : p ∈ Q) : (p : ZMod n) ∈ B.map e := by
    obtain ⟨_, hc, hu⟩ := mem_filter.mp hp
    refine mem_map.mpr ⟨hu.unit, mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩, hu.unit_spec⟩
    rw [ZMod.unitsMap_val, hu.unit_spec, ZMod.cast_natCast h, hc]
  calc
    _ = ∑ p ∈ Q, χ (p : ZMod n) := by
      simp only [Q, P, sum_filter]
      exact sum_congr rfl fun p _ ↦ by
        by_cases hp : IsUnit (p : ZMod n) <;> simp [hp, χ.map_nonunit]
    _ = ∑ b ∈ B.map e, ∑ p ∈ Q with ((p : ℕ) : ZMod n) = b, χ (p : ZMod n) :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      rw [sum_map]
      refine sum_congr rfl fun b hb ↦ ?_
      have ha : (ZMod.unitsMap h) b = a := (mem_filter.mp hb).2
      have hQ : Q.filter (fun (p : ℕ) ↦ (p : ZMod n) = e b) =
          (Nat.primesLE ⌊x⌋₊).filter (fun (p : ℕ) ↦ (p : ZMod n) = b) \
            (Nat.primesLE ⌊y⌋₊).filter (fun (p : ℕ) ↦ (p : ZMod n) = b) := by
        ext p
        simp only [Q, P, e, mem_filter, mem_sdiff, Function.Embedding.coeFn_mk]
        constructor
        · tauto
        · rintro ⟨⟨hp, he⟩, hpy⟩
          refine ⟨⟨⟨hp, fun hy ↦ hpy ⟨hy, he⟩⟩, ?_, he ▸ b.isUnit⟩, he⟩
          exact (ZMod.cast_natCast (R := ZMod m) h p).symm.trans (by
            rw [he, ← ZMod.unitsMap_val h, ha])
      have hsub := filter_subset_filter (fun (p : ℕ) ↦ (p : ZMod n) = b)
        (Nat.primesLE_mono hyx)
      rw [hQ, sum_congr rfl (fun p hp ↦ congrArg χ (mem_filter.mp (mem_sdiff.mp hp).1).2),
        sum_const, card_sdiff_of_subset hsub, ← Nat.cast_smul_eq_nsmul R,
        smul_eq_mul, Nat.cast_sub (card_le_card hsub)]
      simp only [Chebyshev.primeCountAP_def]

end DirichletCharacter
