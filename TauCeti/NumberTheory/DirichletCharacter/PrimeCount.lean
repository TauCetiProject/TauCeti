/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.NumberTheory.DirichletCharacter.FiberSum

/-!
# Character-weighted prime counts on reduced classes

A prime sum on a progression can be split along the finer residue classes of a multiple of its
modulus. For a Dirichlet character weight only the reduced classes contribute, even in windows
that contain primes dividing the finer modulus.

Compare the finer-class prime counts with a model `A / φ(n) - B / φ(n) * χ`, as in the prime
number theorem in progressions with an exceptional character `χ`. For a real character `ψ` that
does not factor through the coarser modulus `m`, the constant part of the model cancels from the
`ψ`-weighted prime sum, and the part in `B` leaves the term `B / φ(m) * (ψ * χ)(u)` only when
`ψ * χ` factors through `m`. The remaining error is the sum of the finer-class count errors.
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

open scoped Classical in
/-- A real character `ψ` modulo `n` that does not factor through `m ∣ n`, summed over the primes
of `(y, x]` in the class of `u` modulo `m`, is within the sum of the finer-class errors of the
model `A / φ(n) - B / φ(n) * χ` of the prime counts, once the term `B / φ(m) * (ψ * χ)(u)` is
added when `ψ * χ` factors through `m`. -/
theorem abs_sum_primesLE_sdiff_filter_add_ite_le {m n : ℕ} [NeZero n] (h : m ∣ n)
    {ψ : DirichletCharacter ℝ n} (hψ : ¬ ψ.FactorsThrough m) (χ : DirichletCharacter ℝ n)
    (u : (ZMod n)ˣ) (A B : ℝ) {y x : ℝ} (hyx : ⌊y⌋₊ ≤ ⌊x⌋₊) :
    |(∑ p ∈ (Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊) with
          ((p : ℕ) : ZMod m) = (ZMod.unitsMap h u : ZMod m), ψ (p : ZMod n)) +
      (if (ψ * χ).FactorsThrough m then B / (m.totient : ℝ) * (ψ * χ) u else 0)| ≤
      ∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u,
        |(Chebyshev.primeCountAP n b x : ℝ) - (Chebyshev.primeCountAP n b y : ℝ) -
          (A / (n.totient : ℝ) - B / (n.totient : ℝ) * χ b)| := by
  classical
  have hm0 : m ≠ 0 := fun hm ↦ NeZero.ne n (eq_zero_of_zero_dvd (hm ▸ h))
  have hsum := ψ.sum_primesLE_sdiff_filter_eq_sum_primeCountAP_sub h (ZMod.unitsMap h u) hyx
  let T : ℝ := n.totient
  have hcard : (#{b | ZMod.unitsMap h b = ZMod.unitsMap h u} : ℝ) * (m.totient : ℝ) = T := by
    have := ZMod.card_filter_unitsMap_mul_totient h (ZMod.unitsMap h u)
    dsimp only [T]
    rw [← this, Nat.cast_mul]
  have hcoef : B / T * (#{b | ZMod.unitsMap h b = ZMod.unitsMap h u} : ℝ) =
      B / (m.totient : ℝ) := by
    have hm : (m.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)).ne'
    have hT : T ≠ 0 := by
      dsimp only [T]
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    exact (eq_div_iff hm).2 (by rw [mul_assoc, hcard, div_mul_cancel₀ _ hT])
  have hnmodel : -(∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u,
      ψ b * (A / T - B / T * χ b)) =
      if (ψ * χ).FactorsThrough m then B / (m.totient : ℝ) * (ψ * χ) u else 0 := by
    rw [sum_filter_unitsMap_mul_sub_mul_eq_ite h hψ χ u (A / T) (B / T), neg_ite]
    simp only [neg_mul, neg_neg, neg_zero, ← mul_assoc, hcoef]
  rw [hsum, ← hnmodel, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [mul_comm _ (ψ b), ← mul_sub, abs_mul]
  have habs : |ψ b| = 1 := by simpa only [Real.norm_eq_abs] using ψ.unit_norm_eq_one b
  rw [habs, one_mul]

end DirichletCharacter
