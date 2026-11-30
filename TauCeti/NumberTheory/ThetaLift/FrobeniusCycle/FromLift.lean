/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Data.ZMod.Periodic

/-!
# Frobenius cycles from a lift over a local ring

Over a local ring with maximal ideal `(p)`, a single lift of arithmetic Frobenius
provides the letter maps by iteration, followed by the initial map into the
coefficient ring. The congruence from the last letter back to the first follows
from the cardinality of the residue field. No period of the lift itself is needed.

The arithmetic motivation is the corrected-letter cycle of `New.Data.IsMarked.exists_frobeniusCycle`
in lsernau/grh-lean (`New/UpperBound/Divisibility/MarkOperator.lean`, commit `72fead1`).
-/

public section

namespace TauCeti.FrobeniusCycle

open IsLocalRing

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N p e : ℕ}

/-- A lift of the `p`-power map on the residue field of a local ring with maximal ideal
`(p)` gives a Frobenius cycle by taking its `e`-th iterate at each step. The initial
map is `ι₀`, with the initial letter even. -/
def ofFrobeniusLift (σ : W →+* W) (ι₀ : W →+* R) (w : R) (hp : p.Prime) (hpow : 5 ≤ p ^ e)
    (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = p ^ (e * N))
    (hmax : maximalIdeal W = Ideal.span {(p : W)})
    (hσ : ∀ x, residue W (σ x) = (residue W x) ^ p) :
    FrobeniusCycle W R N := by
  have : NeZero N := ⟨fun h ↦ not_subsingleton (ResidueField W) <|
    (Nat.card_eq_one_iff_unique.mp (by simpa [h] using hcard)).1⟩
  refine
    { p := p
      prime := hp
      e := e
      five_le_pow := hpow
      ι := fun i ↦ ι₀.comp ((σ ^ e) ^ i.val)
      isEven := fun i ↦ decide (Even i.val)
      isEven_add_one := ?_
      w := w
      w_sq := hw
      card_residueField := by simpa only [pow_mul] using hcard
      dvd_ι_add_one_sub_pow := ?_ }
  · intro i
    have hparity : Even (i + 1).val ↔ ¬Even i.val := by
      simp only [Nat.even_iff] at hN ⊢
      rcases i.val_add_one_eq_or with h | h <;> omega
    simp only [hparity, decide_not]
  · intro i x
    have hmod (a b : W) : (p : W) ∣ a - b ↔ residue W a = residue W b := by
      rw [← Ideal.mem_span_singleton, ← hmax, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    have hiter (n : ℕ) : residue W ((σ ^ n) x) = (residue W x) ^ p ^ n := by
      exact (hmod _ _).mp (dvd_pow_apply_sub_pow_pow (fun z ↦ (hmod _ _).mpr (hσ z)) n x)
    have hF (z : ResidueField W) : z ^ p ^ (e * N) = z := by
      have : Finite (ResidueField W) :=
        Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
      let _ := Fintype.ofFinite (ResidueField W)
      rw [← hcard, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card z
    simp only [RingHom.comp_apply, ← map_pow, ← map_sub, ← map_natCast ι₀]
    apply map_dvd ι₀
    apply (hmod _ _).mpr
    rw [← pow_mul, ← pow_mul]
    simp only [map_pow, hiter]
    rw [← pow_mul, ← pow_add, ← Nat.mul_succ]
    rcases i.val_add_one_eq_or with h | h
    · rw [h]
    · rw [Nat.succ_eq_add_one, ← h, Nat.mul_add, pow_add, pow_mul ((residue W) x), hF]

variable (σ : W →+* W) (ι₀ : W →+* R) (w : R) (hp : p.Prime) (hpow : 5 ≤ p ^ e)
  (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = p ^ (e * N))
  (hmax : maximalIdeal W = Ideal.span {(p : W)}) (hσ : ∀ x, residue W (σ x) = (residue W x) ^ p)

/-- The prime of the cycle is the prime used for the residue Frobenius. -/
@[simp] theorem ofFrobeniusLift_p : (ofFrobeniusLift σ ι₀ w hp hpow hN hw hcard hmax hσ).p = p :=
  (rfl)

/-- The exponent of the cycle is the stride of the iterates. -/
@[simp] theorem ofFrobeniusLift_e : (ofFrobeniusLift σ ι₀ w hp hpow hN hw hcard hmax hσ).e = e :=
  (rfl)

/-- The cycle uses the supplied square root. -/
@[simp] theorem ofFrobeniusLift_w : (ofFrobeniusLift σ ι₀ w hp hpow hN hw hcard hmax hσ).w = w :=
  (rfl)

/-- The map at index `i` is obtained by applying the Frobenius lift `e * i.val` times
before the initial map. -/
@[simp] theorem ofFrobeniusLift_ι (i : ZMod N) :
    (ofFrobeniusLift σ ι₀ w hp hpow hN hw hcard hmax hσ).ι i =
      ι₀.comp ((σ ^ e) ^ i.val) := (rfl)

/-- The parity of a letter is the parity of its standard representative. -/
@[simp] theorem ofFrobeniusLift_isEven (i : ZMod N) :
    (ofFrobeniusLift σ ι₀ w hp hpow hN hw hcard hmax hσ).isEven i =
      decide (Even i.val) := (rfl)

end TauCeti.FrobeniusCycle
