/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.Data.ZMod.Periodic
import TauCeti.Dynamics.PeriodicPts.Chain

/-!
# Frobenius cycles from a lift over a local ring

Over a local ring with residue field of size `p ^ (e * N)`, a single lift of arithmetic Frobenius
provides the letter maps by iteration, followed by the initial map into the
coefficient ring, which sends the maximal ideal into `(p)`. For even length `N` and either
initial parity, the congruence from the last letter back to the first follows
from the cardinality of the residue field. No period of the lift itself is needed.

The arithmetic motivation is the corrected-letter cycle of `New.Data.IsMarked.exists_frobeniusCycle`
in lsernau/grh-lean (`New/UpperBound/Divisibility/MarkOperator.lean`, commit `72fead1`).
-/

public section

namespace TauCeti.FrobeniusCycle

open IsLocalRing

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N p e : ℕ}

/-- A lift of the `p`-power map on a local ring with residue field of size `p ^ (e * N)`
gives a Frobenius cycle of even length `N` by taking its `e`-th iterate at each step.
The initial map `ι₀` sends the maximal ideal into `(p)` in the target ring, and the initial
parity is `evenAtZero`. -/
def ofFrobeniusLift (σ : W →+* W) (ι₀ : W →+* R) (w : R)
    (evenAtZero : Bool) (hp : p.Prime) (hpow : 5 ≤ p ^ e)
    (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = p ^ (e * N))
    (hι : ∀ x ∈ maximalIdeal W, (p : R) ∣ ι₀ x)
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
      isEven := fun i ↦ evenAtZero ^^ decide (Odd i.val)
      isEven_add_one := ?_
      w := w
      w_sq := hw
      card_residueField := by simpa only [pow_mul] using hcard
      dvd_ι_add_one_sub_pow := ?_ }
  · intro i
    have hparity : Odd (i + 1).val ↔ ¬Odd i.val := by
      simp only [← Nat.not_even_iff_odd, i.even_val_add_one_iff hN, not_not]
    simp only [hparity, decide_not]
    cases evenAtZero <;> cases decide (Odd i.val) <;> rfl
  · intro i x
    let g : ResidueField W → ResidueField W := fun z ↦ z ^ p ^ e
    have hiter (n : ℕ) : residue W (((σ ^ e) ^ n) x) = g^[n] (residue W x) := by
      rw [← pow_mul, (residue W).map_pow_endomorphism_apply hσ, pow_iterate, pow_mul]
    have hperiod : Function.IsPeriodicPt g N (residue W x) := by
      have : Finite (ResidueField W) :=
        Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
      change g^[N] (residue W x) = residue W x
      rw [show g = (fun z : ResidueField W ↦ z ^ (p ^ e)) from rfl, pow_iterate, ← pow_mul,
        ← hcard]
      exact TauCeti.pow_natCard _
    simp only [RingHom.comp_apply, ← map_pow ι₀, ← map_sub ι₀]
    apply hι
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    change residue W (((σ ^ e) ^ (i + 1).val) x) = residue W ((((σ ^ e) ^ i.val) x) ^ p ^ e)
    rw [map_pow, hiter, hiter]
    exact hperiod.iterate_val_add_one_apply i

variable (σ : W →+* W) (ι₀ : W →+* R) (w : R) (evenAtZero : Bool)
  (hp : p.Prime) (hpow : 5 ≤ p ^ e)
  (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = p ^ (e * N))
  (hι : ∀ x ∈ maximalIdeal W, (p : R) ∣ ι₀ x) (hσ : ∀ x, residue W (σ x) = (residue W x) ^ p)

/-- The prime of the cycle is the prime used for the residue Frobenius. -/
@[simp] theorem ofFrobeniusLift_p :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).p = p := (rfl)

/-- The exponent of the cycle is the stride of the iterates. -/
@[simp] theorem ofFrobeniusLift_e :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).e = e := (rfl)

/-- The cycle uses the supplied square root. -/
@[simp] theorem ofFrobeniusLift_w :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).w = w := (rfl)

/-- The map at index `i` is obtained by applying the Frobenius lift `e * i.val` times
before the initial map. -/
@[simp] theorem ofFrobeniusLift_ι (i : ZMod N) :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).ι i =
      ι₀.comp ((σ ^ e) ^ i.val) := (rfl)

/-- The parity of a letter is the initial parity flipped when its standard representative is odd. -/
@[simp] theorem ofFrobeniusLift_isEven (i : ZMod N) :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).isEven i =
      (evenAtZero ^^ decide (Odd i.val)) := (rfl)

/-- The power of the constructed cycle is `p ^ e`. -/
@[simp] theorem ofFrobeniusLift_P :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).P = p ^ e := by
  simp only [P_def, ofFrobeniusLift_p, ofFrobeniusLift_e]

/-- The residue-field size of the constructed cycle is `(p ^ e) ^ N`. -/
@[simp] theorem ofFrobeniusLift_q :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).q = (p ^ e) ^ N := by
  simp only [q_def, ofFrobeniusLift_P]

/-- Changing coefficients commutes with constructing the cycle from the lift. -/
@[simp] theorem map_ofFrobeniusLift {S : Type*} [CommRing S] (f : R →+* S) :
    (ofFrobeniusLift σ ι₀ w evenAtZero hp hpow hN hw hcard hι hσ).map f =
      ofFrobeniusLift σ (f.comp ι₀) (f w) evenAtZero hp hpow hN
        (by rw [← map_pow, hw, map_natCast]) hcard
        (fun x hx ↦ by simpa using map_dvd f (hι x hx)) hσ := by
  apply FrobeniusCycle.ext
  · funext i
    rw [map_ι, ofFrobeniusLift_ι, ofFrobeniusLift_ι, RingHom.comp_assoc]
  · simp
  · simp

end TauCeti.FrobeniusCycle
