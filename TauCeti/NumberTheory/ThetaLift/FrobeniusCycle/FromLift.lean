/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Data.ZMod.Two
import TauCeti.Dynamics.PeriodicPts.Chain

/-!
# Frobenius cycles from a lift over a local ring

Over a local ring with residue field of size `(p ^ e) ^ N`, a lift of the `p ^ e`-power map
provides the letter maps by iteration, followed by the initial map into the coefficient ring,
which sends the maximal ideal into `(p)`. For even length `N` and either
initial parity, the congruence from the last letter back to the first follows
from the cardinality of the residue field. No period of the lift itself is needed.

The arithmetic motivation is the corrected-letter cycle of `New.Data.IsMarked.exists_frobeniusCycle`
in lsernau/grh-lean (`New/UpperBound/Divisibility/MarkOperator.lean`, commit `72fead1`).
-/

public section

namespace TauCeti.FrobeniusCycle

open IsLocalRing

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N p e : ℕ}

/-- A lift `τ` of the `p ^ e`-power map on the residue field gives a Frobenius cycle of even
length `N` with letter `i` given by `ι₀.comp (τ ^ i.val)`. If `i.val + 1 < N`, passing to the
next letter precomposes with `τ`. The residue-field size `(p ^ e) ^ N` gives the Frobenius
congruence modulo `p` from the last letter back to `ι₀`, without requiring `τ ^ N = 1`.
The initial map `ι₀` sends the maximal ideal into `(p)` in the target ring, and the initial
parity is `evenAtZero`. -/
def ofFrobeniusLift (τ : W →+* W) (ι₀ : W →+* R) (w : R)
    (evenAtZero : Bool) (hp : p.Prime) (hpow : 5 ≤ p ^ e)
    (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = (p ^ e) ^ N)
    (hι : ∀ x ∈ maximalIdeal W, (p : R) ∣ ι₀ x)
    (hτ : ∀ x, residue W (τ x) = (residue W x) ^ (p ^ e)) :
    FrobeniusCycle W R N := by
  have : NeZero N := ⟨fun h ↦ not_subsingleton (ResidueField W) <|
    (Nat.card_eq_one_iff_unique.mp (by simpa [h] using hcard)).1⟩
  refine
    { p := p
      prime := hp
      e := e
      five_le_pow := hpow
      ι := fun i ↦ ι₀.comp (τ ^ i.val)
      isEven := fun i ↦ evenAtZero ^^ decide (Odd i.val)
      isEven_add_one := ?_
      w := w
      w_sq := hw
      card_residueField := hcard
      dvd_ι_add_one_sub_pow := ?_ }
  · intro i
    have hparity : Odd (i + 1).val ↔ ¬Odd i.val := by
      simp only [← Nat.not_even_iff_odd, i.even_val_add_one_iff hN, not_not]
    simp only [hparity, decide_not]
    cases evenAtZero <;> cases decide (Odd i.val) <;> rfl
  · intro i x
    have hperiod : Function.IsPeriodicPt (fun z : ResidueField W ↦ z ^ (p ^ e)) N
        (residue W x) := by
      have : Finite (ResidueField W) :=
        Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
      rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate, ← hcard]
      exact TauCeti.pow_natCard _
    simp only [RingHom.comp_apply, ← map_pow ι₀, ← map_sub ι₀]
    apply hι
    apply (residue_eq_zero_iff _).mp
    simpa only [map_sub, sub_eq_zero, map_pow, (residue W).map_pow_endomorphism_apply hτ,
      pow_iterate] using hperiod.iterate_val_add_one_apply i

variable (τ : W →+* W) (ι₀ : W →+* R) (w : R) (evenAtZero : Bool)
  (hp : p.Prime) (hpow : 5 ≤ p ^ e)
  (hN : Even N) (hw : w ^ 2 = p) (hcard : Nat.card (ResidueField W) = (p ^ e) ^ N)
  (hι : ∀ x ∈ maximalIdeal W, (p : R) ∣ ι₀ x)
  (hτ : ∀ x, residue W (τ x) = (residue W x) ^ (p ^ e))

/-- The prime of the cycle is the prime used for the residue Frobenius. -/
@[simp] theorem ofFrobeniusLift_p :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).p = p := (rfl)

/-- The cycle uses the exponent `e` in the residue power `p ^ e`. -/
@[simp] theorem ofFrobeniusLift_e :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).e = e := (rfl)

/-- The cycle uses the supplied square root. -/
@[simp] theorem ofFrobeniusLift_w :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).w = w := (rfl)

/-- The map at index `i` is obtained by applying the Frobenius lift `i.val` times
before the initial map. -/
@[simp] theorem ofFrobeniusLift_ι (i : ZMod N) :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).ι i =
      ι₀.comp (τ ^ i.val) := (rfl)

/-- The parity of a letter is the initial parity flipped when its standard representative is odd. -/
@[simp] theorem ofFrobeniusLift_isEven (i : ZMod N) :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).isEven i =
      (evenAtZero ^^ decide (Odd i.val)) := (rfl)

/-- The power of the constructed cycle is `p ^ e`. -/
@[simp] theorem ofFrobeniusLift_P :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).P = p ^ e := by
  simp only [P_def, ofFrobeniusLift_p, ofFrobeniusLift_e]

/-- The residue-field size of the constructed cycle is `(p ^ e) ^ N`. -/
@[simp] theorem ofFrobeniusLift_q :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).q = (p ^ e) ^ N := by
  simp only [q_def, ofFrobeniusLift_P]

/-- Changing coefficients commutes with constructing the cycle from the lift. -/
@[simp] theorem map_ofFrobeniusLift {S : Type*} [CommRing S] (f : R →+* S) :
    (ofFrobeniusLift τ ι₀ w evenAtZero hp hpow hN hw hcard hι hτ).map f =
      ofFrobeniusLift τ (f.comp ι₀) (f w) evenAtZero hp hpow hN
        (by rw [← map_pow, hw, map_natCast]) hcard
        (fun x hx ↦ by simpa using map_dvd f (hι x hx)) hτ := by
  apply FrobeniusCycle.ext
  · funext i
    rw [map_ι, ofFrobeniusLift_ι, ofFrobeniusLift_ι, RingHom.comp_assoc]
  · simp
  · simp

end TauCeti.FrobeniusCycle
