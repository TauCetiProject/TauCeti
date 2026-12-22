/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Algebra.Group.Even
import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.SerreSigns

/-!
# Fundamental discriminants with prescribed local square classes

The choice of an auxiliary quadratic twist can require the entire square class at a
ramified prime, where the Dirichlet character takes the value zero for every ramified class.
We realize arbitrary classes at finitely many primes, including 2, with either sign at
infinity. We use weak approximation in square classes
(`TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places`) and pass from a
rational representative to the fundamental discriminant of its squarefree part.
The theorem `infinite_isFundamentalDiscr_neg_mod_eight_eq_one_isSquare_div` combines
these prescriptions with splitting at 2 and any further finite set of primes.

For the second twist in Skinner's argument, a splitting condition on the twisting
discriminant suffices to preserve the original local classes. We identify this condition
on the fundamental-discriminant character with squareness in the local field.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math.
  191 (2020), §§3–4.
-/

public section

open NumberField NumberField.InfinitePlace Rat.HeightOneSpectrum

namespace TauCeti.Multiquadratic

/-- Replacing the numerator by its fundamental discriminant preserves squareness of
a quotient in every field of characteristic different from two. -/
theorem isSquare_fundamentalDiscriminant_div_iff {K : Type*} [Field K] [NeZero (2 : K)]
    (d : ℤ) (a : K) :
    IsSquare ((fundamentalDiscriminant d : K) / a) ↔ IsSquare ((d : K) / a) := by
  obtain ⟨c, hc, he⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hc0 : (c : K) ≠ 0 := by rcases hc with rfl | rfl <;> simp [NeZero.ne]
  rw [← he, Int.cast_mul, Int.cast_pow, mul_div_assoc, hc0.isUnit.isSquare_sq_mul_iff]

/-- A fundamental discriminant of either prescribed sign realizes any finite family of
local square classes. The representative at each prime can have arbitrary valuation. -/
theorem exists_isFundamentalDiscr_isSquare_div (S : Finset Nat.Primes)
    (a : ∀ p : Nat.Primes, ℚ_[p]ˣ) (s : ℤˣ) :
    ∃ D : ℤ, D.IsFundamentalDiscr ∧ 0 < (s : ℤ) * D ∧
      ∀ p ∈ S, IsSquare ((D : ℚ_[p]) / (a p : ℚ_[p])) := by
  classical
  let V := S.image (primesEquiv (R := 𝓞 ℚ)).symm
  let w : {v : InfinitePlace ℚ // v.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  let b := Units.map (Int.castRingHom ℝ).toMonoidHom s
  let e (v : V) := adicCompletion.padicEquiv v.val
  obtain ⟨x, hx, hreal⟩ := GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places
    V {w} (fun v => Units.mk0 ((e v).symm (a (primesEquiv v.val)))
      ((map_ne_zero _).mpr (Units.ne_zero _))) (fun _ => b)
  have hx' (p : Nat.Primes) (hp : p ∈ S) :
      IsSquare (((x : ℚ) : ℚ_[p]) / (a p : ℚ_[p])) := by
    suffices ∀ v : V, IsSquare (((x : ℚ) : ℚ_[primesEquiv v.val]) /
        (a (primesEquiv v.val) : ℚ_[primesEquiv v.val])) by
      obtain ⟨v, rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective p
      exact this ⟨v, Finset.mem_image.mpr ⟨_, hp, Equiv.symm_apply_apply _ _⟩⟩
    intro v
    simpa only [map_div₀, Units.val_mk0, ContinuousAlgEquiv.apply_symm_apply,
      eq_ratCast, map_ratCast] using (hx v).map (e v)
  have hsign : 0 < (s : ℤ) * (x : ℚ).squarefreePart := by
    have h := Real.isSquare_iff.mp (hreal ⟨w, Finset.mem_singleton_self _⟩)
    have hb : (b : ℝ) = ((s : ℤ) : ℝ) := by simp [b]
    rw [hb] at h
    have hn := x.ne_zero
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp at h
      simpa using Rat.squarefreePart_pos_iff.mpr (lt_of_le_of_ne (by exact_mod_cast h) hn.symm)
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, div_neg, div_one,
        neg_nonneg] at h
      simp at h
      simpa using Rat.squarefreePart_neg_iff.mpr (lt_of_le_of_ne (by exact_mod_cast h) hn)
  refine ⟨_, isFundamentalDiscr_fundamentalDiscriminant
    (Rat.squarefree_squarefreePart x.ne_zero), ?_, ?_⟩
  · rw [fundamentalDiscriminant_def]
    split <;> nlinarith
  · intro p hp
    obtain ⟨c, hc, he⟩ := Rat.exists_eq_squarefreePart_mul_sq x.ne_zero
    have h := hx' p hp
    rw [he, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, mul_div_right_comm,
      (Rat.cast_ne_zero.mpr hc).isUnit.isSquare_mul_sq_iff] at h
    exact (isSquare_fundamentalDiscriminant_div_iff _ _).mpr h

/-- Infinitely many fundamental discriminants realize the prescribed sign and local
square classes. In particular any finite list of quadratic fields can be excluded. -/
theorem infinite_isFundamentalDiscr_isSquare_div (S : Finset Nat.Primes)
    (a : ∀ p : Nat.Primes, ℚ_[p]ˣ) (s : ℤˣ) :
    Set.Infinite {D : ℤ | D.IsFundamentalDiscr ∧ 0 < (s : ℤ) * D ∧
      ∀ p ∈ S, IsSquare ((D : ℚ_[p]) / (a p : ℚ_[p]))} := by
  classical
  intro hfin
  obtain ⟨n, hn⟩ := (hfin.image Int.natAbs).bddAbove
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max n (S.sup Subtype.val) + 1)
  let r : Nat.Primes := ⟨q, hprime⟩
  have : Fact q.Prime := ⟨hprime⟩
  have hr : r ∉ S := by
    intro h
    have : q ≤ S.sup Subtype.val := Finset.le_sup (f := Subtype.val) h
    omega
  -- Force ramification at a prime larger than every discriminant in the putative list.
  have hr0 : (r.val : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  let b := Function.update a r (Units.mk0 _ hr0)
  obtain ⟨D, hD, hs, hloc⟩ := exists_isFundamentalDiscr_isSquare_div (insert r S) b s
  have hbound : D.natAbs ≤ n := by
    refine hn ⟨D, ⟨hD, hs, fun p hp => ?_⟩, rfl⟩
    simpa [b, Function.update_of_ne (ne_of_mem_of_not_mem hp hr)] using
      hloc p (Finset.mem_insert_of_mem hp)
  have hdvd : (r.val : ℤ) ∣ D := by
    obtain ⟨y, hy⟩ := hloc r (Finset.mem_insert_self _ _)
    simp only [b, Function.update_self, Units.val_mk0, ← sq, div_eq_iff hr0] at hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [hD.ne_zero] at hy
    by_contra h
    have hv := congrArg Padic.valuation hy
    rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd h,
      Padic.valuation_mul (pow_ne_zero _ hy0) hr0, Padic.valuation_pow, Padic.valuation_p] at hv
    norm_num at hv
    omega
  have : q ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD.ne_zero) (Int.natCast_dvd.mp hdvd)
  omega

/-- At any rational prime, the splitting condition on the discriminant character is
equivalent to the discriminant being a square in the local field. -/
theorem fundamentalDiscriminantChar_eq_one_iff_isSquare {D : ℤ} (hD : D.IsFundamentalDiscr)
    {p : ℕ} [Fact p.Prime] :
    fundamentalDiscriminantChar D hD p = 1 ↔ IsSquare (D : ℚ_[p]) := by
  obtain ⟨d, hd, rfl⟩ := isFundamentalDiscr_iff_exists_squarefree.mp hD
  have hs : IsSquare ((fundamentalDiscriminant d : ℤ) : ℚ_[p]) ↔ IsSquare (d : ℚ_[p]) := by
    simpa only [div_one] using isSquare_fundamentalDiscriminant_div_iff d (1 : ℚ_[p])
  rw [hs]
  have hunit (h : IsSquare (d : ℚ_[p])) : ¬ (p : ℤ) ∣ d := by
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
    have hval := Rat.prime_dvd_squarefreePart_iff (p := p) hd0
    rw [Rat.squarefreePart_intCast_of_squarefree hd, ← Padic.valuation_ratCast,
      Rat.cast_intCast] at hval
    obtain ⟨z, hz⟩ := h
    rw [hval, hz, ← sq, Padic.valuation_pow]
    simp
  by_cases hp : p = 2
  · subst p
    rw [Nat.cast_ofNat, fundamentalDiscriminantChar_two_eq_one_iff, fundamentalDiscriminant_def]
    by_cases h : (2 : ℤ) ∣ d
    · have hn : ¬ IsSquare (d : ℚ_[2]) := fun hs => hunit hs (by simpa using h)
      rw [iff_false_intro hn, iff_false]
      split <;> omega
    have hu : IsUnit (d : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr (by simpa using h)
    have he := isSquare_coe_iff_mem_unitsPrincipal_three hu.unit
    rw [mem_unitsPrincipal_iff_toZModPow, IsUnit.unit_spec, map_intCast,
      PadicInt.coe_intCast] at he
    have hm : (d : ZMod (2 ^ 3)) = 1 ↔ d % 8 = 1 := by
      simpa using ZMod.intCast_eq_intCast_iff' d 1 8
    rw [he, hm]
    split <;> omega
  rw [fundamentalDiscriminantChar_fundamentalDiscriminant_natCast hd hp]
  by_cases h : (p : ℤ) ∣ d
  · rw [(legendreSym.eq_zero_iff _ _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)]
    exact iff_of_false zero_ne_one (fun hs => hunit hs h)
  exact (Padic.isSquare_intCast_iff_legendreSym_eq_one hp h).symm

/-- Infinitely many negative fundamental discriminants have 2 and all primes in `T`
split, with prescribed local square classes on `S`. At any overlap the prescribed
class must be trivial. The congruence modulo 8 in particular makes the discriminant odd. -/
theorem infinite_isFundamentalDiscr_neg_mod_eight_eq_one_isSquare_div (S T : Finset Nat.Primes)
    (a : ∀ p : Nat.Primes, ℚ_[p]ˣ)
    (hcompat : ∀ p ∈ S, ((p : ℕ) = 2 ∨ p ∈ T) → IsSquare (a p : ℚ_[p])) :
    Set.Infinite {D : ℤ | D < 0 ∧ D % 8 = 1 ∧
      (∀ p ∈ S, IsSquare ((D : ℚ_[p]) / (a p : ℚ_[p]))) ∧
      ∃ hD : D.IsFundamentalDiscr, ∀ p ∈ T, fundamentalDiscriminantChar D hD (p : ℕ) = 1} := by
  classical
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  let b (p : Nat.Primes) : ℚ_[p]ˣ := if p ∈ S then a p else 1
  apply (infinite_isFundamentalDiscr_isSquare_div (S ∪ insert two T) b (-1)).mono
  rintro D ⟨hD, hneg, hloc⟩
  have hsplit (p : Nat.Primes) (hp : p ∈ insert two T) :
      fundamentalDiscriminantChar D hD (p : ℕ) = 1 := by
    apply (fundamentalDiscriminantChar_eq_one_iff_isSquare hD).mpr
    have hb : IsSquare (b p : ℚ_[p]) := by
      by_cases hs : p ∈ S
      · simp only [b, ite_eq_left hs]
        apply hcompat p hs
        exact (Finset.mem_insert.mp hp).imp_left (fun he => congrArg Subtype.val he)
      · simp [b, hs]
    simpa only [div_mul_cancel₀ _ (b p).ne_zero] using
      (hloc p (Finset.mem_union_right _ hp)).mul hb
  refine ⟨by simpa using hneg, ?_, ?_, hD, fun p hp => hsplit p (Finset.mem_insert_of_mem hp)⟩
  · apply (fundamentalDiscriminantChar_two_eq_one_iff hD).mp
    simpa [two] using hsplit two (Finset.mem_insert_self _ _)
  · intro p hp
    simpa [b, hp] using hloc p (Finset.mem_union_left _ hp)

end TauCeti.Multiquadratic
