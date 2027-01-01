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
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.SquareClass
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
on the fundamental-discriminant character with squareness in the local field. For an arbitrary
integer `d`, the condition on the Kronecker symbol of `fundamentalDiscriminant d` makes `d` a local
square (`isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one`), and the converse
holds at `p` if `p² ∤ d` (`kroneckerSym_fundamentalDiscriminant_eq_one_iff_isSquare_padic`).
Consequently
(`Int.IsFundamentalDiscr.mul_neg_mod_eight_eq_one_isSquare_div`), if a positive fundamental
discriminant `δ`, coprime to `D₀`, splits at `2` and at the primes carrying the prescriptions, the
product `D₀ δ` is again a negative fundamental discriminant `≡ 1 (mod 8)` with the local square
classes and the split primes of `D₀`. Coprimality follows when every prime dividing `D₀` splits in
`δ`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math.
  191 (2020), §§3–4.
-/

public section

open NumberField NumberField.InfinitePlace Rat.HeightOneSpectrum

namespace TauCeti.Multiquadratic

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
  refine ⟨(x : ℚ).squareClassDiscr, Rat.isFundamentalDiscr_squareClassDiscr x.ne_zero, ?_, ?_⟩
  · have h := Real.isSquare_iff.mp (hreal ⟨w, Finset.mem_singleton_self _⟩)
    have hb : (b : ℝ) = ((s : ℤ) : ℝ) := by simp [b]
    rw [hb] at h
    have hn := x.ne_zero
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp at h
      simpa using Rat.squareClassDiscr_pos_iff.mpr (lt_of_le_of_ne (by exact_mod_cast h) hn.symm)
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, div_neg, div_one,
        neg_nonneg] at h
      simp at h
      simpa using Rat.squareClassDiscr_neg_iff.mpr (lt_of_le_of_ne (by exact_mod_cast h) hn)
  · intro p hp
    obtain ⟨c, hc, he⟩ := Rat.exists_eq_squarefreePart_mul_sq x.ne_zero
    have h := hx' p hp
    rw [he, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, mul_div_right_comm,
      (Rat.cast_ne_zero.mpr hc).isUnit.isSquare_mul_sq_iff] at h
    rwa [Rat.squareClassDiscr_def, isSquare_fundamentalDiscriminant_div_iff]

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
  let b := Function.update a r (padicPrimeUnit r.val)⁻¹
  obtain ⟨D, hD, hs, hloc⟩ := exists_isFundamentalDiscr_isSquare_div (insert r S) b s
  have hbound : D.natAbs ≤ n := by
    refine hn ⟨D, ⟨hD, hs, fun p hp => ?_⟩, rfl⟩
    simpa [b, Function.update_of_ne (ne_of_mem_of_not_mem hp hr)] using
      hloc p (Finset.mem_insert_of_mem hp)
  have hdvd : (r.val : ℤ) ∣ D := by
    by_contra h
    let u := Units.mk0 (D : ℚ_[r]) (Int.cast_ne_zero.mpr hD.ne_zero)
    have hu : (normalizedValuation ℚ_[r] u).toAdd = 0 := by
      rw [Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, Padic.valuation_intCast,
        padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero]
    apply not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation
      (isUniformizer_padicPrimeUnit r.val) (w := u) (hu ▸ Even.zero)
    rw [← Units.isSquare_coe_iff, Units.val_mul, Units.val_mk0, mul_comm]
    simpa only [b, Function.update_self, Units.val_inv_eq_inv_val, div_inv_eq_mul] using
      hloc r (Finset.mem_insert_self _ _)
  have : q ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD.ne_zero) (Int.natCast_dvd.mp hdvd)
  omega

/-- There are infinitely many fundamental discriminants. -/
theorem infinite_setOf_isFundamentalDiscr : {D : ℤ | D.IsFundamentalDiscr}.Infinite := by
  refine Set.Infinite.mono ?_ (infinite_isFundamentalDiscr_isSquare_div ∅ (fun _ ↦ 1) 1)
  exact fun _ h ↦ h.1

/-- **Local squares and the Kronecker symbol.** Let `p` be a prime and `d` an integer not divisible
by `p²`. Then the Kronecker symbol `(fundamentalDiscriminant d / p)` is `1` exactly when `d` is a
square in `ℚ_p`. For squarefree `d` both conditions say that `p` splits in `ℚ(√d)`. -/
theorem kroneckerSym_fundamentalDiscriminant_eq_one_iff_isSquare_padic {d : ℤ} {p : ℕ}
    [hp : Fact p.Prime] (hd : ¬(p : ℤ) ^ 2 ∣ d) :
    kroneckerSym (fundamentalDiscriminant d) p = 1 ↔ IsSquare (d : ℚ_[p]) := by
  by_cases hpd : (p : ℤ) ∣ d
  · -- The symbol is `0`, and `d` has valuation `1`.
    refine iff_of_false (fun h ↦ not_dvd_of_kroneckerSym_fundamentalDiscriminant_ne_zero
      hp.out.ne_one (h.trans_ne one_ne_zero) hpd) ?_
    rintro ⟨z, hz⟩
    have hval := congrArg Padic.valuation hz
    rw [Padic.valuation_intCast, ← sq, Padic.valuation_pow] at hval
    have h1 := (padicValInt_dvd_iff 1 d).mp (by simpa using hpd)
    have h2 := (padicValInt_dvd_iff 2 d).not.mp hd
    omega
  rcases eq_or_ne p 2 with rfl | hp2
  · have hu : IsUnit (d : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr hpd
    have he := isSquare_coe_iff_mem_unitsPrincipal_three hu.unit
    rw [mem_unitsPrincipal_iff_toZModPow, IsUnit.unit_spec, map_intCast,
      PadicInt.coe_intCast] at he
    rw [he, Nat.cast_ofNat, kroneckerSym_fundamentalDiscriminant_two_eq_one_iff]
    simpa using (ZMod.intCast_eq_intCast_iff' d 1 8).symm
  · rw [kroneckerSym_eq_legendreSym _ _ hp2, legendreSym_fundamentalDiscriminant d hp2,
      Padic.isSquare_intCast_iff_legendreSym_eq_one hp2 hpd]

/-- If the Kronecker symbol `(fundamentalDiscriminant d / p)` at a prime `p` is `1`, then `d` is a
square in `ℚ_p`. For squarefree `d` the hypothesis says that `p` splits in `ℚ(√d)`. The converse
holds if `p² ∤ d` (`kroneckerSym_fundamentalDiscriminant_eq_one_iff_isSquare_padic`). It fails for
`d = 68` and `p = 2`, where the symbol is `0` and `68 = 2² · 17` is a square. -/
theorem isSquare_intCast_padic_of_kroneckerSym_fundamentalDiscriminant_eq_one {d : ℤ} {p : ℕ}
    [hp : Fact p.Prime] (h : kroneckerSym (fundamentalDiscriminant d) p = 1) :
    IsSquare (d : ℚ_[p]) :=
  (kroneckerSym_fundamentalDiscriminant_eq_one_iff_isSquare_padic fun hd ↦
    not_dvd_of_kroneckerSym_fundamentalDiscriminant_ne_zero hp.out.ne_one (h.trans_ne one_ne_zero)
      ((dvd_pow_self _ two_ne_zero).trans hd)).mp h

/-- At any rational prime, the splitting condition on the discriminant character is
equivalent to the discriminant being a square in the local field. -/
theorem fundamentalDiscriminantChar_eq_one_iff_isSquare {D : ℤ} (hD : D.IsFundamentalDiscr)
    {p : ℕ} [hp : Fact p.Prime] :
    fundamentalDiscriminantChar D hD p = 1 ↔ IsSquare (D : ℚ_[p]) := by
  obtain ⟨d, hd, rfl⟩ := isFundamentalDiscr_iff_exists_squarefree.mp hD
  have hpd : ¬(p : ℤ) ^ 2 ∣ d := fun h ↦
    (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (hd _ (sq (p : ℤ) ▸ h))
  have hs : IsSquare ((fundamentalDiscriminant d : ℤ) : ℚ_[p]) ↔ IsSquare (d : ℚ_[p]) := by
    simpa only [div_one] using isSquare_fundamentalDiscriminant_div_iff d (1 : ℚ_[p])
  rw [hs, ← kroneckerSym_fundamentalDiscriminant_eq_one_iff_isSquare_padic hpd,
    ← fundamentalDiscriminantChar_intCast hD, Int.cast_natCast]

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

/-- **The second discriminant of a locally prescribed quadratic twist.** Let `D₀` be a negative
fundamental discriminant with `D₀ ≡ 1 (mod 8)`, square class `a p` at every prime `p ∈ S`, and
every prime of `T` split, as provided by
`infinite_isFundamentalDiscr_neg_mod_eight_eq_one_isSquare_div`. Let `δ` be a positive
fundamental discriminant coprime to `D₀`, in which `2` and every prime of `S` and of `T` split.
Then `D₀ δ` satisfies the same conditions: it is a negative fundamental discriminant with
`D₀ δ ≡ 1 (mod 8)`, square class `a p` at every prime `p ∈ S`, and every prime of `T` split.
Coprimality holds as soon as every prime dividing `D₀` splits in `δ`
(`Int.IsFundamentalDiscr.isCoprime_of_forall_prime_dvd_fundamentalDiscriminantChar_ne_zero`). -/
theorem _root_.Int.IsFundamentalDiscr.mul_neg_mod_eight_eq_one_isSquare_div
    {S T : Finset Nat.Primes} {a : ∀ p : Nat.Primes, ℚ_[p]ˣ} {D₀ δ : ℤ}
    (hD₀ : D₀.IsFundamentalDiscr) (hneg : D₀ < 0)
    (h8 : D₀ % 8 = 1) (hD₀S : ∀ p ∈ S, IsSquare ((D₀ : ℚ_[p]) / (a p : ℚ_[p])))
    (hD₀T : ∀ p ∈ T, fundamentalDiscriminantChar D₀ hD₀ (p : ℕ) = 1)
    (hδ : δ.IsFundamentalDiscr) (hpos : 0 < δ) (hcop : IsCoprime D₀ δ)
    (hδ₂ : fundamentalDiscriminantChar δ hδ 2 = 1)
    (hδS : ∀ p ∈ S, fundamentalDiscriminantChar δ hδ (p : ℕ) = 1)
    (hδT : ∀ p ∈ T, fundamentalDiscriminantChar δ hδ (p : ℕ) = 1) :
    D₀ * δ < 0 ∧ D₀ * δ % 8 = 1 ∧
      (∀ p ∈ S, IsSquare (((D₀ * δ : ℤ) : ℚ_[p]) / (a p : ℚ_[p]))) ∧
      ∃ hD : (D₀ * δ).IsFundamentalDiscr,
        ∀ p ∈ T, fundamentalDiscriminantChar (D₀ * δ) hD (p : ℕ) = 1 := by
  refine ⟨mul_neg_of_neg_of_pos hneg hpos, ?_, fun p hp ↦ ?_, hD₀.mul hδ hcop, fun p hp ↦ ?_⟩
  · rw [Int.mul_emod, h8, (fundamentalDiscriminantChar_two_eq_one_iff hδ).mp hδ₂]
    rfl
  · -- `δ` is a nonzero square in `ℚ_p`, since `p` splits in `δ`
    rw [Int.cast_mul, mul_div_right_comm,
      (Int.cast_ne_zero.mpr hδ.ne_zero).isUnit.isSquare_mul_iff_right
        ((fundamentalDiscriminantChar_eq_one_iff_isSquare hδ).mp (hδS p hp))]
    exact hD₀S p hp
  · have h := fundamentalDiscriminantChar_mul hD₀ hδ hcop (p : ℕ)
    simp only [Int.cast_natCast] at h
    rw [h, hD₀T p hp, hδT p hp, mul_one]

end TauCeti.Multiquadratic
