/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.HilbertSymbol.Conic
import TauCeti.NumberTheory.QuadraticForm.Global.NormForm
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Squares

/-!
# The Hasse principle for rational conics over the `p`-adic fields

The conic `a X² + b Y² = 1` with rational coefficients has a rational point exactly when it has a
point over `ℚ_p` for every prime `p`. No condition at the real place is needed: by the product
formula for the Hilbert symbol over `ℚ`, the real symbol is determined by the `p`-adic ones. In
terms of the sign `TauCeti.conicSymbol` the statement includes the degenerate conics with `a = 0` or
`b = 0`, which reduce to the fact that a rational number is a square exactly when it is a square in
every `ℚ_p` (`Rat.isSquare_iff_forall_isSquare_padic`).

## Main results

* `Rat.conicSymbol_eq_one_iff_forall_padic`: a rational conic `a X² + b Y² = 1` has a
  rational point exactly when it has a point over `ℚ_p` for every prime `p`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Springer (1973), Chapter III, §2, Theorem 3, and
  Chapter IV, §3.2, Theorem 8 and Corollary 3.
-/

public section

open IsDedekindDomain NumberField TauCeti

namespace Rat

/-- **The Hasse principle for rational conics.** The conic `a X² + b Y² = 1` with rational
coefficients has a rational point exactly when it has a point over `ℚ_p` for every prime `p`. -/
theorem conicSymbol_eq_one_iff_forall_padic (a b : ℚ) :
    conicSymbol ℚ a b = 1 ↔ ∀ (p : ℕ) [Fact p.Prime], conicSymbol ℚ_[p] (a : ℚ_[p]) b = 1 := by
  refine ⟨fun h p _ ↦ by simpa using conicSymbol_map_eq_one (algebraMap ℚ ℚ_[p]) h, fun h ↦ ?_⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- The degenerate conics: a coefficient is zero, and the other one is a square.
  have hzero {c : ℚ} (hc : ∀ (p : ℕ) [Fact p.Prime], conicSymbol ℚ_[p] 0 (c : ℚ_[p]) = 1) :
      conicSymbol ℚ 0 c = 1 :=
    conicSymbol_zero_left_eq_one_iff.mpr
      ⟨by simpa using (conicSymbol_zero_left_eq_one_iff.mp (hc 2)).1,
        c.isSquare_iff_forall_isSquare_padic.mpr fun p _ ↦
          (conicSymbol_zero_left_eq_one_iff.mp (hc p)).2⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact hzero fun p _ ↦ by simpa using h p
  rcases eq_or_ne b 0 with rfl | hb
  · rw [conicSymbol_comm]
    exact hzero fun p _ ↦ by simpa [conicSymbol_comm] using h p
  lift a to ℚˣ using ha.isUnit
  lift b to ℚˣ using hb.isUnit
  have hpadic (ℓ : Nat.Primes) : hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) = 1 := by
    rw [← conicSymbol_eq_hilbertSymbol two_ne_zero]
    simpa [eq_ratCast] using h ℓ
  -- By the product formula, the real symbol is `1` as well.
  have hreal := finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one a b
  rw [finprod_congr hpadic, finprod_one, one_mul] at hreal
  rw [conicSymbol_eq_hilbertSymbol two_ne_zero, hilbertSymbol_eq_one_iff_forall_places]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨ℓ, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
    rw [hilbertSymbol_unitAtFinitePlace_rat, hpadic]
  · have hw (x : ℚˣ) : unitAtRealPlace w x = Units.map (algebraMap ℚ ℝ).toMonoidHom x := by
      ext
      simp [eq_ratCast]
    rw [hw, hw, hreal]

end Rat
