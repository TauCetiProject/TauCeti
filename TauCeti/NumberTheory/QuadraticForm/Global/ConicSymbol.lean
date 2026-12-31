/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# Localizing solvable conics

If the conic `b x² + c y² = 1` has a point over a commutative ring `k`, it has a point over every
`k`-algebra. For a number field `L` over `k` in which `b` and `c` are not zero, this says that the
Hilbert symbol of `b` and `c` is `1` at every finite place of `L`. If `k` is a number
field, it follows that `b` is a square at the places of `L` above a place of `k` not above `2` at
which `b` has even and `c` has odd valuation.

## Main results

* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one`: the Hilbert symbol of `b`
  and `c`, both nonzero in `L`, at a finite place is `1` if `b x² + c y² = 1` is solvable over a
  ring that maps to `L`.
* `TauCeti.isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one`: if `b x² + c y² = 1` is
  solvable over a number field `K`, and `b` has even and `c` has odd valuation at a place `u` of `K`
  not above `2`, then `b` is a square at the places above `u`.
* `TauCeti.isSquare_algebraMap_adicCompletion_rat_of_conicSymbol_eq_one`: the case `K = ℚ`, in terms
  of `padicValRat` at an odd prime `p`.
-/

public section

open IsDedekindDomain NumberField WithZero

namespace TauCeti

variable {L : Type*} [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 L)}

/-- **Solvable conics and Hilbert symbols.** Let `k` be a commutative ring, `L` a number field that
is a `k`-algebra, and `b, c ∈ k` elements whose images `B`, `C` in `L` are not zero. If
`b x² + c y² = 1` has a point over `k`, the Hilbert symbol of `B` and `C` at every finite place of
`L` is `1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one {k : Type*} [CommRing k]
    [Algebra k L] {b c : k} (h : conicSymbol k b c = 1) {B C : Lˣ} (hB : (B : L) = algebraMap k L b)
    (hC : (C : L) = algebraMap k L c) :
    hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1 := by
  rw [← conicSymbol_eq_hilbertSymbol two_ne_zero]
  simpa [hB, hC] using
    conicSymbol_map_eq_one ((algebraMap L (v.adicCompletion L)).comp (algebraMap k L)) h

/-- **Local squares from a solvable conic.** Let `L / K` be an extension of number fields and `u` a
place of `K` not above `2`. If `b x² + c y² = 1` has a point over `K`, and `b` has even and `c` has
odd valuation at `u`, then `b` is a square in the completion of `L` at every place above `u`. -/
theorem isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one {K : Type*} [Field K]
    [NumberField K] [Algebra K L] {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal]
    (h2 : u.valuation K 2 = 1) {b c : K} (h : conicSymbol K b c = 1)
    (hb : Even (log (u.valuation K b))) (hc : Odd (log (u.valuation K c))) :
    IsSquare (algebraMap L (v.adicCompletion L) (algebraMap K L b)) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hsym := hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one (v := u) h
    (B := Units.mk0 b hb0) (C := Units.mk0 c hc0) (by simp) (by simp)
  rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hb] at hsym
  -- So `b` is a square in `K_u`, hence in `L_v`.
  have hsq := Units.isSquare_coe_iff.mpr (hsym.resolve_right (Int.not_even_iff_odd.mpr hc))
  rw [HeightOneSpectrum.unitAtFinitePlace_apply, Units.val_mk0] at hsq
  simpa only [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] using
    hsq.map (HeightOneSpectrum.completionAlgHom u v)

/-- **Local squares from a rational conic.** If `b x² + c y² = 1` has a rational point and, at an
odd prime `p`, `b` has even and `c` has odd valuation, then `b` is a square in the completion of a
number field at every place above `p`. -/
theorem isSquare_algebraMap_adicCompletion_rat_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp2 : p ≠ 2) {b c : ℚ}
    (h : conicSymbol ℚ b c = 1) (hb : Even (padicValRat p b)) (hc : Odd (padicValRat p c)) :
    IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) := by
  let u : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have hvu : v.asIdeal.LiesOver u.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
  have hup : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := .tower_bot v.asIdeal u.asIdeal _
  -- `u` is unramified over `ℤ`, because `𝓞 ℚ` is `ℤ`.
  have he : u.asIdeal.ramificationIdx ℤ = 1 := by
    rw [← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
  have hval (q : ℚ) : log (u.valuation ℚ q) = -padicValRat p q := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simpa [he] using congrArg log (u.valuation_algebraMap_rat (L := ℚ) (p := p) hq)
  exact isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one (u.valuation_two_eq_one hp2) h
    (by simpa [hval] using hb) (by simpa [hval] using hc)

end TauCeti
