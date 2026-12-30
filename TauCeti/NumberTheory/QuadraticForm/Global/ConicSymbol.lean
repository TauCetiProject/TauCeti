/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.RamificationInertia.SquareRoot

/-!
# Localizing solvable conics

If the conic `b x² + c y² = 1` has a point over a field `k`, it has a point over every extension of
`k`. For a number field `L` over `k` this says that the Hilbert symbol of `b` and `c` is `1` at
every finite place of `L`. Over `ℚ` it follows that `b` is a square at the places above an odd prime
`p` at which `b` has even and `c` has odd valuation.

## Main results

* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one`: the Hilbert symbol of `b`
  and `c` at a finite place is `1` if `b x² + c y² = 1` is solvable over a subfield.
* `TauCeti.isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one`: if `b x² + c y² = 1` is
  solvable over `ℚ`, `v_p(b)` is even and `v_p(c)` is odd, then `b` is a square at the places above
  the odd prime `p`.
-/

public section

open IsDedekindDomain NumberField WithZero

namespace TauCeti

variable {L : Type*} [Field L] [NumberField L] {v : HeightOneSpectrum (𝓞 L)}

/-- **Solvable conics and Hilbert symbols.** If `b x² + c y² = 1` has a point over a field `k`, the
Hilbert symbol of `b` and `c` at every finite place of a number field containing `k` is `1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one {k : Type*} [Field k]
    [Algebra k L] {b c : k} (h : conicSymbol k b c = 1) {B C : Lˣ} (hB : (B : L) = algebraMap k L b)
    (hC : (C : L) = algebraMap k L c) :
    hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1 := by
  obtain ⟨x, y, hxy⟩ := (conicSymbol_eq_one_iff _ _).mp h
  rw [← conicSymbol_eq_hilbertSymbol two_ne_zero, conicSymbol_eq_one_iff]
  refine ⟨algebraMap L _ (algebraMap k L x), algebraMap L _ (algebraMap k L y), ?_⟩
  have := congrArg (fun q ↦ algebraMap L (v.adicCompletion L) (algebraMap k L q)) hxy
  simpa [hB, hC] using this

open scoped AdicCompletionExtension in
/-- **Local squares from a rational conic.** If `b x² + c y² = 1` has a rational point and, at an
odd prime `p`, `b` has even and `c` has odd valuation, then `b` is a square in the completion of a
number field at every place above `p`. -/
theorem isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp2 : p ≠ 2) {b c : ℚ}
    (h : conicSymbol ℚ b c = 1) (hb : Even (padicValRat p b)) (hc : Odd (padicValRat p c)) :
    IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let u : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have hvu : v.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hup : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := .tower_bot v.asIdeal u.asIdeal _
  have he : u.asIdeal.ramificationIdx ℤ = 1 :=
    u.ramificationIdx_eq_one_of_even_padicValRat (p := p) (s := 1) (q := 1) hp2 (by simp)
      (Subsingleton.elim _ _) (by simp)
  have hval {q : ℚ} (hq : q ≠ 0) : log (u.valuation ℚ q) = -padicValRat p q := by
    simpa [he] using congrArg log (u.valuation_algebraMap_rat (L := ℚ) (p := p) hq)
  have hsym := hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one (v := u) h
    (B := Units.mk0 b hb0) (C := Units.mk0 c hc0) rfl rfl
  rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (u.valuation_two_eq_one hp2)
    (by simpa [hval hb0] using hb)] at hsym
  -- So `b` is a square in `ℚ_u`, hence in `L_v`.
  have hsq := Units.isSquare_coe_iff.mpr (hsym.resolve_right (by simpa [hval hc0] using hc))
  rw [HeightOneSpectrum.unitAtFinitePlace_apply, Units.val_mk0, eq_ratCast] at hsq
  simpa only [eq_ratCast, map_ratCast] using
    hsq.map (algebraMap (u.adicCompletion ℚ) (v.adicCompletion L))

end TauCeti
