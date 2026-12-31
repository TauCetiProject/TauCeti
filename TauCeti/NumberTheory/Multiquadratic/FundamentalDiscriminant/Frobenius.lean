/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Frobenius elements on square roots and the Kronecker symbol

Let `x` be a square root of an integer `d` in a field of characteristic zero. An arithmetic
Frobenius element at a prime `p` fixes `x` exactly when `d` is a square modulo `p`, if `p` is odd
and does not divide `d` (`NumberField.isArithFrobAt_apply_sqrt_eq_self_iff`), and exactly when
`d ≡ 1 mod 8`, if `p = 2` and `d ≡ 1 mod 4`
(`TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight`). In terms of the Kronecker symbol of
`TauCeti.Multiquadratic.fundamentalDiscriminant d` the two cases have the same statement.

## Main results

* `TauCeti.Multiquadratic.isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym`: a Frobenius element at
  a prime `p` that does not divide `fundamentalDiscriminant d` fixes `√d` exactly when the Kronecker
  symbol `(fundamentalDiscriminant d / p)` is `1`.
-/

public section

open NumberField

namespace TauCeti.Multiquadratic

/-- **Frobenius elements on `√d`.** At a prime `p` that does not divide `fundamentalDiscriminant d`,
an arithmetic Frobenius element fixes a square root of `d` exactly when the Kronecker symbol
`(fundamentalDiscriminant d / p)` is `1`. For squarefree `d` this says that at a prime `p` that is
unramified in `ℚ(√d)`, a Frobenius element fixes `√d` exactly when `p` splits in `ℚ(√d)`. -/
theorem isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] {d : ℤ} (hpd : ¬(p : ℤ) ∣ fundamentalDiscriminant d) {x : K}
    (hx : x ^ 2 = algebraMap ℤ K d) (Q : Ideal (𝓞 K)) [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    σ x = x ↔ kroneckerSym (fundamentalDiscriminant d) p = 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hd4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one d).mp hpd
    have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa
    rw [isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hx hd4 Q hσ,
      fundamentalDiscriminant_of_mod_four_eq_one hd4, Nat.cast_ofNat, kroneckerSym_two_right,
      ZMod.χ₈_int_eq_if_mod_eight]
    split_ifs <;> simp <;> omega
  · have hpd' : ¬(p : ℤ) ∣ d := fun h ↦ hpd (h.trans (dvd_fundamentalDiscriminant d))
    rw [NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hpd' hx Q hσ,
      kroneckerSym_eq_legendreSym _ _ hp2, legendreSym_fundamentalDiscriminant d hp2]

end TauCeti.Multiquadratic
