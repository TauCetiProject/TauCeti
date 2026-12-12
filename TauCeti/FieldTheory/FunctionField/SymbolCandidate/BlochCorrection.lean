/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic

/-!
# Bloch's correction of a symbol

Let `K / k` be a function field of one variable, `O` a place of `K` and `S` a finite set of
places not containing `O`. Let `f, g ∈ Kˣ` have zeros and poles only at `O` and at the places of
`S`, and suppose that at each `P ∈ S` the tame value of `{f, g}` is a constant `c_P ∈ kˣ`. For an
integer `C`, let `f_P` be a function with divisor `C(P) − C(O)` for each `P ∈ S`. **Bloch's
correction** of `C {f, g}` is the symbol candidate

`C {f, g} + ∑_{P ∈ S} {f_P, c_P}`

(`TauCeti.SymbolCandidate.blochCorrection`). At a place `P ∈ S` the correction term `{f_P, c_P}`
has tame value `c_P ^ (−C)`, which cancels the tame value `c_P ^ C` of `C {f, g}`; at a place
outside `S` other than `O` every function involved is a unit. So the correction has tame value one
at every place other than `O`. At `O` its tame value is `(tameValue O f g · ∏_{P ∈ S} c_P) ^ C`.

On an elliptic curve `E` with origin `O`, a finite group `T` of rational points annihilated by
`C` gives such functions `f_P` for the nonzero `P ∈ T`, since `C(P) − C(O)` is principal when
`C • P = 0`. When `f` and `g` are supported on `T`, the places of `T` all have degree one, so the
product formula for tame symbols (Weil reciprocity) forces `tameValue O f g · ∏_{P ∈ S} c_P = 1`,
and the correction then has tame value one everywhere. This is how Bloch's elements of `K₂` of an
elliptic curve are constructed from torsion points (Bloch; Young, Lemma 3.1).

## Main definitions

* `TauCeti.SymbolCandidate.blochCorrection C f g S fP c`: the candidate
  `C {f, g} + ∑_{P ∈ S} {f_P, c_P}`.

## Main results

* `TauCeti.SymbolCandidate.tame_blochCorrection`: the tame value of the correction at any place
  `Q`, `tameValue Q f g ^ C · ∏_{P ∈ S} c_P ^ (−ord_Q f_P)`.
* `TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne`: the correction has tame value one
  at every place other than `O`.
* `TauCeti.SymbolCandidate.tame_blochCorrection_base`: its tame value at `O` is
  `(tameValue O f g · ∏_{P ∈ S} c_P) ^ C`.
* `TauCeti.SymbolCandidate.forall_tame_blochCorrection_eq_one_iff`: the correction has tame value
  one at every place exactly when `(tameValue O f g · ∏_{P ∈ S} c_P) ^ C = 1`.

## References

* S. Bloch, *Algebraic K-theory and zeta functions of elliptic curves*, Proceedings of the
  International Congress of Mathematicians, Helsinki, 1978, vol. 2, 511–515.
* R. de Jeu, T. Dokchitser and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §4.
* M. Young, *K₂ and L-series of elliptic curves over real quadratic fields*, Lemma 3.1.
-/

public section

namespace TauCeti.SymbolCandidate

open AlgebraicGeometry

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Bloch's correction** `C {f, g} + ∑_{P ∈ S} {f_P, c_P}` of the symbol `C {f, g}` along a
finite set `S` of places, by functions `f_P` and constants `c_P ∈ kˣ`. When `f_P` has divisor
`C(P) − C(O)` and `c_P` is the tame value of `{f, g}` at `P`, it has tame value one at every
place other than `O` (`TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne`). -/
noncomputable def blochCorrection (C : ℤ) (f g : Kˣ) (S : Finset (Place k K))
    (fP : Place k K → Kˣ) (c : Place k K → kˣ) : SymbolCandidate K :=
  C • Finsupp.single (f, g) 1 +
    ∑ P ∈ S, Finsupp.single (fP P, Units.map (algebraMap k K : k →* K) (c P)) 1

theorem blochCorrection_def (C : ℤ) (f g : Kˣ) (S : Finset (Place k K))
    (fP : Place k K → Kˣ) (c : Place k K → kˣ) :
    blochCorrection C f g S fP c = C • Finsupp.single (f, g) 1 +
      ∑ P ∈ S, Finsupp.single (fP P, Units.map (algebraMap k K : k →* K) (c P)) 1 :=
  (rfl)

/-- The tame value of Bloch's correction at a place `Q` is
`tameValue Q f g ^ C · ∏_{P ∈ S} c_P ^ (−ord_Q f_P)`. -/
@[simp]
theorem tame_blochCorrection (C : ℤ) (f g : Kˣ) (S : Finset (Place k K))
    (fP : Place k K → Kˣ) (c : Place k K → kˣ) (Q : Place k K) :
    tame Q (blochCorrection C f g S fP c) = Q.tameValue f g ^ C *
      ∏ P ∈ S, Units.map (algebraMap k Q.ResidueField : k →* Q.ResidueField) (c P) ^
        (-Q.ord (fP P : K)) := by
  simp only [blochCorrection_def, tame_add, tame_zsmul, tame_single, zpow_one, tame_sum,
    Place.tameValue_map_algebraMap_right]

/-- The order at `Q` of a function with divisor `C(P) − C(O)`. -/
private theorem ord_eq_of_principal_eq (hK : IsFunctionField k K) {C : ℤ} {O P : Place k K}
    {z : Kˣ} (hz : Divisor.principal hK z = C • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint O))
    (Q : Place k K) :
    Q.ord (z : K) =
      C * ((WeilDivisor.ofPoint P).coeff Q - (WeilDivisor.ofPoint O).coeff Q) := by
  rw [← Divisor.coeff_principal hK, hz, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]

/-- **Bloch's correction is unramified away from `O`.** Let `f, g` have zeros and poles only at
`O` and at the places of `S`, let `f_P` have divisor `C(P) − C(O)` and let `c_P ∈ kˣ` be the tame
value of `{f, g}` at `P`, for each `P ∈ S`. Then `C {f, g} + ∑_{P ∈ S} {f_P, c_P}` has tame value
one at every place other than `O`. -/
theorem tame_blochCorrection_eq_one_of_ne (hK : IsFunctionField k K) {C : ℤ} {f g : Kˣ}
    {O : Place k K} {S : Finset (Place k K)}
    (hsupp : ∀ Q : Place k K, (Q.ord (f : K) ≠ 0 ∨ Q.ord (g : K) ≠ 0) → Q = O ∨ Q ∈ S)
    {fP : Place k K → Kˣ}
    (hfP : ∀ P ∈ S,
      Divisor.principal hK (fP P) = C • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint O))
    {c : Place k K → kˣ}
    (hc : ∀ P ∈ S,
      P.tameValue f g = Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) (c P))
    {Q : Place k K} (hQ : Q ≠ O) :
    tame Q (blochCorrection C f g S fP c) = 1 := by
  rw [tame_blochCorrection]
  -- `f_P` has order zero at `Q` unless `Q = P`
  have hord : ∀ P ∈ S, P ≠ Q → Q.ord (fP P : K) = 0 := fun P hP hPQ ↦ by
    rw [ord_eq_of_principal_eq hK (hfP P hP), WeilDivisor.coeff_ofPoint_of_ne hPQ.symm,
      WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, mul_zero]
  by_cases hQS : Q ∈ S
  · -- at `Q ∈ S` only the term `{f_Q, c_Q}` contributes, with value `c_Q ^ (-C)`
    have hQQ : Q.ord (fP Q : K) = C := by
      rw [ord_eq_of_principal_eq hK (hfP Q hQS), WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, mul_one]
    rw [Finset.prod_eq_single_of_mem Q hQS fun P hP hPQ ↦ by
      rw [hord P hP hPQ, neg_zero, zpow_zero], hQQ, hc Q hQS, zpow_neg, mul_inv_cancel]
  · -- outside `S ∪ {O}` every function involved is a unit at `Q`
    have hfg : Q.ord (f : K) = 0 ∧ Q.ord (g : K) = 0 := by
      by_contra h
      rcases hsupp Q (by tauto) with h' | h'
      exacts [hQ h', hQS h']
    rw [Q.tameValue_of_ord_eq_zero hfg.1 hfg.2, one_zpow, one_mul]
    refine Finset.prod_eq_one fun P hP ↦ ?_
    rw [hord P hP (ne_of_mem_of_not_mem hP hQS), neg_zero, zpow_zero]

/-- **The tame value of Bloch's correction at `O`.** If `O ∉ S` and each `f_P`, `P ∈ S`, has
divisor `C(P) − C(O)`, then `C {f, g} + ∑_{P ∈ S} {f_P, c_P}` has tame value
`(tameValue O f g · ∏_{P ∈ S} c_P) ^ C` at `O`. -/
theorem tame_blochCorrection_base (hK : IsFunctionField k K) {C : ℤ} (f g : Kˣ)
    {O : Place k K} {S : Finset (Place k K)} (hO : O ∉ S) {fP : Place k K → Kˣ}
    (hfP : ∀ P ∈ S,
      Divisor.principal hK (fP P) = C • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint O))
    (c : Place k K → kˣ) :
    tame O (blochCorrection C f g S fP c) =
      (O.tameValue f g *
        ∏ P ∈ S, Units.map (algebraMap k O.ResidueField : k →* O.ResidueField) (c P)) ^ C := by
  rw [tame_blochCorrection, mul_zpow, ← Finset.prod_zpow]
  congr 1
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  -- `f_P` has a pole of order `C` at `O`
  rw [ord_eq_of_principal_eq hK (hfP P hP),
    WeilDivisor.coeff_ofPoint_of_ne (ne_of_mem_of_not_mem hP hO).symm,
    WeilDivisor.coeff_ofPoint_self]
  simp

/-- **Bloch's correction is unramified exactly when its tame value at `O` is one**:
under the hypotheses of `TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne` and `O ∉ S`,
`C {f, g} + ∑_{P ∈ S} {f_P, c_P}` has tame value one at every place if and only if
`(tameValue O f g · ∏_{P ∈ S} c_P) ^ C = 1`. -/
theorem forall_tame_blochCorrection_eq_one_iff (hK : IsFunctionField k K) {C : ℤ} {f g : Kˣ}
    {O : Place k K} {S : Finset (Place k K)}
    (hsupp : ∀ Q : Place k K, (Q.ord (f : K) ≠ 0 ∨ Q.ord (g : K) ≠ 0) → Q = O ∨ Q ∈ S)
    (hO : O ∉ S) {fP : Place k K → Kˣ}
    (hfP : ∀ P ∈ S,
      Divisor.principal hK (fP P) = C • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint O))
    {c : Place k K → kˣ}
    (hc : ∀ P ∈ S,
      P.tameValue f g = Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) (c P)) :
    (∀ Q : Place k K, tame Q (blochCorrection C f g S fP c) = 1) ↔
      (O.tameValue f g *
        ∏ P ∈ S, Units.map (algebraMap k O.ResidueField : k →* O.ResidueField) (c P)) ^ C = 1 := by
  rw [← tame_blochCorrection_base hK f g hO hfP c]
  refine ⟨fun h ↦ h O, fun h Q ↦ ?_⟩
  rcases eq_or_ne Q O with rfl | hQ
  exacts [h, tame_blochCorrection_eq_one_of_ne hK hsupp hfP hc hQ]

end TauCeti.SymbolCandidate
