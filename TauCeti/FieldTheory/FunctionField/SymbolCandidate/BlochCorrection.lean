/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic
import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Reciprocity

/-!
# Bloch's correction of a symbol

Let `K / k` be a function field of one variable, `O` a place of `K` and `(P_i)_{i ∈ S}` a finite
family of distinct places. Let `f, g ∈ Kˣ` have zeros and poles only at `O` and at the places
`P_i`, and suppose that at each `P_i` the tame value of `{f, g}` is a constant `c_i ∈ kˣ`. For an
integer `C`, let `f_i` be a function with divisor `C(P_i) − C(O)` for each `i ∈ S`. **Bloch's
correction** of `C {f, g}` is the symbol candidate

`C {f, g} + ∑_{i ∈ S} {f_i, c_i}`

(`TauCeti.SymbolCandidate.blochCorrection`). At a place `P_i ≠ O` the correction term `{f_i, c_i}`
has tame value `c_i ^ (−C)`, which cancels the tame value `c_i ^ C` of `C {f, g}`; at any other
place different from `O` every function involved is a unit. So the correction has tame value one
at every place other than `O`. If `O` has degree one, Weil reciprocity
(`TauCeti.SymbolCandidate.tame_eq_one_of_forall_ne`) forces tame value one at `O` as well, and
the correction has tame value one everywhere. For `O` of any degree and different from the `P_i`,
the tame value at `O` is `(tameValue O f g · ∏_{i ∈ S} c_i) ^ C`.

On an elliptic curve `E` with origin `O`, a finite group `T` of rational points annihilated by
`C` gives such functions `f_P` for the nonzero `P ∈ T`, since `C(P) − C(O)` is principal when
`C • P = 0`. This is how Bloch's elements of `K₂` of an elliptic curve are constructed from
torsion points (Bloch; Young, Lemma 3.1); see
`WeierstrassCurve.Affine.tame_blochCorrection_eq_one`.

## Main definitions

* `TauCeti.SymbolCandidate.blochCorrection C f g S z c`: the candidate
  `C {f, g} + ∑_{i ∈ S} {z_i, c_i}`.

## Main results

* `TauCeti.SymbolCandidate.tame_blochCorrection`: the tame value of the correction at any place
  `Q`, `tameValue Q f g ^ C · ∏_{i ∈ S} c_i ^ (−ord_Q f_i)`.
* `TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne`: the correction has tame value one
  at every place other than `O`.
* `TauCeti.SymbolCandidate.tame_blochCorrection_eq_one`: if `O` has degree one, the correction has
  tame value one at every place.
* `TauCeti.SymbolCandidate.tame_blochCorrection_base`: if `P_i ≠ O` for every `i ∈ S`, its tame
  value at `O` is `(tameValue O f g · ∏_{i ∈ S} c_i) ^ C`.
* `TauCeti.SymbolCandidate.forall_tame_blochCorrection_eq_one_iff`: if `P_i ≠ O` for every `i ∈ S`,
  the correction has tame value one at every place exactly when
  `(tameValue O f g · ∏_{i ∈ S} c_i) ^ C = 1`.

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

variable {ι k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Bloch's correction** `C {f, g} + ∑_{i ∈ S} {z_i, c_i}` of the symbol `C {f, g}` along a
finite set `S` of indices, by functions `z_i ∈ Kˣ` and constants `c_i ∈ kˣ`. Let `O` be a place and
let `P_i`, `i ∈ S`, be distinct places such that all zeros and poles of `f` and `g` lie among `O`
and the `P_i`. When `z_i` has divisor `C(P_i) − C(O)` and `c_i` is the tame value of `{f, g}` at
`P_i`, for each `i ∈ S`, the correction has tame value one at every place other than `O`
(`TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne`), and at `O` too if `O` has degree one
(`TauCeti.SymbolCandidate.tame_blochCorrection_eq_one`). -/
noncomputable def blochCorrection (C : ℤ) (f g : Kˣ) (S : Finset ι) (z : ι → Kˣ) (c : ι → kˣ) :
    SymbolCandidate K :=
  C • Finsupp.single (f, g) 1 +
    ∑ i ∈ S, Finsupp.single (z i, Units.map (algebraMap k K : k →* K) (c i)) 1

theorem blochCorrection_def (C : ℤ) (f g : Kˣ) (S : Finset ι) (z : ι → Kˣ) (c : ι → kˣ) :
    blochCorrection C f g S z c = C • Finsupp.single (f, g) 1 +
      ∑ i ∈ S, Finsupp.single (z i, Units.map (algebraMap k K : k →* K) (c i)) 1 :=
  (rfl)

/-- The tame value of Bloch's correction at a place `Q` is
`tameValue Q f g ^ C · ∏_{i ∈ S} c_i ^ (−ord_Q z_i)`. -/
@[simp]
theorem tame_blochCorrection (C : ℤ) (f g : Kˣ) (S : Finset ι) (z : ι → Kˣ) (c : ι → kˣ)
    (Q : Place k K) :
    tame Q (blochCorrection C f g S z c) = Q.tameValue f g ^ C *
      ∏ i ∈ S, Units.map (algebraMap k Q.ResidueField : k →* Q.ResidueField) (c i) ^
        (-Q.ord (z i : K)) := by
  simp only [blochCorrection_def, tame_add, tame_zsmul, tame_single, zpow_one, tame_sum,
    Place.tameValue_map_algebraMap_right]

/-- The order at `Q` of a function with divisor `C(P) − C(O)`. -/
private theorem ord_eq_of_principal_eq (hK : IsFunctionField k K) {C : ℤ} {O P : Place k K}
    {z : Kˣ} (hz : Divisor.principal hK z = C • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint O))
    (Q : Place k K) :
    Q.ord (z : K) =
      C * ((WeilDivisor.ofPoint P).coeff Q - (WeilDivisor.ofPoint O).coeff Q) := by
  rw [← Divisor.coeff_principal hK, hz, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]

/-- **Bloch's correction is unramified away from `O`.** Let `P_i`, `i ∈ S`, be distinct places, let
`f, g` have zeros and poles only at `O` and at the `P_i`, let `z_i` have divisor `C(P_i) − C(O)`
and let `c_i ∈ kˣ` be the tame value of `{f, g}` at `P_i`, for each `i ∈ S`. Then
`C {f, g} + ∑_{i ∈ S} {z_i, c_i}` has tame value one at every place other than `O`. -/
theorem tame_blochCorrection_eq_one_of_ne (hK : IsFunctionField k K) {C : ℤ} {f g : Kˣ}
    {O : Place k K} {S : Finset ι} {P : ι → Place k K} (hP : Set.InjOn P S)
    (hsupp : ∀ Q : Place k K, (Q.ord (f : K) ≠ 0 ∨ Q.ord (g : K) ≠ 0) → Q = O ∨ ∃ i ∈ S, Q = P i)
    {z : ι → Kˣ}
    (hz : ∀ i ∈ S,
      Divisor.principal hK (z i) = C • (WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint O))
    {c : ι → kˣ}
    (hc : ∀ i ∈ S, (P i).tameValue f g =
      Units.map (algebraMap k (P i).ResidueField : k →* (P i).ResidueField) (c i))
    {Q : Place k K} (hQ : Q ≠ O) :
    tame Q (blochCorrection C f g S z c) = 1 := by
  rw [tame_blochCorrection]
  -- `z_i` has order zero at `Q` unless `Q = P_i`
  have hord : ∀ i ∈ S, P i ≠ Q → Q.ord (z i : K) = 0 := fun i hi hiQ ↦ by
    rw [ord_eq_of_principal_eq hK (hz i hi), WeilDivisor.coeff_ofPoint_of_ne hiQ.symm,
      WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, mul_zero]
  by_cases hQS : ∃ i ∈ S, Q = P i
  · -- at `Q = P_i` only the term `{z_i, c_i}` contributes, with value `c_i ^ (-C)`
    obtain ⟨i, hi, rfl⟩ := hQS
    have hii : (P i).ord (z i : K) = C := by
      rw [ord_eq_of_principal_eq hK (hz i hi), WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, mul_one]
    rw [Finset.prod_eq_single_of_mem i hi fun j hj hji ↦ by
      rw [hord j hj (hP.ne hj hi hji), neg_zero, zpow_zero], hii, hc i hi, zpow_neg,
      mul_inv_cancel]
  · -- at a place other than `O` and the `P_i`, every function involved is a unit
    have hfg : Q.ord (f : K) = 0 ∧ Q.ord (g : K) = 0 := by
      by_contra h
      exact (hsupp Q (by tauto)).elim hQ hQS
    rw [Q.tameValue_of_ord_eq_zero hfg.1 hfg.2, one_zpow, one_mul]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [hord i hi fun h ↦ hQS ⟨i, hi, h.symm⟩, neg_zero, zpow_zero]

/-- **Bloch's correction is unramified when `O` is rational.** Let `O` be a place of degree one and
let `P_i`, `i ∈ S`, be distinct places, let `f, g` have zeros and poles only at `O` and at the
`P_i`, let `z_i` have divisor `C(P_i) − C(O)` and let `c_i ∈ kˣ` be the tame value of `{f, g}` at
`P_i`, for each `i ∈ S`. Then `C {f, g} + ∑_{i ∈ S} {z_i, c_i}` has tame value one at every
place.

The degree hypothesis cannot be dropped. On the conic `x² + y² = -1` over `ℝ`, let `O` be the place
at infinity and `P₁`, `P₂` the places `x = 0` and `y = 0`, all of degree two, and take `C = 1`,
`f = x²`, `g = y`, `z₁ = x`, `z₂ = y`. The tame values of `{x², y}` at `P₁`, `P₂` and `O` are all
`-1`, so the correction has tame value `-1` at `O`. -/
theorem tame_blochCorrection_eq_one (hK : IsFunctionField k K) {C : ℤ} {f g : Kˣ}
    {O : Place k K} (hO : O.degree = 1) {S : Finset ι} {P : ι → Place k K} (hP : Set.InjOn P S)
    (hsupp : ∀ Q : Place k K, (Q.ord (f : K) ≠ 0 ∨ Q.ord (g : K) ≠ 0) → Q = O ∨ ∃ i ∈ S, Q = P i)
    {z : ι → Kˣ}
    (hz : ∀ i ∈ S,
      Divisor.principal hK (z i) = C • (WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint O))
    {c : ι → kˣ}
    (hc : ∀ i ∈ S, (P i).tameValue f g =
      Units.map (algebraMap k (P i).ResidueField : k →* (P i).ResidueField) (c i))
    (Q : Place k K) :
    tame Q (blochCorrection C f g S z c) = 1 := by
  have h : ∀ Q : Place k K, Q ≠ O → tame Q (blochCorrection C f g S z c) = 1 :=
    fun _ ↦ tame_blochCorrection_eq_one_of_ne hK hP hsupp hz hc
  rcases eq_or_ne Q O with rfl | hQ
  exacts [tame_eq_one_of_forall_ne hK _ hO h, h Q hQ]

/-- **The tame value of Bloch's correction at `O`.** If each `z_i`, `i ∈ S`, has divisor
`C(P_i) − C(O)` with `P_i ≠ O`, then `C {f, g} + ∑_{i ∈ S} {z_i, c_i}` has tame value
`(tameValue O f g · ∏_{i ∈ S} c_i) ^ C` at `O`. -/
theorem tame_blochCorrection_base (hK : IsFunctionField k K) {C : ℤ} (f g : Kˣ)
    {O : Place k K} {S : Finset ι} {P : ι → Place k K} (hO : ∀ i ∈ S, P i ≠ O) {z : ι → Kˣ}
    (hz : ∀ i ∈ S,
      Divisor.principal hK (z i) = C • (WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint O))
    (c : ι → kˣ) :
    tame O (blochCorrection C f g S z c) =
      (O.tameValue f g *
        ∏ i ∈ S, Units.map (algebraMap k O.ResidueField : k →* O.ResidueField) (c i)) ^ C := by
  rw [tame_blochCorrection, mul_zpow, ← Finset.prod_zpow]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  -- `z_i` has a pole of order `C` at `O`
  rw [ord_eq_of_principal_eq hK (hz i hi), WeilDivisor.coeff_ofPoint_of_ne (hO i hi).symm,
    WeilDivisor.coeff_ofPoint_self]
  simp

/-- **Bloch's correction is unramified exactly when its tame value at `O` is one**:
under the hypotheses of `TauCeti.SymbolCandidate.tame_blochCorrection_eq_one_of_ne` and `P_i ≠ O`,
`C {f, g} + ∑_{i ∈ S} {z_i, c_i}` has tame value one at every place if and only if
`(tameValue O f g · ∏_{i ∈ S} c_i) ^ C = 1`. -/
theorem forall_tame_blochCorrection_eq_one_iff (hK : IsFunctionField k K) {C : ℤ} {f g : Kˣ}
    {O : Place k K} {S : Finset ι} {P : ι → Place k K} (hP : Set.InjOn P S)
    (hsupp : ∀ Q : Place k K, (Q.ord (f : K) ≠ 0 ∨ Q.ord (g : K) ≠ 0) → Q = O ∨ ∃ i ∈ S, Q = P i)
    (hO : ∀ i ∈ S, P i ≠ O) {z : ι → Kˣ}
    (hz : ∀ i ∈ S,
      Divisor.principal hK (z i) = C • (WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint O))
    {c : ι → kˣ}
    (hc : ∀ i ∈ S, (P i).tameValue f g =
      Units.map (algebraMap k (P i).ResidueField : k →* (P i).ResidueField) (c i)) :
    (∀ Q : Place k K, tame Q (blochCorrection C f g S z c) = 1) ↔
      (O.tameValue f g *
        ∏ i ∈ S, Units.map (algebraMap k O.ResidueField : k →* O.ResidueField) (c i)) ^ C = 1 := by
  rw [← tame_blochCorrection_base hK f g hO hz c]
  refine ⟨fun h ↦ h O, fun h Q ↦ ?_⟩
  rcases eq_or_ne Q O with rfl | hQ
  exacts [h, tame_blochCorrection_eq_one_of_ne hK hP hsupp hz hc hQ]

end TauCeti.SymbolCandidate
