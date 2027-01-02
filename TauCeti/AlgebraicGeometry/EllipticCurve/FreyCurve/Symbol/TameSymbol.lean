/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Symbol.Certificate
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.MilnorK
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder
import TauCeti.RingTheory.DiscreteValuationRing.Domination
import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import TauCeti.RingTheory.Valuation.UnitGroup
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Tame symbols of `{v, w} + {-1, h}` at discrete valuation rings

Let `E_u` be the curve `y² = x (x + 1) (x + u²)` over a field `F`, with the functions `v`, `w` and
`h` (`TauCeti.FreySymbol.freyV`, `TauCeti.FreySymbol.freyW`, `TauCeti.FreySymbol.freyH`) and the
symbol candidate `α = {v, w} + {-1, h}` (`TauCeti.FreySymbol.candidate`). If `E_u` is elliptic, all
tame values of `α` at the places of the function field, which are trivial on `F`, are one
(`TauCeti.FreySymbol.tame_candidate_eq_one`). This file is about the discrete valuation rings of the
function field, or of any field containing it, which need not contain `F`, such as the local rings
of a model of `E_u` over a Dedekind domain at the generic points of its closed fibres. What happens
there is governed by the constant `4 u`, through the relation

`(v² - 1) (w² - 1) = -4 u v w`.

* If `4 u` is integral, the tame symbol of `2 α` is trivial. Indeed if `v`, say, is not a unit,
  the relation forces `w² ≡ 1`, and the tame symbol of `{v, w}` is a power of the residue of `w`.
* If `4 u` is not integral and no power `w ^ n` with `n ≠ 0` has residue one, the tame symbol of `α`
  has infinite order. Indeed `v` is then not a unit, and the tame symbol of `{v, w}` is a nonzero
  power of the residue of `w`.

For every prime `p` of a Dedekind domain with fraction field `F` at which `4 u` is not integral
there is a discrete valuation ring of the second kind over `p`, because `w` is transcendental
over `F`.

## Main results

* `TauCeti.FreySymbol.freyV_sq_sub_one_mul_freyW_sq_sub_one`: the relation.
* `TauCeti.FreySymbol.transcendental_freyW`: `w` is transcendental over `F`.
* `TauCeti.FreySymbol.two_nsmul_tameHom_degreeMap_toK2_candidate_eq_zero`: the tame symbol of
  `2 α` is trivial where `4 u` is integral.
* `TauCeti.FreySymbol.not_isOfFinAddOrder_tameHom_degreeMap_toK2_candidate`: the tame symbol of `α`
  has infinite order where `4 u` is not integral and `w` has residue of infinite order.
* `TauCeti.FreySymbol.exists_not_isOfFinAddOrder_tameHom_toK2_candidate`: such a discrete valuation
  ring exists over every prime at which `4 u` is not integral.
* `TauCeti.FreySymbol.exists_not_isOfFinAddOrder_tameHom_toK2_candidate_one_third`: for `u = 1 / 3`,
  a discrete valuation ring over the prime `3` at which the tame symbol of `α` has infinite order.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Proposition 10.2(2) and its proof, pp. 29–31.
-/

public section

open IsDedekindDomain Polynomial TauCeti.AlgebraicGeometry TauCeti.MilnorK TauCeti.SymbolCandidate
open WeierstrassCurve WeierstrassCurve.Affine WithZero

namespace TauCeti.FreySymbol

/-! ### Two units with `(x² - 1) (y² - 1) = c x y` -/

section Relation

variable {L : Type*} [Field L] (ν : Valuation L ℤᵐ⁰) {x y : Lˣ} {c : L}

/-- Let `(x² - 1) (y² - 1) = c x y` with `c` integral. If `x` has positive order, then `y` is a unit
with `y² ≡ 1`, so the tame symbol of `x` and `y` squares to one. -/
private theorem tameSymbol_sq_eq_one_of_lt_one
    (h : ((x : L) ^ 2 - 1) * ((y : L) ^ 2 - 1) = c * x * y) (hc : ν c ≤ 1)
    (hx : ν x < 1) : ν.tameSymbol x y ^ 2 = 1 := by
  have hsq {z : L} (hz : ν z < 1) : ν (z ^ 2 - 1) = 1 := by
    rw [ν.map_sub_swap]
    exact ν.map_one_sub_of_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le hz two_ne_zero)
  -- `ν (y² - 1) = ν c * ν x * ν y < ν y`, which leaves only `ν y = 1`
  have hlt : ν ((y : L) ^ 2 - 1) < ν y := by
    rw [← one_mul (ν (_ - _)), ← hsq hx, ← map_mul, h, map_mul, map_mul]
    exact mul_lt_of_lt_one_left (ν.pos_iff.2 y.ne_zero) ((mul_le_of_le_one_left' hc).trans_lt hx)
  have hy : ν (y : L) = 1 := by
    refine le_antisymm (le_of_not_gt fun hy ↦ ?_) (le_of_not_gt fun hy ↦ ?_)
    · rw [ν.map_sub_eq_of_lt_left (by simpa using one_lt_pow₀ hy two_ne_zero), map_pow] at hlt
      exact hlt.not_ge (le_self_pow₀ hy.le two_ne_zero)
    · exact hy.not_gt (hsq hy ▸ hlt)
  let y' : ν.valuationSubring.unitGroup := ⟨y, (Valuation.mem_unitGroup_iff _ ν _).2 hy⟩
  have hres : ν.valuationSubring.unitGroupToResidueFieldUnits y' ^ 2 = 1 := by
    rw [← map_pow, ValuationSubring.unitGroupToResidueFieldUnits_eq_one_iff,
      ← ν.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
    simpa [y', hy] using hlt
  rw [ν.tameSymbol_coe_right x y', ← zpow_natCast, zpow_comm, zpow_natCast, hres, one_zpow]

/-- If `(x² - 1) (y² - 1) = c x y` with `c` integral, the tame symbol of `x` and `y` squares to
one. -/
private theorem tameSymbol_sq_eq_one (h : ((x : L) ^ 2 - 1) * ((y : L) ^ 2 - 1) = c * x * y)
    (hc : ν c ≤ 1) : ν.tameSymbol x y ^ 2 = 1 := by
  -- The relation is symmetric in `x` and `y`, and for `x⁻¹` it holds with `-c`.
  have key {x y : Lˣ} (h : ((x : L) ^ 2 - 1) * ((y : L) ^ 2 - 1) = c * x * y) (hx : ν x ≠ 1) :
      ν.tameSymbol x y ^ 2 = 1 := by
    rcases hx.lt_or_gt with hx | hx
    · exact tameSymbol_sq_eq_one_of_lt_one ν h hc hx
    · rw [← inv_inj, ← inv_pow, ← ν.tameSymbol_inv_left, inv_one]
      refine tameSymbol_sq_eq_one_of_lt_one ν (c := -c) ?_ (by rwa [ν.map_neg])
        (by simpa using inv_lt_one_of_one_lt₀ hx)
      have := x.ne_zero
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination -h
  by_cases hx : ν (x : L) = 1
  · by_cases hy : ν (y : L) = 1
    · rw [ν.tameSymbol_of_ord_eq_zero (by simp [Valuation.ord_def, hx])
        (by simp [Valuation.ord_def, hy]), one_pow]
    · rw [ν.tameSymbol_swap y x, inv_pow, key (by linear_combination h) hy, inv_one]
  · exact key h hx

/-- If `(x² - 1) (y² - 1) = c x y` with `c` not integral, and `y` is a unit whose residue has
infinite order, then the tame symbol of `x` and `y` has infinite order. -/
private theorem not_isOfFinOrder_tameSymbol
    (h : ((x : L) ^ 2 - 1) * ((y : L) ^ 2 - 1) = c * x * y) (hc : 1 < ν c) (hy : ν (y : L) = 1)
    (hy' : ∀ n : ℕ, n ≠ 0 → ν ((y : L) ^ n - 1) = 1) : ¬ IsOfFinOrder (ν.tameSymbol x y) := by
  let y' : ν.valuationSubring.unitGroup := ⟨y, (Valuation.mem_unitGroup_iff _ ν _).2 hy⟩
  have hx : ν.ord (x : L) ≠ 0 := fun hx ↦ by
    replace hx := (Valuation.mem_unitGroup_iff _ ν _).1 ((ν.mem_unitGroup_iff_ord_eq_zero x).2 hx)
    have h1 := congrArg ν h
    rw [map_mul, hy' 2 two_ne_zero, mul_one, map_mul, map_mul, hx, hy, mul_one, mul_one] at h1
    exact hc.not_ge (h1 ▸ (ν.map_sub _ _).trans (by simp [hx]))
  rw [ν.tameSymbol_coe_right x y', isOfFinOrder_zpow_iff, neg_eq_zero, or_iff_left hx,
    isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h1⟩
  rw [← map_pow, ValuationSubring.unitGroupToResidueFieldUnits_eq_one_iff,
    ← ν.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one] at h1
  exact h1.ne (by simpa using hy' n hn.ne')

end Relation

/-! ### The functions `v` and `w` -/

variable {F : Type*} [Field F] (u : F)

/-- **The relation `(v² - 1) (w² - 1) = -4 u v w`** between the functions `v` and `w` on
`y² = x (x + 1) (x + u²)`. -/
theorem freyV_sq_sub_one_mul_freyW_sq_sub_one :
    ((freyV u : (curve u).FunctionField) ^ 2 - 1) * ((freyW u : (curve u).FunctionField) ^ 2 - 1) =
      algebraMap F _ (-(4 * u)) * freyV u * freyW u := by
  have hy := genericY_ne_zero (curve u)
  have hd := (div_ne_zero_iff.1 (coe_freyW u ▸ (freyW u).ne_zero)).2
  have h := genericY_sq_curve u
  rw [coe_freyW, coe_freyV]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  field_simp
  grind

/-- **The function `w` is transcendental over the base field**: it takes the value `-1` at the
origin without being constant. In characteristic two, and for `u = 0`, it is the constant `-1`. -/
theorem transcendental_freyW (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) :
    Transcendental F (freyW u : (curve u).FunctionField) := by
  have hc : Transcendental F ((freyW u : (curve u).FunctionField) + 1) := fun h ↦ by
    refine (valuation_infinity_freyW_add_one_lt_one u).ne
      ((Place.infinity (curve u)).valuation_eq_one_of_isAlgebraic h ?_)
    have hd := (div_ne_zero_iff.1 (coe_freyW u ▸ (freyW u).ne_zero)).2
    have hx : (curve u).genericX + 1 ≠ 0 := by
      simpa using genericX_add_algebraMap_ne_zero (curve u) 1
    rw [coe_freyW, div_add_one hd, sub_add_add_cancel, ← two_mul, ← map_ofNat (algebraMap F _) 2]
    exact div_ne_zero (mul_ne_zero (by simpa using h2) (mul_ne_zero (by simpa using hu) hx)) hd
  exact fun h ↦ hc (h.add isAlgebraic_one)

/-! ### The tame symbols of the candidate -/

section DVR

variable {L : Type*} [Field L] (φ : (curve u).FunctionField →+* L)

/-- The tame symbol of the class of `{v, w} + {-1, h}` is that of `{v, w}` times `(-1) ^ ord h`. -/
theorem tameSymbolHom_degreeMap_toK2_candidate (ν : Valuation L ℤᵐ⁰) :
    ν.tameSymbolHom (degreeTwoEquiv L (degreeMap φ 2 (toK2 (candidate u)))) =
      .ofMul (ν.tameSymbol (Units.map φ (freyV u)) (Units.map φ (freyW u)) *
        (-1) ^ ν.ord (φ (freyH u))) := by
  simp [candidate_def, Valuation.tameSymbol_neg_one_left]

variable {u} (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra V L]
  [IsFractionRing V L]

/-- The relation between `v` and `w` in an extension of the function field. -/
private theorem map_relation :
    (((Units.map φ (freyV u) : Lˣ) : L) ^ 2 - 1) * (((Units.map φ (freyW u) : Lˣ) : L) ^ 2 - 1) =
      -φ (algebraMap F _ (4 * u)) * (Units.map φ (freyV u) : Lˣ) *
        (Units.map φ (freyW u) : Lˣ) := by
  simpa using congrArg φ (freyV_sq_sub_one_mul_freyW_sq_sub_one u)

/-- **Twice the candidate has trivial tame symbol where `4 u` is integral**: at every discrete
valuation ring `V` whose fraction field contains the function field of `y² = x (x + 1) (x + u²)`,
with `4 u` in `V`. -/
theorem two_nsmul_tameHom_degreeMap_toK2_candidate_eq_zero
    (h : φ (algebraMap F _ (4 * u)) ∈ (algebraMap V L).range) :
    2 • IsDiscreteValuationRing.tameHom V L (degreeMap φ 2 (toK2 (candidate u))) = 0 := by
  obtain ⟨a, ha⟩ := h
  rw [← map_nsmul, IsDiscreteValuationRing.tameHom_eq_zero_iff_tameSymbolHom, map_nsmul, map_nsmul,
    tameSymbolHom_degreeMap_toK2_candidate, ← ofMul_pow, ofMul_eq_zero, mul_pow,
    tameSymbol_sq_eq_one _ (map_relation φ)
      (by rw [Valuation.map_neg, ← ha]; exact HeightOneSpectrum.valuation_le_one _ a),
    one_mul, ← zpow_natCast, zpow_comm]
  simp

/-- **The candidate has a tame symbol of infinite order where `4 u` is not integral**, at every
discrete valuation ring `V` whose fraction field contains the function field of
`y² = x (x + 1) (x + u²)` and in which `w` is a unit with residue of infinite order. -/
theorem not_isOfFinAddOrder_tameHom_degreeMap_toK2_candidate
    (h : φ (algebraMap F _ (4 * u)) ∉ (algebraMap V L).range)
    (hw : (IsDiscreteValuationRing.maximalIdeal V).valuation L (φ (freyW u)) = 1)
    (hw' : ∀ n : ℕ, n ≠ 0 →
      (IsDiscreteValuationRing.maximalIdeal V).valuation L (φ (freyW u) ^ n - 1) = 1) :
    ¬ IsOfFinAddOrder
      (IsDiscreteValuationRing.tameHom V L (degreeMap φ 2 (toK2 (candidate u)))) := by
  rw [IsDiscreteValuationRing.isOfFinAddOrder_tameHom_iff, tameSymbolHom_degreeMap_toK2_candidate,
    isOfFinAddOrder_ofMul_iff]
  let ν := (IsDiscreteValuationRing.maximalIdeal V).valuation L
  have hneg : IsOfFinOrder (-1 : (IsLocalRing.ResidueField ν.valuationSubring)ˣ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩
  refine fun hfin ↦ not_isOfFinOrder_tameSymbol ν (map_relation φ) ?_ hw hw' ?_
  · rw [Valuation.map_neg, ← not_le]
    exact fun h' ↦ h (IsDiscreteValuationRing.exists_lift_of_le_one h')
  · rw [← mul_inv_cancel_right (ν.tameSymbol _ _) ((-1) ^ ν.ord (φ (freyH u)))]
    exact hfin.mul hneg.zpow.inv

end DVR

/-- **A tame symbol of infinite order over every prime at which `4 u` is not integral.** Let `p` be
a nonzero prime of a Dedekind domain `O` with fraction field `F` at which `4 u` is not integral. The
function field of `y² = x (x + 1) (x + u²)` has a discrete valuation ring `V` whose intersection
with `F` is the local ring of `O` at `p`, such that the tame symbol at `V` of the candidate
`{v, w} + {-1, h}` has infinite order. -/
theorem exists_not_isOfFinAddOrder_tameHom_toK2_candidate {u : F} {O : Type*} [CommRing O]
    [IsDedekindDomain O] [Algebra O F] [IsFractionRing O F] {p : HeightOneSpectrum O}
    (hp : 1 < p.valuation F (4 * u)) :
    ∃ (V : ValuationSubring (curve u).FunctionField) (_ : IsDiscreteValuationRing V),
      V.comap (algebraMap F _) = (p.valuation F).valuationSubring ∧
        ¬ IsOfFinAddOrder
          (IsDiscreteValuationRing.tameHom V (curve u).FunctionField (toK2 (candidate u))) := by
  have h4 : 4 * u ≠ 0 := (p.valuation F).ne_zero_iff.1 (zero_lt_one.trans hp).ne'
  have h2 : (2 : F) ≠ 0 := fun h ↦ h4 (by linear_combination 2 * u * h)
  have : Algebra.EssFiniteType O F := .of_isLocalization _ (nonZeroDivisors O)
  have : Algebra.EssFiniteType O (curve u).FunctionField := .comp O F _
  have ht : Transcendental O (freyW u : (curve u).FunctionField) :=
    (transcendental_freyW u h2 (right_ne_zero_of_mul h4)).restrictScalars
      (IsFractionRing.injective O F)
  obtain ⟨V, hV, hV', hf⟩ :=
    exists_isCenteredAt_isDiscreteValuationRing_forall_valuation_aeval_eq_one_iff ht p.ne_bot
  have hVp : V.comap (algebraMap F _) = (p.valuation F).valuationSubring :=
    hV.comap.eq p.isCenteredAt_valuationSubring
  have hv (z : (curve u).FunctionField) :
      (IsDiscreteValuationRing.maximalIdeal V).valuation _ z = 1 ↔ V.valuation z = 1 :=
    (_root_.IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv V).eq_one_iff_eq_one
  have hmonic {f : O[X]} (h : f.Monic) :
      V.valuation (aeval (freyW u : (curve u).FunctionField) f) = 1 :=
    (hf f).2 fun hfp ↦ p.isPrime.one_notMem (h.coeff_natDegree ▸ Ideal.mem_map_C_iff.1 hfp _)
  refine ⟨V, hV', hVp, ?_⟩
  have key := not_isOfFinAddOrder_tameHom_degreeMap_toK2_candidate (RingHom.id _) V (u := u) ?_
    ((hv _).2 ?_) fun n hn ↦ (hv _).2 ?_
  · simpa using key
  · rintro ⟨a, ha⟩
    have : 4 * u ∈ V.comap (algebraMap F _) := by
      rw [ValuationSubring.mem_comap]; exact ha ▸ a.property
    rw [hVp, Valuation.mem_valuationSubring_iff] at this
    exact hp.not_ge this
  · simpa using hmonic monic_X
  · simpa using hmonic (monic_X_pow_sub_C 1 hn)

/-- **The bad fibre for `u = 1 / 3`**: the function field of `y² = x (x + 1) (x + 1 / 9)` has a
discrete valuation ring over the localization of `ℤ` at `3` at which the tame symbol of `α` has
infinite order, so that the tame symbol of `m α` is nontrivial for all `m ≠ 0`. -/
theorem exists_not_isOfFinAddOrder_tameHom_toK2_candidate_one_third {p : HeightOneSpectrum ℤ}
    (hp : 3 ∈ p.asIdeal) :
    ∃ (V : ValuationSubring (curve (1 / 3 : ℚ)).FunctionField) (_ : IsDiscreteValuationRing V),
      V.comap (algebraMap ℚ _) = (p.valuation ℚ).valuationSubring ∧
        ¬ IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V (curve (1 / 3 : ℚ)).FunctionField
          (toK2 (candidate (1 / 3 : ℚ)))) := by
  refine exists_not_isOfFinAddOrder_tameHom_toK2_candidate ?_
  have h3 : p.valuation ℚ 3 < 1 := by simpa using (p.valuation_lt_one_iff_mem (K := ℚ) 3).2 hp
  have h4 : p.valuation ℚ 4 = 1 := by
    rw [show (4 : ℚ) = 1 + 3 by norm_num]
    exact (p.valuation ℚ).map_one_add_of_lt h3
  rw [mul_one_div, map_div₀, h4, one_div]
  exact (one_lt_inv₀ ((p.valuation ℚ).pos_iff.2 three_ne_zero)).2 h3

end TauCeti.FreySymbol
