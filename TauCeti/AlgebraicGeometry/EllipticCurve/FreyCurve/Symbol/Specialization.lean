/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Symbol.Certificate
public import TauCeti.FieldTheory.FunctionField.Place.MilnorK
-- Proof-only: `{-1, 5} ≠ 0` is read off from the `5`-adic valuation.
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The symbol `{v, w} + {-1, h}` is not a constant

On the elliptic curve `E_u : y² = x (x + 1) (x + u²)`, the class in `K₂ᴹ` of the function field of
the candidate `α = {v, w} + {-1, h}` (`TauCeti.FreySymbol.candidate`) does not come from the
Milnor K-theory of the base field `F`, as soon as `{-1, 1 + u} ≠ 0` in `K₂ᴹ(F)`. The
specializations `λ` of Milnor K-theory at the rational places `(0, 0)` and `(-u², 0)` agree on
constants, but `w = h = 1` at `(0, 0)` gives `λ(α) = 0` there, while `w = 1` and `h = 1 + u` at
`(-u², 0)` give `λ(α) = {-1, 1 + u}`. For `u = 4` over `ℚ`, on `y² = x (x + 1) (x + 16)`, the symbol
`{-1, 5}` is nonzero since its tame symbol at `5` is `-1`.

## Main results

* `TauCeti.FreySymbol.milnorSpecialization_pointZero_toK2_candidate`,
  `TauCeti.FreySymbol.milnorSpecialization_pointNegSq_toK2_candidate`: the two specializations.
* `TauCeti.FreySymbol.toK2_candidate_notMem_range`: the class of the candidate is not a constant
  when `{-1, 1 + u} ≠ 0`.
* `TauCeti.FreySymbol.toK2_candidate_four_notMem_range`: the case `u = 4` over `ℚ`.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Section 10 after Remark 10.3, and Table 10.4, p. 31.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.3.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.AlgebraicGeometry TauCeti.MilnorK

namespace TauCeti.FreySymbol

variable {F : Type*} [Field F] (u : F)

/-- The class of the candidate is `{v, w} + {-1, h}`. -/
theorem coe_toK2_candidate :
    (SymbolCandidate.toK2 (candidate u) : MilnorK (curve u).FunctionField) =
    ofUnit (freyV u) * ofUnit (freyW u) + ofUnit (-1) * ofUnit (freyH u) := by
  rw [candidate_def, map_add, Submodule.coe_add, SymbolCandidate.coe_toK2_single,
    SymbolCandidate.coe_toK2_single, one_zsmul, one_zsmul]

variable [(curve u).IsElliptic]

/-- **The specialization at a point `(a, 0)` other than `(-1, 0)`**: there `w` takes the value
`1`, so `{v, w}` specializes to zero, and `h` takes the value `u (a + 1) / (a + u)`. -/
private theorem milnorSpecialization_toK2_candidate {a : F} (hab : (curve u).Nonsingular a 0)
    {c : Fˣ} (hc : (c : F) = u * (a + 1) / (a + u))
    {P : Place F (curve u).FunctionField}
    (hP : P = ((curve u).pointEquivDegreeOnePlace (.some a 0 hab)).val)
    {t : (curve u).FunctionFieldˣ} (ht : P.ord (t : (curve u).FunctionField) = 1) :
    P.milnorSpecialization ht (SymbolCandidate.toK2 (candidate u)) =
      MilnorK.map (algebraMap F P.ResidueField) (ofUnit (-1) * ofUnit c) := by
  obtain ⟨ha, ha'⟩ := div_ne_zero_iff.1 (hc ▸ c.ne_zero)
  replace ha := right_ne_zero_of_mul ha
  have hw :
      P.valuation ((freyW u : (curve u).FunctionField) - algebraMap F _ ((1 : Fˣ) : F)) < 1 := by
    rw [hP]
    simpa using valuation_freyW_sub_one_lt_one u hab (mt eq_neg_iff_add_eq_zero.1 ha)
  have hh : P.valuation ((freyH u : (curve u).FunctionField) - algebraMap F _ (c : F)) < 1 := by
    rw [hP, hc, ← add_zero (u * (a + 1))]
    exact valuation_freyH_sub_lt_one u hab ha'
  have hw₀ := P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one 1 hw
  have hh₀ := P.ord_eq_zero_of_valuation_sub_algebraMap_lt_one c hh
  rw [coe_toK2_candidate, map_add, map_mul, map_mul,
    P.milnorSpecialization_ofUnit ht hw₀, P.milnorSpecialization_ofUnit ht hh₀,
    P.milnorSpecialization_ofUnit ht (f := -1) (by simp [Place.ord_neg]),
    (P.residueUnit_eq_map_algebraMap_iff hw₀ 1).2 hw,
    (P.residueUnit_eq_map_algebraMap_iff hh₀ c).2 hh, Place.residueUnit_neg_one]
  simp

/-- **The candidate specializes to zero at `(0, 0)`**, where `w` and `h` both take the value `1`. -/
@[simp]
theorem milnorSpecialization_pointZero_toK2_candidate {t : (curve u).FunctionFieldˣ}
    (ht : ((curve u).pointEquivDegreeOnePlace (pointZero u)).val.ord
      (t : (curve u).FunctionField) = 1) :
    ((curve u).pointEquivDegreeOnePlace (pointZero u)).val.milnorSpecialization ht
        (SymbolCandidate.toK2 (candidate u)) = 0 := by
  obtain ⟨-, h0, -⟩ := (isElliptic_curve_iff u).1 ‹_›
  rw [milnorSpecialization_toK2_candidate u (nonsingular_of_sq_eq u (a := 0) (by ring))
    (c := 1) (by simp [h0]) (by rw [pointZero_eq_some]) ht]
  simp

/-- **The candidate specializes to `{-1, 1 + u}` at `(-u², 0)`**, where `w` takes the value `1`
and `h` the value `1 + u`. -/
theorem milnorSpecialization_pointNegSq_toK2_candidate {t : (curve u).FunctionFieldˣ}
    (ht : ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val.ord
      (t : (curve u).FunctionField) = 1) {c : Fˣ} (hc : (c : F) = 1 + u) :
    ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val.milnorSpecialization ht
        (SymbolCandidate.toK2 (candidate u)) =
      MilnorK.map (algebraMap F _) (ofUnit (-1) * ofUnit c) := by
  have hu := (isElliptic_curve_iff u).1 ‹_›
  have hu' : -u ^ 2 + u ≠ 0 := by grind
  exact milnorSpecialization_toK2_candidate u (nonsingular_of_sq_eq u (a := -u ^ 2) (by ring))
    (by rw [hc, eq_div_iff hu']; ring) (by rw [pointNegSq_eq_some]) ht

omit [(curve u).IsElliptic] in
/-- **The candidate is not a constant**: if `{-1, 1 + u} ≠ 0` in `K₂ᴹ(F)`, the class of
`{v, w} + {-1, h}` does not come from `K_*ᴹ(F)`. The curve is then elliptic, since `1 + u ≠ 0`
and `{-1, 1 + u}` is zero in characteristic `2` and for `u = 0` and `u = 1`. -/
theorem toK2_candidate_notMem_range {c : Fˣ} (hc : (c : F) = 1 + u)
    (h : (ofUnit (-1) * ofUnit c : MilnorK F) ≠ 0) :
    (SymbolCandidate.toK2 (candidate u) : MilnorK (curve u).FunctionField) ∉
      Set.range (MilnorK.map (algebraMap F (curve u).FunctionField)) := by
  have : (curve u).IsElliptic := by
    refine (isElliptic_curve_iff u).2 ⟨fun h2 ↦ h ?_, ?_, ?_, ?_⟩
    · have h1 : (-1 : F) = 1 := neg_eq_of_add_eq_zero_left (one_add_one_eq_two.trans h2)
      rw [show (-1 : Fˣ) = 1 from Units.ext h1, ofUnit_one, zero_mul]
    · rintro rfl
      exact h (by rw [show c = 1 from Units.ext (by simpa using hc), ofUnit_one, mul_zero])
    · rintro rfl
      exact h (ofUnit_mul_ofUnit_of_add_eq_one (by rw [hc]; simp))
    · rintro rfl
      simp at hc
  -- the specializations at `(0, 0)` and `(-u², 0)` agree on constants, but not on the candidate
  rintro ⟨x, hx⟩
  obtain ⟨t₀, ht₀0, ht₀⟩ :=
    ((curve u).pointEquivDegreeOnePlace (pointZero u)).val.exists_ne_zero_ord_eq 1
  obtain ⟨t₁, ht₁0, ht₁⟩ :=
    ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val.exists_ne_zero_ord_eq 1
  have h₀ := milnorSpecialization_pointZero_toK2_candidate u (t := .mk0 t₀ ht₀0) ht₀
  rw [← hx, Place.milnorSpecialization_map_algebraMap _ ht₀,
    ← map_zero (MilnorK.map (algebraMap F _))] at h₀
  have h₁ := milnorSpecialization_pointNegSq_toK2_candidate u (t := .mk0 t₁ ht₁0) ht₁ hc
  rw [← hx, Place.milnorSpecialization_map_algebraMap _ ht₁,
    Place.milnorK_map_algebraMap_injective _
      ((curve u).pointEquivDegreeOnePlace _).prop h₀] at h₁
  exact h (Place.milnorK_map_algebraMap_injective _
    ((curve u).pointEquivDegreeOnePlace _).prop h₁).symm

/-! ### The curve `y² = x (x + 1) (x + 16)` over `ℚ` -/

/-- **On `y² = x (x + 1) (x + 16)` over `ℚ` the candidate is not a constant**: its
class does not come from `K_*ᴹ(ℚ)`. -/
theorem toK2_candidate_four_notMem_range :
    (SymbolCandidate.toK2 (candidate (4 : ℚ)) : MilnorK (curve (4 : ℚ)).FunctionField) ∉
      Set.range (MilnorK.map (algebraMap ℚ (curve (4 : ℚ)).FunctionField)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : (Rat.padicValuation 5).ord (Units.mk0 (5 : ℚ) (by norm_num) : ℚ) = 1 := by
    have := Rat.padicValuation_self 5
    rw [Nat.cast_ofNat] at this
    rw [Units.val_mk0, Valuation.ord_def, this, WithZero.log_exp, neg_neg]
  have h2 : Rat.padicValuation 5 2 = 1 := by
    rw [← Int.cast_two, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    norm_num
  exact toK2_candidate_notMem_range 4 (c := Units.mk0 5 (by norm_num)) (by norm_num)
    ((Rat.padicValuation 5).ofUnit_neg_one_mul_ofUnit_ne_zero h2 (by rw [h5]; exact odd_one))

end TauCeti.FreySymbol
