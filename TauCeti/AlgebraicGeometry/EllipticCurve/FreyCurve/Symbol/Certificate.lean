/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Symbol.Divisor
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Certificate
-- Proof-only: the tame value at the origin follows from the others.
import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Reciprocity

/-!
# A certificate for `{v, w} + {-1, h}` on `y² = x (x + 1) (x + u²)`

On the elliptic curve `E_u : y² = x (x + 1) (x + u²)` with the units `v`, `w` and `h` of
`TauCeti.FreySymbol.v`, the symbol candidate `α = {v, w} + {-1, h}` has tame value one at every
place of the function field. Away from the eight points `O`, `(0, 0)`, `(-1, 0)`, `(-u², 0)`,
`(u, ±(u² + u))`, `(-u, ±(u² - u))` all three functions are units. At these eight points the tame
values of `{v, w}` are `-1, 1, -1, 1, 1, -1, 1, -1`, and those of `{-1, h}`, that is `(-1) ^ ord h`,
are the same. Since the divisors of `v` and `w` have no point in common, the tame value of
`{v, w}` is a power of the value of whichever function has order zero: `w = 1` at `(0, 0)` and
`(-u², 0)`, `w = -1` at `(-1, 0)`, and `v = ±1` at the four points of `(w)`. The value at `O`
follows from the other seven by Weil reciprocity.

## Main definitions

* `TauCeti.FreySymbol.candidate u`: the candidate `{v, w} + {-1, h}`.
* `TauCeti.FreySymbol.points u`: the eight points.
* `TauCeti.FreySymbol.certificate u`: its certificate, supported on the eight points.

## Main results

* `TauCeti.FreySymbol.tame_candidate_eq_one`: the tame value of the candidate is one at every
  place.
* `TauCeti.FreySymbol.tameValue_zeroPoint` and the other `tameValue` lemmas: the tame values of
  `{v, w}` at the eight points.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Proposition 10.2(1) and its proof, pp. 29–30.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.AlgebraicGeometry

namespace TauCeti.FreySymbol

variable {F : Type*} [Field F] (u : F)

/-- The symbol candidate `{v, w} + {-1, h}`. -/
noncomputable def candidate : SymbolCandidate (curve u).FunctionField :=
  .single (v u, w u) 1 + .single (-1, h u) 1

/-- Unfolding of `TauCeti.FreySymbol.candidate`. -/
theorem candidate_def : candidate u = .single (v u, w u) 1 + .single (-1, h u) 1 := (rfl)

/-- The tame value of the candidate is that of `{v, w}` times `(-1) ^ ord h`. -/
theorem tame_candidate (P : Place F (curve u).FunctionField) :
    SymbolCandidate.tame P (candidate u) =
      P.tameValue (v u) (w u) * (-1) ^ P.ord (h u : (curve u).FunctionField) := by
  rw [candidate, SymbolCandidate.tame_add, SymbolCandidate.tame_single,
    SymbolCandidate.tame_single, zpow_one, zpow_one, Place.tameValue_neg_one_left]

variable [(curve u).IsElliptic]

section Orders

variable [DecidableEq (curve u).Point]

/-- The order of `v` at a rational point, read off from its divisor. -/
private theorem ord_v (P : (curve u).Point) :
    ((curve u).pointEquivDegreeOnePlace P).val.ord (v u : (curve u).FunctionField) =
      (if P = negSqPoint u then 1 else 0) - (if P = zeroPoint u then 1 else 0) -
        (if P = negOnePoint u then 1 else 0) + if P = 0 then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_v]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

/-- The order of `w` at a rational point, read off from its divisor. -/
private theorem ord_w (P : (curve u).Point) :
    ((curve u).pointEquivDegreeOnePlace P).val.ord (w u : (curve u).FunctionField) =
      (if P = posPoint u then 1 else 0) + (if P = -negPoint u then 1 else 0) -
        (if P = -posPoint u then 1 else 0) - if P = negPoint u then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_w]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

/-- The order of `h` at a rational point, read off from its divisor. -/
private theorem ord_h (P : (curve u).Point) :
    ((curve u).pointEquivDegreeOnePlace P).val.ord (h u : (curve u).FunctionField) =
      (if P = negOnePoint u then 1 else 0) + (if P = -posPoint u then 1 else 0) -
        (if P = -negPoint u then 1 else 0) - if P = 0 then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_h]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

end Orders

/-- Where `w` has the value `1`, the tame value of `{v, w}` is `1`. -/
private theorem tameValue_of_w_eq_one {a b : F} (hab : (curve u).Nonsingular a b) (hb : b = 0)
    (ha : a ≠ -1) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.tameValue (v u) (w u) = 1 := by
  obtain ⟨-, h0, -⟩ := parameter_ne u
  have ha' : u * (a + 1) + b ≠ 0 := by grind
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_right _ _ 1]
  · simp
  · convert valuation_w_sub_lt_one u hab ha' using 4
    rw [Units.val_one, eq_div_iff ha', hb]
    ring

/-- The tame value of `{v, w}` at `(0, 0)` is `1`. -/
@[simp]
theorem tameValue_zeroPoint :
    ((curve u).pointEquivDegreeOnePlace (zeroPoint u)).val.tameValue (v u) (w u) = 1 := by
  rw [zeroPoint_eq_some]
  exact tameValue_of_w_eq_one u _ rfl (by simp)

/-- The tame value of `{v, w}` at `(-u², 0)` is `1`. -/
@[simp]
theorem tameValue_negSqPoint :
    ((curve u).pointEquivDegreeOnePlace (negSqPoint u)).val.tameValue (v u) (w u) = 1 := by
  have hu := parameter_ne u
  rw [negSqPoint_eq_some]
  exact tameValue_of_w_eq_one u _ rfl (by grind)

/-- The tame value of `{v, w}` at `(-1, 0)` is `-1`. -/
@[simp]
theorem tameValue_negOnePoint :
    ((curve u).pointEquivDegreeOnePlace (negOnePoint u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hv := ord_v u (negOnePoint u)
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_right _ _ (-1)
    (by simpa using valuation_negOnePoint_w_add_one_lt_one u),
    show Place.ord _ (v u : (curve u).FunctionField) = -1 by grind]
  simp

/-- The tame value of `{v, w}` at `(u, u² + u)` is `1`. -/
@[simp]
theorem tameValue_posPoint :
    ((curve u).pointEquivDegreeOnePlace (posPoint u)).val.tameValue (v u) (w u) = 1 := by
  have hb : u ^ 2 + u ≠ 0 := by have := parameter_ne u; grind
  rw [posPoint_eq_some, Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ 1]
  · simp
  · convert valuation_v_sub_lt_one u _ hb using 4
    rw [Units.val_one, eq_div_iff hb]
    ring

/-- The tame value of `{v, w}` at `(-u, u² - u)` is `1`. -/
@[simp]
theorem tameValue_negPoint :
    ((curve u).pointEquivDegreeOnePlace (negPoint u)).val.tameValue (v u) (w u) = 1 := by
  have hb : u ^ 2 - u ≠ 0 := by have := parameter_ne u; grind
  rw [negPoint_eq_some, Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ 1]
  · simp
  · convert valuation_v_sub_lt_one u _ hb using 4
    rw [Units.val_one, eq_div_iff hb]
    ring

/-- The tame value of `{v, w}` at `(u, -(u² + u))` is `-1`. -/
@[simp]
theorem tameValue_neg_posPoint :
    ((curve u).pointEquivDegreeOnePlace (-posPoint u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hw := ord_w u (-posPoint u)
  have hb : -(u ^ 2 + u) ≠ 0 := by have := parameter_ne u; grind
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ (-1),
    show Place.ord _ (w u : (curve u).FunctionField) = -1 by grind]
  · simp
  · simp only [neg_posPoint_eq_some]
    convert valuation_v_sub_lt_one u _ hb using 4
    rw [Units.val_neg, Units.val_one, eq_div_iff hb]
    ring

/-- The tame value of `{v, w}` at `(-u, -(u² - u))` is `-1`. -/
@[simp]
theorem tameValue_neg_negPoint :
    ((curve u).pointEquivDegreeOnePlace (-negPoint u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hw := ord_w u (-negPoint u)
  have hb : -(u ^ 2 - u) ≠ 0 := by have := parameter_ne u; grind
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ (-1),
    show Place.ord _ (w u : (curve u).FunctionField) = 1 by grind]
  · simp
  · simp only [neg_negPoint_eq_some]
    convert valuation_v_sub_lt_one u _ hb using 4
    rw [Units.val_neg, Units.val_one, eq_div_iff hb]
    ring

open scoped Classical in
/-- The eight points at which `v`, `w` or `h` has a zero or a pole. -/
noncomputable def points : Finset (curve u).Point :=
  {0, zeroPoint u, negOnePoint u, negSqPoint u, posPoint u, -posPoint u, negPoint u, -negPoint u}

/-- Membership in the eight points. -/
theorem mem_points_iff {P : (curve u).Point} : P ∈ points u ↔
    P = 0 ∨ P = zeroPoint u ∨ P = negOnePoint u ∨ P = negSqPoint u ∨ P = posPoint u ∨
      P = -posPoint u ∨ P = negPoint u ∨ P = -negPoint u := by
  simp [points]

/-- Away from the eight points `v`, `w` and `h` have order zero. -/
theorem ord_eq_zero_of_forall_ne {Q : Place F (curve u).FunctionField}
    (hQ : ∀ P ∈ points u, Q ≠ ((curve u).pointEquivDegreeOnePlace P).val) :
    Q.ord (v u : (curve u).FunctionField) = 0 ∧ Q.ord (w u : (curve u).FunctionField) = 0 ∧
      Q.ord (h u : (curve u).FunctionField) = 0 := by
  simp only [mem_points_iff, forall_eq_or_imp, forall_eq] at hQ
  simp only [← Divisor.coeff_principal (isFunctionField (curve u)), principal_v, principal_w,
    principal_h, WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ.1,
    WeilDivisor.coeff_ofPoint_of_ne hQ.2.1, WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.1,
    WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.2.1, WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.2.2.1,
    WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.2.2.2.1,
    WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.2.2.2.2.1,
    WeilDivisor.coeff_ofPoint_of_ne hQ.2.2.2.2.2.2.2]
  simp

/-- Away from the eight points every function of the candidate has order zero. -/
private theorem ord_eq_zero_of_mem_support {Q : Place F (curve u).FunctionField}
    (hQ : ∀ P ∈ points u, Q ≠ ((curve u).pointEquivDegreeOnePlace P).val) :
    ∀ fg ∈ (candidate u).support, Q.ord (fg.1 : (curve u).FunctionField) = 0 ∧
      Q.ord (fg.2 : (curve u).FunctionField) = 0 := fun fg hfg ↦ by
  classical
  obtain ⟨hv, hw, hh⟩ := ord_eq_zero_of_forall_ne u hQ
  rcases Finset.mem_union.1 (Finsupp.support_add hfg) with hfg | hfg <;>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hfg)
  · exact ⟨hv, hw⟩
  · exact ⟨by simp [Place.ord_neg], hh⟩

/-- **The candidate `{v, w} + {-1, h}` is unramified**: its tame value is one at every place. -/
theorem tame_candidate_eq_one (Q : Place F (curve u).FunctionField) :
    SymbolCandidate.tame Q (candidate u) = 1 := by
  classical
  -- by reciprocity, the origin may be left out
  have key (Q : Place F (curve u).FunctionField) (hQ : Q ≠ Place.infinity (curve u)) :
      SymbolCandidate.tame Q (candidate u) = 1 := by
    by_cases h : ∀ P ∈ points u, Q ≠ ((curve u).pointEquivDegreeOnePlace P).val
    · exact SymbolCandidate.tame_of_forall_ord_eq_zero Q (ord_eq_zero_of_mem_support u h)
    push Not at h
    obtain ⟨P, hP, rfl⟩ := h
    have hne := nodup_points u
    have hh := ord_h u P
    rw [tame_candidate]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := (mem_points_iff u).1 hP
    · exact absurd (coe_pointEquivDegreeOnePlace_zero _) hQ
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 0 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 1 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 0 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 0 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 1 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = 0 by grind]; simp
    · rw [show Place.ord _ (h u : (curve u).FunctionField) = -1 by grind]; simp
  by_cases hQ : Q = Place.infinity (curve u)
  · exact hQ ▸ SymbolCandidate.tame_eq_one_of_forall_ne (isFunctionField _) _
      Place.degree_infinity key
  · exact key Q hQ

/-- The tame value of `{v, w}` at the origin is `-1`. -/
@[simp]
theorem tameValue_infinity : (Place.infinity (curve u)).tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hh := ord_h u 0
  have := tame_candidate_eq_one u ((curve u).pointEquivDegreeOnePlace 0).val
  rw [tame_candidate, show Place.ord _ (h u : (curve u).FunctionField) = -1 by grind] at this
  rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
  simpa [neg_eq_iff_eq_neg] using this

/-- **A certificate for `{v, w} + {-1, h}`**, supported on the eight points. -/
noncomputable def certificate : SymbolCertificate F (candidate u) where
  support := (points u).map ⟨fun P ↦ ((curve u).pointEquivDegreeOnePlace P).val,
    Subtype.val_injective.comp (Equiv.injective _)⟩
  unit_outside _ hQ := ord_eq_zero_of_mem_support u fun P hP h ↦
    hQ (Finset.mem_map.2 ⟨P, hP, h.symm⟩)
  tame_eq_one Q _ := tame_candidate_eq_one u Q

/-- The support of the certificate. -/
@[simp]
theorem mem_support_certificate_iff {Q : Place F (curve u).FunctionField} :
    Q ∈ (certificate u).support ↔
      ∃ P ∈ points u, ((curve u).pointEquivDegreeOnePlace P).val = Q :=
  Finset.mem_map

end TauCeti.FreySymbol
