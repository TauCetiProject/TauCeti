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
* `TauCeti.FreySymbol.tameValue_pointZero` and the other `tameValue` lemmas: the tame values of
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
      (if P = pointNegSq u then 1 else 0) - (if P = pointZero u then 1 else 0) -
        (if P = pointNegOne u then 1 else 0) + if P = 0 then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_v]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

/-- The order of `w` at a rational point, read off from its divisor. -/
private theorem ord_w (P : (curve u).Point) :
    ((curve u).pointEquivDegreeOnePlace P).val.ord (w u : (curve u).FunctionField) =
      (if P = pointU u then 1 else 0) + (if P = -pointNegU u then 1 else 0) -
        (if P = -pointU u then 1 else 0) - if P = pointNegU u then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_w]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

/-- The order of `h` at a rational point, read off from its divisor. -/
private theorem ord_h (P : (curve u).Point) :
    ((curve u).pointEquivDegreeOnePlace P).val.ord (h u : (curve u).FunctionField) =
      (if P = pointNegOne u then 1 else 0) + (if P = -pointU u then 1 else 0) -
        (if P = -pointNegU u then 1 else 0) - if P = 0 then 1 else 0 := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_h]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, coeff_ofPoint_pointEquivDegreeOnePlace]

end Orders

/-- Where `w` has the value `1`, the tame value of `{v, w}` is `1`. -/
private theorem tameValue_of_w_eq_one {a b : F} (hab : (curve u).Nonsingular a b) (hb : b = 0)
    (ha : a ≠ -1) :
    ((curve u).pointEquivDegreeOnePlace (.some a b hab)).val.tameValue (v u) (w u) = 1 := by
  obtain ⟨-, h0, -⟩ := parameter_ne u
  have ha' : u * (a + 1) + b ≠ 0 := by grind
  have hc : (u * (a + 1) - b) / (u * (a + 1) + b) = (1 : Fˣ) := by
    rw [div_eq_iff ha', hb, Units.val_one]
    ring
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_right _ _ 1
    (hc ▸ valuation_w_sub_lt_one u hab ha')]
  simp

/-- Where `v` has a value `c ≠ 0`, the tame value of `{v, w}` is `c ^ ord w`. -/
private theorem tameValue_of_v_eq {P : (curve u).Point} {a b : F} {hab : (curve u).Nonsingular a b}
    (hP : P = .some a b hab) (hb : b ≠ 0) (c : Fˣ) (hc : a + u ^ 2 = c * b) :
    ((curve u).pointEquivDegreeOnePlace P).val.tameValue (v u) (w u) =
      Units.map
          (algebraMap F ((curve u).pointEquivDegreeOnePlace P).val.ResidueField : F →* _) c ^
        ((curve u).pointEquivDegreeOnePlace P).val.ord (w u : (curve u).FunctionField) := by
  subst hP
  exact Place.tameValue_of_valuation_sub_algebraMap_lt_one_left _ c
    ((div_eq_iff hb).2 hc ▸ valuation_v_sub_lt_one u hab hb) _

/-- The tame value of `{v, w}` at `(0, 0)` is `1`. -/
@[simp]
theorem tameValue_pointZero :
    ((curve u).pointEquivDegreeOnePlace (pointZero u)).val.tameValue (v u) (w u) = 1 := by
  rw [pointZero_eq_some]
  exact tameValue_of_w_eq_one u _ rfl (by simp)

/-- The tame value of `{v, w}` at `(-u², 0)` is `1`. -/
@[simp]
theorem tameValue_pointNegSq :
    ((curve u).pointEquivDegreeOnePlace (pointNegSq u)).val.tameValue (v u) (w u) = 1 := by
  have hu := parameter_ne u
  rw [pointNegSq_eq_some]
  exact tameValue_of_w_eq_one u _ rfl (by grind)

/-- The tame value of `{v, w}` at `(-1, 0)` is `-1`. -/
@[simp]
theorem tameValue_pointNegOne :
    ((curve u).pointEquivDegreeOnePlace (pointNegOne u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hv := ord_v u (pointNegOne u)
  rw [Place.tameValue_of_valuation_sub_algebraMap_lt_one_right _ _ (-1)
    (by simpa using valuation_pointNegOne_w_add_one_lt_one u),
    show Place.ord _ (v u : (curve u).FunctionField) = -1 by grind]
  simp

/-- The tame value of `{v, w}` at `(u, u² + u)` is `1`. -/
@[simp]
theorem tameValue_pointU :
    ((curve u).pointEquivDegreeOnePlace (pointU u)).val.tameValue (v u) (w u) = 1 := by
  have hb : u ^ 2 + u ≠ 0 := by have := parameter_ne u; grind
  rw [tameValue_of_v_eq u (pointU_eq_some u) hb 1 (by simp; ring)]
  simp

/-- The tame value of `{v, w}` at `(-u, u² - u)` is `1`. -/
@[simp]
theorem tameValue_pointNegU :
    ((curve u).pointEquivDegreeOnePlace (pointNegU u)).val.tameValue (v u) (w u) = 1 := by
  have hb : u ^ 2 - u ≠ 0 := by have := parameter_ne u; grind
  rw [tameValue_of_v_eq u (pointNegU_eq_some u) hb 1 (by simp; ring)]
  simp

/-- The tame value of `{v, w}` at `(u, -(u² + u))` is `-1`. -/
@[simp]
theorem tameValue_neg_pointU :
    ((curve u).pointEquivDegreeOnePlace (-pointU u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hw := ord_w u (-pointU u)
  have hb : -(u ^ 2 + u) ≠ 0 := by have := parameter_ne u; grind
  rw [tameValue_of_v_eq u (neg_pointU_eq_some u) hb (-1) (by simp; ring),
    show Place.ord _ (w u : (curve u).FunctionField) = -1 by grind]
  simp

/-- The tame value of `{v, w}` at `(-u, -(u² - u))` is `-1`. -/
@[simp]
theorem tameValue_neg_pointNegU :
    ((curve u).pointEquivDegreeOnePlace (-pointNegU u)).val.tameValue (v u) (w u) = -1 := by
  classical
  have hne := nodup_points u
  have hw := ord_w u (-pointNegU u)
  have hb : -(u ^ 2 - u) ≠ 0 := by have := parameter_ne u; grind
  rw [tameValue_of_v_eq u (neg_pointNegU_eq_some u) hb (-1) (by simp; ring),
    show Place.ord _ (w u : (curve u).FunctionField) = 1 by grind]
  simp

open scoped Classical in
/-- The eight points at which `v`, `w` or `h` has a zero or a pole. -/
noncomputable def points : Finset (curve u).Point :=
  {0, pointZero u, pointNegOne u, pointNegSq u, pointU u, -pointU u, pointNegU u, -pointNegU u}

/-- Membership in the eight points. -/
@[simp]
theorem mem_points_iff {P : (curve u).Point} : P ∈ points u ↔
    P = 0 ∨ P = pointZero u ∨ P = pointNegOne u ∨ P = pointNegSq u ∨ P = pointU u ∨
      P = -pointU u ∨ P = pointNegU u ∨ P = -pointNegU u := by
  simp [points]

/-- Away from the eight points `v`, `w` and `h` have order zero. -/
theorem ord_eq_zero_of_forall_ne {Q : Place F (curve u).FunctionField}
    (hQ : ∀ P ∈ points u, Q ≠ ((curve u).pointEquivDegreeOnePlace P).val) :
    Q.ord (v u : (curve u).FunctionField) = 0 ∧ Q.ord (w u : (curve u).FunctionField) = 0 ∧
      Q.ord (h u : (curve u).FunctionField) = 0 := by
  simp only [mem_points_iff, forall_eq_or_imp, forall_eq] at hQ
  simp [← Divisor.coeff_principal (isFunctionField (curve u)), principal_v, principal_w,
    principal_h, WeilDivisor.coeff_ofPoint_of_ne, hQ]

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
