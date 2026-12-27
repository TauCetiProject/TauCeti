/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.StarProduct

/-!
# The Dennis–Stein relations

For commuting elements `r, s` of a ring `R` with `1 - r s` a unit, let `⟨r, s⟩ ∈ K₂(R)` be the
Dennis–Stein symbol `TauCeti.dennisSteinSymbol`. This file proves the three relations of Dennis and
Stein:

* (D1) `⟨r, s⟩⁻¹ = ⟨s, r⟩`;
* (D2) `⟨r, s⟩ ⟨r, t⟩ = ⟨r, s + t - r s t⟩` when `1 - r s` and `1 - r t` are units;
* (D3) `⟨r, s t⟩ = ⟨r s, t⟩ ⟨t r, s⟩` when `1 - r s t` is a unit.

The ring need not be commutative, and it is enough that the symbols are defined: `r` commutes with
`s` in D1, with `s` and `t` in D2, and `r s t = s t r = t r s` in D3. Over a commutative ring these
are the relations that present `K₂` of a field or of a local ring on the symbols `⟨r, s⟩`. No
presentation of `K₂` is used to prove them: they are identities between words in the Steinberg
group.

The starting point is the equation
`x_{ij}(-r) x_{ji}(s) = ⟨r, s⟩ x_{ji}(s u⁻¹) h_{ij}(u) x_{ij}(-r u⁻¹)` with `u = 1 - r s`, which
determines the central element `⟨r, s⟩`.

* Inverting it, and using `h_{ji}(u) = h_{ij}(u)⁻¹`, gives D1.
* For D2 one writes `s + t - r s t = s + u t` and applies the equation for `⟨r, s⟩` to
  `x_{ij}(-r) x_{ji}(s) x_{ji}(u t)`. The factors that remain are the conjugate of
  `x_{ij}(-r) x_{ji}(t)` by `h_{ik}(u)`, to which the equation for `⟨r, t⟩` applies.
* For D3 one writes `x_{ji}(s t) = ⁅x_{jk}(s), x_{ki}(t)⁆` with a third index `k` and applies the
  equation at the index pairs `(i, k)` and `(k, j)`. This gives `⟨r, s t⟩` as the product of
  `⟨r s, t⟩`, `⟨-t r, -s⟩` and `{u, u}`. Conjugating by a diagonal element gives the rescaling
  formula `⟨a r, a⁻¹ s⟩ {1 - r s, a} = ⟨r, s⟩` for a unit `a`, and for `a = -1` it turns the last
  two factors into `⟨t r, s⟩`, since `{u, u} = {u, -1}`.

## Main results

* `TauCeti.dennisSteinSymbol_inv`: D1.
* `TauCeti.dennisSteinSymbol_mul_dennisSteinSymbol`: D2.
* `TauCeti.dennisSteinSymbol_mul_right`: D3.
* `TauCeti.dennisSteinSymbol_mul_dennisSteinSymbol_left`, `TauCeti.dennisSteinSymbol_mul_left`: the
  forms of D2 and D3 in the first entry.
* `TauCeti.dennisSteinSymbol_units_mul_mul_steinbergSymbol`: the rescaling formula.
* `TauCeti.dennisSteinSymbol_eq_steinbergSymbol_right`: `⟨r, s⟩ = {1 - r s, s}` for a unit `s`.
* `TauCeti.dennisSteinSymbol_one_left`, `TauCeti.dennisSteinSymbol_one_right`: `⟨1, s⟩ = 1` and
  `⟨r, 1⟩ = 1`.

## References

* R. K. Dennis, M. R. Stein, *K₂ of radical ideals and semi-local rings*, in *Algebraic K-theory
  II*, Lecture Notes in Math. 342 (1973), Proposition 1.1, pp. 283–285.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, 5.11 and Exercise 5.13.
-/

public section

noncomputable section

open scoped commutatorElement

namespace TauCeti

namespace IndexedSteinbergGroup

variable {ι R : Type*} [Ring R] {i j k : ι}

/-! ### Reversal and rescaling of the Dennis–Stein word -/

/-- **Reversing the Dennis–Stein word**: for commuting `r, s` and `u = 1 - r s`, the word
`⟨s, r⟩_{ji}` is the conjugate of `⟨r, s⟩_{ij}⁻¹` by `h_{ij}(u)⁻¹`, in the presence of a third
index `k`. -/
theorem dennisStein_symm (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r s : R} (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) (hu' : IsUnit (1 - s * r)) :
    dennisStein hij.symm s r hu' =
      (h hij hu.unit)⁻¹ * (dennisStein hij r s hu)⁻¹ * h hij hu.unit := by
  have hunit : hu'.unit = hu.unit := Units.ext (by simp [hrs.eq])
  have hr : Commute ((hu.unit⁻¹ : Rˣ) : R) r :=
    Commute.units_inv_left ((Commute.refl r).one_sub_mul_right hrs).symm
  have hs : Commute ((hu.unit⁻¹ : Rˣ) : R) s :=
    Commute.units_inv_left (hrs.symm.one_sub_mul_right (Commute.refl s)).symm
  simp only [dennisStein_def, hunit, h_symm hij hik hjk, mul_inv_rev, x_inv, inv_inv, hr.eq, hs.eq,
    neg_neg, inv_mul_cancel_left, mul_assoc]

/-- **Rescaling the Dennis–Stein word**: conjugation by `h_{ik}(a)`, for a unit `a` commuting with
`r` and `s`, carries `⟨r, s⟩_{ij}` to `⟨a r, a⁻¹ s⟩_{ij}` times the commutator of `h_{ij}(1 - r s)`
and `h_{ik}(a)`. -/
theorem h_mul_dennisStein_mul_inv (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r s : R}
    (hu : IsUnit (1 - r * s)) {a : Rˣ} (har : Commute (a : R) r) (has : Commute (a : R) s)
    (hu' : IsUnit (1 - a * r * ((a⁻¹ : Rˣ) * s))) :
    h hik a * dennisStein hij r s hu * (h hik a)⁻¹ =
      dennisStein hij (a * r) ((a⁻¹ : Rˣ) * s) hu' * ⁅h hij hu.unit, h hik a⁆ := by
  have hunit : hu'.unit = hu.unit := Units.ext (by
    rw [IsUnit.unit_spec, IsUnit.unit_spec, har.eq, mul_assoc, Units.mul_inv_cancel_left])
  have hau : Commute (a : R) ((hu.unit⁻¹ : Rˣ) : R) :=
    Commute.units_inv_right (har.one_sub_mul_right has)
  have has' : s * ((a⁻¹ : Rˣ) : R) = (a⁻¹ : Rˣ) * s := (Commute.units_inv_left has).eq.symm
  have hsu : -(s * ((hu.unit⁻¹ : Rˣ) : R)) * ((a⁻¹ : Rˣ) : R) =
      -((a⁻¹ : Rˣ) * s * (hu.unit⁻¹ : Rˣ)) := by
    rw [neg_mul, mul_assoc, ← (Commute.units_inv_left hau).eq, ← mul_assoc, has']
  rw [commutatorElement_h_h hij hik hjk]
  simp only [dennisStein_def, hunit, ← MulAut.conj_apply, map_mul, map_inv]
  simp only [MulAut.conj_apply, h_mul_x_mul_inv_ik hik hij hjk.symm,
    h_mul_x_mul_inv_ki hik hij hjk.symm, h_mul_h_mul_inv hij hik hjk, has']
  rw [hsu, ← mul_assoc (a : R), hau.eq]
  simp [mul_assoc]

/-! ### Moving a diagonal element across a product of root elements

These are the two steps of the proof of D2 in which the word of `⟨r, t⟩`, conjugated by
`h_{ik}(u)`, appears inside that of `⟨r, s⟩`. -/

/-- Moving `h_{ij}(u)` across `x_{ij}(-r u⁻¹) x_{ji}(u t)` leaves the conjugate of
`x_{ij}(-r) x_{ji}(t)` by `h_{ik}(u)`. -/
private theorem h_mul_x_mul_x_symm (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u : Rˣ) (r t : R) :
    h hij u * (x hij (-(r * (u⁻¹ : Rˣ))) * x hij.symm (u * t)) =
      h hik u * (x hij (-r) * x hij.symm t) * (h hik u)⁻¹ * h hij u := by
  rw [← conj_mul, h_mul_x_mul_inv_ik hik hij hjk.symm, h_mul_x_mul_inv_ki hik hij hjk.symm,
    ← mul_inv_eq_iff_eq_mul, ← conj_mul, h_mul_x_mul_inv_ij hij hik hjk,
    h_mul_x_mul_inv_ji hij hik hjk]
  simp [mul_assoc]

/-- The conjugate of `x_{ji}(a) h_{ij}(v) x_{ij}(-r v⁻¹)` by `h_{ik}(u)`, followed by `h_{ij}(u)`,
is `x_{ji}(a u⁻¹) h_{ij}(u v) x_{ij}(-r (u v)⁻¹)`. -/
private theorem h_mul_x_symm_mul_h_mul_x (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ)
    (a r : R) :
    h hik u * (x hij.symm a * h hij v * x hij (-(r * (v⁻¹ : Rˣ)))) * (h hik u)⁻¹ * h hij u =
      x hij.symm (a * (u⁻¹ : Rˣ)) * h hij (u * v) * x hij (-(r * ((u * v)⁻¹ : Rˣ))) := by
  have hx : x hij (u * -(r * (v⁻¹ : Rˣ))) =
      h hij u * x hij (-(r * ((u * v)⁻¹ : Rˣ))) * (h hij u)⁻¹ := by
    rw [h_mul_x_mul_inv_ij hij hik hjk]
    simp [mul_assoc]
  rw [← conj_mul, ← conj_mul, h_mul_x_mul_inv_ik hik hij hjk.symm,
    h_mul_x_mul_inv_ki hik hij hjk.symm, h_mul_h_mul_inv hij hik hjk, hx]
  group

/-! ### Two identities between root elements at three indices

These are the two steps of the proof of D3 that involve no diagonal elements. -/

/-- The conjugate of `x_{ji}(s t) = ⁅x_{jk}(s), x_{ki}(t)⁆` by `x_{ij}(-r)`, as a word in the roots
that involve the index `k`. -/
private theorem x_neg_mul_x_symm_mul_x_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r s t : R) :
    x hij (-r) * x hij.symm (s * t) * x hij r =
      x hjk s * (x hik (-(r * s)) * x hik.symm t) * (x hjk.symm (t * r) * x hjk (-s)) *
        x hik (r * s) * x hjk.symm (-(t * r)) * x hik.symm (-t) := by
  have h₁ : x hij (-r) * x hjk s * (x hij (-r))⁻¹ = x hik (-(r * s)) * x hjk s := by
    rw [x_mul_x_mul_inv hij hjk hik, neg_mul]
  have h₂ : x hij (-r) * x hik.symm t * (x hij (-r))⁻¹ = x hjk.symm (t * r) * x hik.symm t := by
    rw [x_mul_x_mul_inv_reverse hij hik.symm hjk.symm, mul_neg, neg_neg]
  have h₃ : x hik (-(r * s)) * x hjk s = x hjk s * x hik (-(r * s)) :=
    (commute_x hik hjk hjk.symm hik.symm _ _).eq
  have h₄ : x hjk.symm (t * r) * x hik.symm t = x hik.symm t * x hjk.symm (t * r) :=
    (commute_x hjk.symm hik.symm hjk hik _ _).eq
  calc _ = ⁅x hij (-r) * x hjk s * (x hij (-r))⁻¹, x hij (-r) * x hik.symm t * (x hij (-r))⁻¹⁆ := by
        rw [← commutatorElement_x hjk hik.symm hij.symm, ← x_inv, commutatorElement_def,
          commutatorElement_def]
        group
    _ = _ := by
        rw [h₁, h₂, h₄, commutatorElement_def, mul_inv_rev, mul_inv_rev, h₃]
        simp only [x_inv, neg_neg, mul_assoc]

/-- A word in the roots that involve the index `k` which collapses to a product of `x_{ji}` and
`x_{ij}`. -/
private theorem x_word_eq_x_symm_mul_x (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s a b d : R) :
    x hjk s * x hik.symm a * x hik (-b) * x hjk (-s) * x hjk.symm d * x hik b *
      x hjk.symm (-(d - a * b * d)) * x hik.symm (-a) = x hij.symm (s * a) * x hij (-(b * d)) := by
  have h₁ : x hjk.symm d * x hik b = x hij (-(b * d)) * x hik b * x hjk.symm d := by
    rw [← x_mul_x_mul_inv_reverse hjk.symm hik hij, inv_mul_cancel_right]
  have h₂ : x hjk s * x hik.symm a = x hij.symm (s * a) * x hik.symm a * x hjk s := by
    rw [← x_mul_x_mul_inv hjk hik.symm hij.symm, inv_mul_cancel_right]
  have h₃ : x hik.symm a * x hij (-(b * d)) =
      x hjk.symm (-(a * b * d)) * x hij (-(b * d)) * x hik.symm a := by
    rw [show -(a * b * d) = a * -(b * d) by rw [mul_neg, mul_assoc],
      ← x_mul_x_mul_inv hik.symm hij hjk.symm, inv_mul_cancel_right]
  have c₁ : x hik (-b) * x hjk (-s) = x hjk (-s) * x hik (-b) :=
    (commute_x hik hjk hjk.symm hik.symm _ _).eq
  have c₂ : x hik (-b) * x hij (-(b * d)) = x hij (-(b * d)) * x hik (-b) :=
    (commute_x hik hij hik.symm hij.symm _ _).eq
  have c₃ : x hik.symm a * x hjk.symm (a * b * d) = x hjk.symm (a * b * d) * x hik.symm a :=
    (commute_x hik.symm hjk.symm hik hjk _ _).eq
  have c₄ : x hij (-(b * d)) * x hjk.symm (a * b * d) =
      x hjk.symm (a * b * d) * x hij (-(b * d)) :=
    (commute_x hij hjk.symm hjk hij.symm _ _).eq
  calc _ = x hjk s * x hik.symm a * (x hik (-b) * x hjk (-s)) * (x hjk.symm d * x hik b) *
        x hjk.symm (-(d - a * b * d)) * x hik.symm (-a) := by simp only [mul_assoc]
    _ = x hjk s * x hik.symm a * x hjk (-s) * (x hik (-b) * x hij (-(b * d))) * x hik b *
        (x hjk.symm d * x hjk.symm (-(d - a * b * d))) * x hik.symm (-a) := by
      rw [h₁, c₁]; simp only [mul_assoc]
    _ = x hij.symm (s * a) * (x hik.symm a * x hij (-(b * d))) *
        x hjk.symm (a * b * d) * x hik.symm (-a) := by
      rw [c₂, h₂, ← x_add hjk.symm, neg_sub, add_sub_cancel, ← x_inv hjk, ← x_inv hik b]; group
    _ = x hij.symm (s * a) * x hjk.symm (-(a * b * d)) * x hij (-(b * d)) *
        (x hik.symm a * x hjk.symm (a * b * d)) * x hik.symm (-a) := by
      rw [h₃]; simp only [mul_assoc]
    _ = x hij.symm (s * a) * x hjk.symm (-(a * b * d)) *
        (x hij (-(b * d)) * x hjk.symm (a * b * d)) := by
      rw [c₃, ← x_inv hik.symm a]; group
    _ = _ := by rw [c₄, ← x_inv hjk.symm]; group

end IndexedSteinbergGroup

open IndexedSteinbergGroup SteinbergGroup

section Ring

variable {R : Type*} [Ring R]

/-! ### D1 and rescaling -/

/-- **The Dennis–Stein relation D1**: `⟨r, s⟩⁻¹ = ⟨s, r⟩` for commuting `r, s` with `1 - r s` a
unit. -/
@[simp]
theorem dennisSteinSymbol_inv {r s : R} (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    (dennisSteinSymbol r s hrs hu)⁻¹ = dennisSteinSymbol s r hrs.symm (hrs.eq ▸ hu) := by
  refine Subtype.ext ?_
  rw [coe_dennisSteinSymbol hrs.symm _ one_ne_zero,
    dennisStein_symm zero_ne_one (by decide : (0 : ℕ) ≠ 2) (by decide) hrs hu,
    ← coe_dennisSteinSymbol hrs hu, ← Subgroup.coe_inv, ← (AlgebraicK2.commute_coe _ _).eq,
    inv_mul_cancel_right]

/-- The Dennis–Stein relation D1 as a product: `⟨r, s⟩ ⟨s, r⟩ = 1`. -/
theorem dennisSteinSymbol_mul_swap {r s : R} (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    dennisSteinSymbol r s hrs hu * dennisSteinSymbol s r hrs.symm (hrs.eq ▸ hu) = 1 := by
  rw [← dennisSteinSymbol_inv hrs hu, mul_inv_cancel]

/-- **Rescaling the Dennis–Stein symbol**: `⟨a r, a⁻¹ s⟩ {1 - r s, a} = ⟨r, s⟩` for a unit `a`
commuting with `r` and `s`. -/
theorem dennisSteinSymbol_units_mul_mul_steinbergSymbol {r s : R} (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) {a : Rˣ} (har : Commute (a : R) r) (has : Commute (a : R) s) :
    dennisSteinSymbol (a * r) ((a⁻¹ : Rˣ) * s)
        (((Commute.refl (a : R)).units_inv_right.mul_right has).mul_left
          ((Commute.units_inv_left har).symm.mul_right hrs))
        (by rwa [har.eq, mul_assoc, Units.mul_inv_cancel_left]) *
      steinbergSymbol hu.unit a (Commute.units_val_iff.mp
        (hu.unit_spec.symm ▸ (har.one_sub_mul_right has).symm)) = dennisSteinSymbol r s hrs hu := by
  refine Subtype.ext ?_
  have key := h_mul_dennisStein_mul_inv zero_ne_one (by decide : (0 : ℕ) ≠ 2) (by decide) hu
    har has (by rwa [har.eq, mul_assoc, Units.mul_inv_cancel_left])
  rwa [← coe_dennisSteinSymbol hrs hu, ← coe_dennisSteinSymbol _ _ zero_ne_one,
    ← (AlgebraicK2.commute_coe _ _).eq, mul_inv_cancel_right,
    commutatorElement_h_h_eq_steinbergSymbol _ _ (by decide), eq_comm] at key

/-- **The Dennis–Stein symbol with a unit as second entry**: if `s` is a unit commuting with `r`
and `1 - r s` is a unit, then `⟨r, s⟩ = {1 - r s, s}`. -/
theorem dennisSteinSymbol_eq_steinbergSymbol_right {r : R} (s : Rˣ) (hrs : Commute r (s : R))
    (hu : IsUnit (1 - r * s)) :
    dennisSteinSymbol r (s : R) hrs hu = steinbergSymbol hu.unit s (Commute.units_val_iff.mp
      (hu.unit_spec.symm ▸ (hrs.symm.one_sub_mul_right (Commute.refl (s : R))).symm)) := by
  have hunit : (hrs.eq ▸ hu : IsUnit (1 - s * r)).unit = hu.unit := Units.ext (by simp [hrs.eq])
  rw [← inv_inj, dennisSteinSymbol_inv, dennisSteinSymbol_eq_steinbergSymbol, steinbergSymbol_inv]
  simp only [hunit]

/-! ### The equation that characterizes the symbol -/

/-- The equation that characterizes the Dennis–Stein symbol:
`x_{ij}(-r) x_{ji}(s) = ⟨r, s⟩ x_{ji}(s u⁻¹) h_{ij}(u) x_{ij}(-r u⁻¹)` for `u = 1 - r s`. -/
private theorem x_neg_mul_x_symm_eq_dennisSteinSymbol_mul {i j : ℕ} (hij : i ≠ j) {r s : R}
    (hrs : Commute r s) (hu : IsUnit (1 - r * s)) :
    x hij (-r) * x hij.symm s = (dennisSteinSymbol r s hrs hu : SteinbergGroup R) *
      (x hij.symm (s * (hu.unit⁻¹ : Rˣ)) * h hij hu.unit * x hij (-(r * (hu.unit⁻¹ : Rˣ)))) := by
  have hr : Commute r ((hu.unit⁻¹ : Rˣ) : R) :=
    Commute.units_inv_right ((Commute.refl r).one_sub_mul_right hrs)
  rw [x_neg_mul_x_symm hij r s hu, ← mul_assoc, ← mul_assoc, (AlgebraicK2.commute_coe _ _).eq,
    coe_dennisSteinSymbol _ _ hij, hr.eq]

/-- Conversely, an equation `x_{ij}(-r) x_{ji}(s) = c x_{ji}(s u⁻¹) g x_{ij}(-r u⁻¹)` with
`c ∈ K₂(R)` determines the Dennis–Stein symbol: `⟨r, s⟩ h_{ij}(u) = c g`. -/
private theorem coe_dennisSteinSymbol_mul_h {i j : ℕ} (hij : i ≠ j) {r s : R} (hrs : Commute r s)
    (hu : IsUnit (1 - r * s)) (c : AlgebraicK2 R) {g : SteinbergGroup R}
    (H : x hij (-r) * x hij.symm s = c * (x hij.symm (s * (hu.unit⁻¹ : Rˣ)) * g *
      x hij (-(r * (hu.unit⁻¹ : Rˣ))))) :
    (dennisSteinSymbol r s hrs hu : SteinbergGroup R) * h hij hu.unit = c * g := by
  rw [x_neg_mul_x_symm_eq_dennisSteinSymbol_mul hij hrs hu] at H
  simp only [← mul_assoc, mul_left_inj, (AlgebraicK2.commute_coe _ (x hij.symm _)).eq] at H
  simpa only [mul_assoc, mul_right_inj] using H

/-! ### D2 -/

/-- **The Dennis–Stein relation D2**: `⟨r, s⟩ ⟨r, t⟩ = ⟨r, s + t - r s t⟩` when `r` commutes with
`s` and `t` and both `1 - r s` and `1 - r t` are units. The elements `s` and `t` need not
commute. -/
theorem dennisSteinSymbol_mul_dennisSteinSymbol {r s t : R} (hrs : Commute r s)
    (hrt : Commute r t) (hs : IsUnit (1 - r * s)) (ht : IsUnit (1 - r * t)) :
    dennisSteinSymbol r s hrs hs * dennisSteinSymbol r t hrt ht =
      dennisSteinSymbol r (s + t - r * s * t)
        ((hrs.add_right hrt).sub_right (((Commute.refl r).mul_right hrs).mul_right hrt))
        (by rw [hrs.one_sub_mul_add_sub]; exact hs.mul ht) := by
  have h01 : (0 : ℕ) ≠ 1 := zero_ne_one
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have hst : IsUnit (1 - r * (s + t - r * s * t)) := by
    rw [hrs.one_sub_mul_add_sub]
    exact hs.mul ht
  have huv : hst.unit = hs.unit * ht.unit := Units.ext (by
    simp only [IsUnit.unit_spec, Units.val_mul, hrs.one_sub_mul_add_sub])
  have e₁ := x_neg_mul_x_symm_eq_dennisSteinSymbol_mul h01 hrs hs
  have e₂ := x_neg_mul_x_symm_eq_dennisSteinSymbol_mul h01 hrt ht
  have key := coe_dennisSteinSymbol_mul_h h01 ((hrs.add_right hrt).sub_right
      (((Commute.refl r).mul_right hrs).mul_right hrt)) hst
    (dennisSteinSymbol r s hrs hs * dennisSteinSymbol r t hrt ht)
    (g := h h01 (hs.unit * ht.unit))
  have hu := hs.unit_spec
  have hv := ht.unit_spec
  rw [huv] at key
  generalize hs.unit = u at *
  generalize ht.unit = v at *
  have a₁ : s + t - r * s * t = s + u * t := by rw [hu, sub_mul, one_mul, add_sub_assoc]
  have a₂ : (s + u * t) * ((u * v)⁻¹ : Rˣ) = s * (u⁻¹ : Rˣ) + t * (v⁻¹ : Rˣ) * (u⁻¹ : Rˣ) := by
    have : s + u * t = s * v + t := by
      rw [hu, hv, sub_mul, one_mul, mul_sub, mul_one, ← mul_assoc, hrs.eq]
      abel
    rw [this, _root_.mul_inv_rev, Units.val_mul, ← mul_assoc, add_mul, Units.mul_inv_cancel_right,
      add_mul]
  refine Subtype.ext (mul_right_cancel (key ?_)).symm
  rw [a₁, a₂, x_add, x_add, ← mul_assoc, e₁, mul_assoc, mul_assoc _ (x h01 _),
    mul_assoc _ (h h01 u), h_mul_x_mul_x_symm h01 h02 h12, e₂,
    ← (AlgebraicK2.commute_coe _ (h h02 u)).left_comm, mul_assoc (Subtype.val _) (_ * _),
    mul_assoc (Subtype.val _) (_ * _), h_mul_x_symm_mul_h_mul_x h01 h02 h12,
    ← (AlgebraicK2.commute_coe _ (x h01.symm _)).left_comm, Subgroup.coe_mul]
  simp only [mul_assoc]

/-! ### D3 -/

/-- The word that arises in the proof of D3 from the equations for `⟨r s, t⟩` at `(i, k)` and
`⟨-t r, -s⟩` at `(k, j)`, after removing these two central elements. Its two diagonal factors are
moved to the right, where their product acts on the roots as `h_{ij}(u)` does. -/
private theorem x_h_word_eq {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r s t : R}
    {u : Rˣ} (hu : (u : R) = 1 - s * (t * r)) :
    x hjk s * (x hik.symm (t * (u⁻¹ : Rˣ)) * h hik u * x hik (-(r * s * (u⁻¹ : Rˣ)))) *
        (x hjk (-s * (u⁻¹ : Rˣ)) * h hjk.symm u * x hjk.symm (t * r * (u⁻¹ : Rˣ))) *
        x hik (r * s) * x hjk.symm (-(t * r)) * x hik.symm (-t) * x hij (-r) =
      x hij.symm (s * t * (u⁻¹ : Rˣ)) * (h hik u * h hjk.symm u) * x hij (-(r * (u⁻¹ : Rˣ))) := by
  set T := h hik u * h hjk.symm u with hT
  -- `T` is `h_{ij}(u)` up to a central factor, so both act on the roots in the same way
  have hconj (g : SteinbergGroup R) : T * g = h hij u * g * (h hij u)⁻¹ * T := by
    rw [hT, h_mul_h_eq_steinbergSymbol_mul_h hij hik hjk.symm,
      ← mul_assoc _ (steinbergSymbol u u _ : SteinbergGroup R),
      ← (AlgebraicK2.commute_coe _ (h hij u * g * (h hij u)⁻¹)).eq]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hkj (a : R) : T * x hjk.symm a = x hjk.symm (a * u) * T := by
    rw [hconj, h_mul_x_mul_inv_kj hij hik hjk]
  have hik' (a : R) : T * x hik a = x hik (u * a) * T := by
    rw [hconj, h_mul_x_mul_inv_ik hij hik hjk]
  have hki (a : R) : T * x hik.symm a = x hik.symm (a * (u⁻¹ : Rˣ)) * T := by
    rw [hconj, h_mul_x_mul_inv_ki hij hik hjk]
  have hij' (a : R) : T * x hij a = x hij (u * a * u) * T := by
    rw [hconj, h_mul_x_mul_inv_ij hij hik hjk]
  have hmid : h hik u * x hik (-(r * s * (u⁻¹ : Rˣ))) * (x hjk (-s * (u⁻¹ : Rˣ)) * h hjk.symm u) =
      x hik (-(u * (r * s))) * x hjk (-s) * T := by
    have a₁ : -(u * (r * s)) = (u : R) * -(r * s * (u⁻¹ : Rˣ)) * u := by
      simp [mul_assoc]
    have a₂ : x hjk (-s) = h hik u * x hjk (-s * (u⁻¹ : Rˣ)) * (h hik u)⁻¹ := by
      rw [h_mul_x_mul_inv_kj hik hij hjk.symm, Units.inv_mul_cancel_right]
    rw [a₁, a₂, ← h_mul_x_mul_inv_ij hik hij hjk.symm, hT]
    simp only [mul_assoc, inv_mul_cancel_left]
  have word := x_word_eq_x_symm_mul_x hij hik hjk s (t * (u⁻¹ : Rˣ)) (u * (r * s)) (t * r)
  have hstr : s * (t * r) = 1 - u := by rw [hu, sub_sub_cancel]
  have a₂ : -(t * r - t * (u⁻¹ : Rˣ) * (u * (r * s)) * (t * r)) = -(t * r) * u := by
    have : t * (u⁻¹ : Rˣ) * (u * (r * s)) * (t * r) = t * r * (s * (t * r)) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [this, hstr, mul_sub, mul_one, sub_sub_cancel, neg_mul]
  have a₃ : -(u * (r * s) * (t * r)) + u * -r * u = u * -(r * (u⁻¹ : Rˣ)) * u := by
    have : u * (r * s) * (t * r) = u * r * (s * (t * r)) := by simp only [mul_assoc]
    rw [this, hstr]
    simp only [mul_sub, mul_one, mul_neg, neg_mul, mul_assoc, Units.inv_mul]
    abel
  rw [a₂, ← neg_mul t (Units.val _), ← mul_assoc s] at word
  rw [mul_assoc _ T, hij', ← a₃, x_add, ← mul_assoc _ _ T, ← mul_assoc (x hij.symm _), ← word]
  calc _ = x hjk s * x hik.symm (t * (u⁻¹ : Rˣ)) * (h hik u * x hik (-(r * s * (u⁻¹ : Rˣ))) *
        (x hjk (-s * (u⁻¹ : Rˣ)) * h hjk.symm u)) * x hjk.symm (t * r * (u⁻¹ : Rˣ)) *
        x hik (r * s) * x hjk.symm (-(t * r)) * x hik.symm (-t) * x hij (-r) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [hmid, ← mul_assoc _ _ T, mul_assoc _ T, hkj, Units.inv_mul_cancel_right, ← mul_assoc,
          mul_assoc _ T, hik', ← mul_assoc, mul_assoc _ T, hkj, ← mul_assoc, mul_assoc _ T, hki,
          ← mul_assoc, mul_assoc _ T, hij']
        simp only [mul_assoc]

/-- **The Dennis–Stein relation D3**: `⟨r, s t⟩ = ⟨r s, t⟩ ⟨t r, s⟩` when `1 - r s t` is a unit.
It is enough that the three symbols are defined, that is `r s t = s t r = t r s`; the elements
`r, s, t` need not commute pairwise. -/
theorem dennisSteinSymbol_mul_right {r s t : R} (hr : Commute r (s * t)) (ht : Commute (r * s) t)
    (hu : IsUnit (1 - r * (s * t))) :
    dennisSteinSymbol r (s * t) hr hu =
      dennisSteinSymbol (r * s) t ht (by rwa [mul_assoc]) *
        dennisSteinSymbol (t * r) s
          (by rw [commute_iff_eq, mul_assoc, ← ht.eq, mul_assoc, hr.eq, mul_assoc])
          (by rwa [mul_assoc, ← ht.eq, mul_assoc]) := by
  have h01 : (0 : ℕ) ≠ 1 := zero_ne_one
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have a₁ : r * s * t = r * (s * t) := mul_assoc _ _ _
  have a₂ : t * r * s = r * (s * t) := by rw [mul_assoc, ← ht.eq, mul_assoc]
  have a₃ : s * (t * r) = r * (s * t) := by rw [← mul_assoc, ← hr.eq]
  have hs : Commute (t * r) s := a₂.trans a₃.symm
  have h₁ : IsUnit (1 - r * s * t) := by rwa [a₁]
  have h₂ : IsUnit (1 - t * r * s) := by rwa [a₂]
  have h₂' : IsUnit (1 - -(t * r) * -s) := by rwa [neg_mul_neg]
  have hv₁ : h₁.unit = hu.unit := Units.ext (by simp only [IsUnit.unit_spec, a₁])
  have hv₂ : h₂.unit = hu.unit := Units.ext (by simp only [IsUnit.unit_spec, a₂])
  have hv₂' : h₂'.unit = hu.unit := Units.ext (by simp only [IsUnit.unit_spec, neg_mul_neg, a₂])
  have e₁ := x_neg_mul_x_symm_eq_dennisSteinSymbol_mul h02 ht h₁
  have e₂ := x_neg_mul_x_symm_eq_dennisSteinSymbol_mul h12.symm hs.neg_left.neg_right h₂'
  rw [hv₁] at e₁
  rw [hv₂', neg_neg, neg_mul (t * r), neg_neg] at e₂
  have key : (dennisSteinSymbol r (s * t) hr hu : SteinbergGroup R) * h h01 hu.unit =
      (dennisSteinSymbol (r * s) t ht h₁ *
        dennisSteinSymbol (-(t * r)) (-s) hs.neg_left.neg_right h₂' : AlgebraicK2 R) *
          (h h02 hu.unit * h h12.symm hu.unit) := by
    refine coe_dennisSteinSymbol_mul_h h01 hr hu _ ?_
    rw [← mul_inv_cancel_right (x h01 (-r) * x h01.symm (s * t)) (x h01 r), x_inv,
      x_neg_mul_x_symm_mul_x_eq h01 h02 h12, e₁, e₂,
      ← x_h_word_eq h01 h02 h12 (hu.unit_spec.trans (by rw [a₃])), Subgroup.coe_mul,
      ← (AlgebraicK2.commute_coe _ (x h12 s)).left_comm, mul_assoc (Subtype.val _) _ (_ * _),
      ← (AlgebraicK2.commute_coe _ (x h12 s * _)).left_comm]
    simp only [mul_assoc]
  rw [h_mul_h_eq_steinbergSymbol_mul_h h01 h02 h12.symm] at key
  have key' := mul_right_cancel (key.trans (mul_assoc _ _ _).symm)
  rw [← Subgroup.coe_mul, Subtype.val_inj] at key'
  have hneg := dennisSteinSymbol_units_mul_mul_steinbergSymbol hs h₂ (a := -1)
    (.neg_left (.one_left _)) (.neg_left (.one_left _))
  simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_mul, one_mul, hv₂] at hneg
  rw [key', ← hneg, mul_assoc, steinbergSymbol_self]

/-! ### The relations in the first entry -/

/-- The Dennis–Stein relation D2 in the first entry: `⟨r, t⟩ ⟨s, t⟩ = ⟨r + s - r s t, t⟩` when `t`
commutes with `r` and `s`, and `1 - r t` and `1 - s t` are units. -/
theorem dennisSteinSymbol_mul_dennisSteinSymbol_left {r s t : R} (hrt : Commute r t)
    (hst : Commute s t) (hr : IsUnit (1 - r * t)) (hs : IsUnit (1 - s * t)) :
    dennisSteinSymbol r t hrt hr * dennisSteinSymbol s t hst hs =
      dennisSteinSymbol (r + s - r * s * t)
        t ((hrt.add_left hst).sub_left ((hrt.mul_left hst).mul_left (.refl t)))
        (by
          rw [((hrt.add_left hst).sub_left ((hrt.mul_left hst).mul_left (.refl t))).eq,
            (hrt.mul_left hst).eq, ← mul_assoc, hrt.symm.one_sub_mul_add_sub, ← hrt.eq, ← hst.eq]
          exact hr.mul hs) := by
  rw [← inv_inj, mul_inv]
  simp only [dennisSteinSymbol_inv]
  rw [dennisSteinSymbol_mul_dennisSteinSymbol]
  congr 2
  rw [mul_assoc r, hst.eq, ← mul_assoc, hrt.eq]

/-- The Dennis–Stein relation D3 in the first entry: `⟨r s, t⟩ = ⟨s, t r⟩ ⟨r, s t⟩` when `1 - r s t`
is a unit. It is enough that the three symbols are defined, that is `r s t = s t r = t r s`. -/
theorem dennisSteinSymbol_mul_left {r s t : R} (hr : Commute r (s * t)) (ht : Commute (r * s) t)
    (hu : IsUnit (1 - r * s * t)) :
    dennisSteinSymbol (r * s) t ht hu =
      dennisSteinSymbol s (t * r)
          (by rw [commute_iff_eq, ← mul_assoc, ← hr.eq, ← mul_assoc, ht.eq, mul_assoc])
          (by rwa [← mul_assoc, ← hr.eq, ← mul_assoc]) *
        dennisSteinSymbol r (s * t) hr (by rwa [← mul_assoc]) := by
  rw [dennisSteinSymbol_mul_right hr ht, mul_left_comm, dennisSteinSymbol_mul_swap, mul_one]

/-! ### Symbols with an entry `1` -/

/-- The Dennis–Stein symbol `⟨r, 1⟩` is trivial. -/
@[simp]
theorem dennisSteinSymbol_one_right (r : R) (h : Commute r 1) (hu : IsUnit (1 - r * 1)) :
    dennisSteinSymbol r 1 h hu = 1 := by
  simpa using dennisSteinSymbol_mul_right (r := r) (s := 1) (t := 1) (by simp) (.one_right _)
    (by simpa using hu)

/-- The Dennis–Stein symbol `⟨1, s⟩` is trivial. -/
@[simp]
theorem dennisSteinSymbol_one_left (s : R) (h : Commute 1 s) (hu : IsUnit (1 - 1 * s)) :
    dennisSteinSymbol 1 s h hu = 1 := by
  rw [← inv_inj, dennisSteinSymbol_inv, dennisSteinSymbol_one_right, inv_one]

end Ring

end TauCeti
