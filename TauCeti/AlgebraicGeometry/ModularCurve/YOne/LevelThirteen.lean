/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-!
# The noncuspidal points of the model of `X₁(13)`

The modular curve `X₁(13)` has genus two, and a model over `ℚ` is the smooth projective
completion of the affine curve

`C : y² + (x³ + x² + 1) y = x² + x`.

This file proves the field-valued form of the identification of `C` with `X₁(13)` away from the
cusps, through the moduli map. Put `r = 1 - xy` and `s = 1 - xy / (y + 1)`. The pair

`(a, b) = (1 + s - rs, rs - r²s)` (`TauCeti.XOneThirteen.tateCoeffs`)

gives the Tate normal form `Y² + aXY + bY = X³ + bX²` with the point `(0, 0)`. Over a field `F`,
call a point `(x, y)` of `C` *noncuspidal* (`TauCeti.XOneThirteen.noncuspidal`) when this Tate
normal form is elliptic; then `y + 1 ≠ 0`. For `y + 1 ≠ 0` its discriminant is
`-x⁶y⁷(xy - 1)³(xy - y - 1)⁴ G(x, y) / (y + 1)⁷` with `G` of degree seven
(`TauCeti.XOneThirteen.tateNormalForm_Δ_tateCoeffs`). On a noncuspidal point, `(0, 0)` has exact
order `13`, and every Tate normal form with a point of exact order `13` arises from exactly one
noncuspidal point (`TauCeti.XOneThirteen.noncuspidalEquiv`). The inverse is given by rational
formulas (`TauCeti.XOneThirteen.ofTateCoeffs`): with `c = 1 - a`,

`x = (b + c)(c² + b + c) / (b(b + c) - c³)`  and  `y = (b(b + c) - c³) / (c(c² + b + c))`.

Composing with the description of the `F`-points of `Y₁(13)` by Tate normal forms
(`TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv`) identifies the morphisms
`Spec F ⟶ Y₁(13)` with the noncuspidal points of `C` over `F`
(`TauCeti.XOneThirteen.yOneThirteenPointsEquiv`).

The proof works in the coordinates `(r, s)` of Reichert and Kubert, in which the Tate normal form
has `1 - a = s(r - 1)` and `-b = rs(r - 1)`. For `r, s ∉ {0, 1}` and `r ≠ s` the multiples of
`P = (0, 0)` are

`2P = (rs(r - 1), rs²(r - 1)²)`, `3P = (s(r - 1), s(r - 1)²)`,
`4P = (r(r - 1), r²(r - 1)(s - 1))`, `5P = (rs(s - 1), rs²(r - s))`,

and `6P`, `7P` have the coordinates displayed in the proofs. Then `13P = 0` exactly when
`6P = -7P`, which is the vanishing of the polynomial `TauCeti.XOneThirteen.tateRelation r s`
(`TauCeti.XOneThirteen.thirteen_nsmul_eq_zero_iff`). Substituting `r = 1 - xy`,
`s = 1 - xy / (y + 1)` turns this polynomial into `-x³y⁵/(y + 1)⁴` times the equation of `C`.
Conversely, when `(0, 0)` has exact order `13`, two multiples `jP` and `kP` with `0 < j < k` and
`j + k < 13` have distinct `X`-coordinates, since `kP ≠ ±jP`; comparing `P`, `2P`, `3P`, `5P` and
`6P` in this way makes `r` and `s` well defined and nondegenerate.

## Main definitions

* `TauCeti.XOneThirteen.Equation x y`: the equation `y² + (x³ + x² + 1) y = x² + x`.
* `TauCeti.XOneThirteen.tateCoeffs x y`: the Tate normal form coefficients of `(x, y)`.
* `TauCeti.XOneThirteen.ofTateCoeffs p`: the inverse rational map.
* `TauCeti.XOneThirteen.tateRelation r s`: the equation of `X₁(13)` in the coordinates `(r, s)`.
* `TauCeti.XOneThirteen.noncuspidal F`: the noncuspidal points of `C` over `F`.
* `TauCeti.XOneThirteen.noncuspidalEquiv F`: the bijection between the noncuspidal points of `C`
  and the Tate normal forms with `(0, 0)` of exact order `13`.
* `TauCeti.XOneThirteen.yOneThirteenPointsEquiv K`: the bijection between the morphisms
  `Spec K ⟶ Y₁(13)` and the noncuspidal points of `C` over `K`.

## Main results

* `TauCeti.XOneThirteen.thirteen_nsmul_eq_zero_iff`: on the Tate normal form in the coordinates
  `(r, s)`, `13 • (0, 0) = 0` if and only if `tateRelation r s = 0`.
* `TauCeti.XOneThirteen.tateNormalForm_Δ_tateCoeffs`: the discriminant of the Tate normal form of
  `(x, y)`.
* `TauCeti.XOneThirteen.tateCoeffs_mem_tateNormalFormExactOrder`: at a noncuspidal point of `C`,
  `(0, 0)` has exact order `13`.
* `TauCeti.XOneThirteen.ofTateCoeffs_mem_noncuspidal`,
  `TauCeti.XOneThirteen.tateCoeffs_ofTateCoeffs`, `TauCeti.XOneThirteen.ofTateCoeffs_tateCoeffs`:
  the inverse map and the two round trips.

## References

* B. Mazur and J. Tate, *Points of order 13 on elliptic curves*, Invent. Math. 22 (1973), 41–49,
  §3.
* N. Bruin, M. Derickx and M. Stoll, *Torsion points on elliptic curves over number fields of
  small degree*, 2021, §3 (this model of `X₁(13)` and its rational cusps).
* A. V. Sutherland, *Optimized equations for X₁(N)*, tables of models of modular curves.
* M. A. Reichert, *Explicit determination of nontrivial torsion structures of elliptic curves over
  quadratic number fields*, Math. Comp. 46 (1986), 637–658 (the coordinates `(r, s)`).
* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237.
-/

public section

universe u

open WeierstrassCurve Affine

namespace TauCeti.XOneThirteen

variable {F : Type*} [Field F]

/-- The affine equation `y² + (x³ + x² + 1) y = x² + x` of the model of `X₁(13)`. -/
def Equation (x y : F) : Prop :=
  y ^ 2 + (x ^ 3 + x ^ 2 + 1) * y = x ^ 2 + x

theorem equation_iff {x y : F} : Equation x y ↔ y ^ 2 + (x ^ 3 + x ^ 2 + 1) * y = x ^ 2 + x :=
  Iff.rfl

/-- The coefficients `(a, b) = (1 + s - rs, rs - r²s)` of the Tate normal form
`Y² + aXY + bY = X³ + bX²` attached to `(x, y)`, where `r = 1 - xy` and `s = 1 - xy / (y + 1)`. -/
def tateCoeffs (x y : F) : F × F :=
  (1 + (1 - x * y / (y + 1)) - (1 - x * y) * (1 - x * y / (y + 1)),
    (1 - x * y) * (1 - x * y / (y + 1)) - (1 - x * y) ^ 2 * (1 - x * y / (y + 1)))

theorem tateCoeffs_def (x y : F) : tateCoeffs x y =
    (1 + (1 - x * y / (y + 1)) - (1 - x * y) * (1 - x * y / (y + 1)),
      (1 - x * y) * (1 - x * y / (y + 1)) - (1 - x * y) ^ 2 * (1 - x * y / (y + 1))) :=
  (rfl)

/-- The inverse of `tateCoeffs`: for `p = (a, b)` and `c = 1 - a`, the point
`((b + c)(c² + b + c) / (b(b + c) - c³), (b(b + c) - c³) / (c(c² + b + c)))`. In the coordinates
`r = -b / c`, `s = c / (r - 1)` it is `((1 - r)(s - 1) / (r - s), (r - s) / (s - 1))`. -/
def ofTateCoeffs (p : F × F) : F × F :=
  ((p.2 + (1 - p.1)) * ((1 - p.1) ^ 2 + p.2 + (1 - p.1)) /
      (p.2 * (p.2 + (1 - p.1)) - (1 - p.1) ^ 3),
    (p.2 * (p.2 + (1 - p.1)) - (1 - p.1) ^ 3) / ((1 - p.1) * ((1 - p.1) ^ 2 + p.2 + (1 - p.1))))

theorem ofTateCoeffs_def (p : F × F) : ofTateCoeffs p =
    ((p.2 + (1 - p.1)) * ((1 - p.1) ^ 2 + p.2 + (1 - p.1)) /
      (p.2 * (p.2 + (1 - p.1)) - (1 - p.1) ^ 3),
    (p.2 * (p.2 + (1 - p.1)) - (1 - p.1) ^ 3) / ((1 - p.1) * ((1 - p.1) ^ 2 + p.2 + (1 - p.1)))) :=
  (rfl)

/-- The equation of `X₁(13)` in the coordinates `(r, s)` of the Tate normal form with
`(a, b) = (1 + s - rs, rs - r²s)`: for `r, s ∉ {0, 1}` and `r ≠ s`, the point `(0, 0)` is killed
by `13` exactly when this polynomial vanishes (`thirteen_nsmul_eq_zero_iff`). -/
def tateRelation (r s : F) : F :=
  r ^ 3 - r ^ 2 * s ^ 4 + 5 * r ^ 2 * s ^ 3 - 9 * r ^ 2 * s ^ 2 + 4 * r ^ 2 * s - 2 * r ^ 2 -
    r * s ^ 3 + 6 * r * s ^ 2 - 3 * r * s + r - s ^ 3

theorem tateRelation_def (r s : F) : tateRelation r s =
    r ^ 3 - r ^ 2 * s ^ 4 + 5 * r ^ 2 * s ^ 3 - 9 * r ^ 2 * s ^ 2 + 4 * r ^ 2 * s - 2 * r ^ 2 -
      r * s ^ 3 + 6 * r * s ^ 2 - 3 * r * s + r - s ^ 3 :=
  (rfl)

variable (F) in
/-- The **noncuspidal points** of `y² + (x³ + x² + 1) y = x² + x` over `F`: the solutions whose
Tate normal form `tateCoeffs x y` is elliptic. Such a solution has `y + 1 ≠ 0`
(`snd_add_one_ne_zero_of_mem_noncuspidal`), so the division in `tateCoeffs` is genuine. -/
def noncuspidal : Set (F × F) :=
  {p | Equation p.1 p.2 ∧
    (WeierstrassCurve.tateNormalForm (tateCoeffs p.1 p.2).1 (tateCoeffs p.1 p.2).2).Δ ≠ 0}

theorem mem_noncuspidal_iff {p : F × F} : p ∈ noncuspidal F ↔ Equation p.1 p.2 ∧
    (WeierstrassCurve.tateNormalForm (tateCoeffs p.1 p.2).1 (tateCoeffs p.1 p.2).2).Δ ≠ 0 :=
  Iff.rfl

private theorem exists_eq_some_of_eq {W : WeierstrassCurve F} {Q : W.toAffine.Point}
    {x y x' y' : F} {h : W.toAffine.Nonsingular x' y'} (hQ : Q = .some x' y' h) (hx : x' = x)
    (hy : y' = y) : ∃ h : W.toAffine.Nonsingular x y, Q = .some x y h := by
  subst hx hy
  exact ⟨h, hQ⟩

section Multiples

variable [DecidableEq F]

/-- One step of the chain of multiples: adding `(0, 0)` to an affine multiple `(x, y)` with
`x ≠ 0`. -/
private theorem exists_succ_nsmul_eq_some {W : WeierstrassCurve F}
    {h₀ : W.toAffine.Nonsingular 0 0} {n : ℕ} {x y x' y' : F}
    (hn : ∃ h, n • Point.some 0 0 h₀ = .some x y h) (hx : x ≠ 0)
    (hx' : W.toAffine.addX x 0 (y / x) = x') (hy' : W.toAffine.addY x 0 y (y / x) = y') :
    ∃ h, (n + 1) • Point.some 0 0 h₀ = .some x' y' h := by
  obtain ⟨h, hn⟩ := hn
  rw [succ_nsmul, hn, Point.add_of_X_ne hx]
  refine exists_eq_some_of_eq rfl ?_ ?_
  · rwa [slope_of_X_ne hx, sub_zero, sub_zero]
  · rwa [slope_of_X_ne hx, sub_zero, sub_zero]

/-- Two affine multiples `j • P` and `k • P` with `j < k` and `j + k < addOrderOf P` have
distinct `X`-coordinates, since `k • P ≠ ±(j • P)`. -/
private theorem X_ne_of_add_lt_addOrderOf {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {j k : ℕ} (hjk : j < k) (hk : j + k < addOrderOf P)
    {x₁ y₁ x₂ y₂ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (hjP : j • P = .some x₁ y₁ h₁) (hkP : k • P = .some x₂ y₂ h₂) : x₁ ≠ x₂ := by
  intro hx
  rcases (Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with e | e <;> rw [← hjP, ← hkP] at e
  · exact hjk.ne (nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
      (by simp only [Set.mem_Iio]; omega) e)
  · exact nsmul_ne_zero_of_lt_addOrderOf (by omega) hk (by rw [add_nsmul, e, neg_add_cancel])

section General

variable {a b : F} {h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0}

private theorem two_nsmul_zero (hb : b ≠ 0) :
    ∃ h, 2 • Point.some 0 0 h₀ = .some (-b) (b * (a - 1)) h := by
  have hy : (0 : F) ≠ (tateNormalForm a b).toAffine.negY 0 0 := by
    simpa [negY] using hb
  rw [two_nsmul, Point.add_self_of_Y_ne hy]
  refine exists_eq_some_of_eq rfl ?_ ?_ <;>
    simp only [addX, addY, negAddY, negY, slope_of_Y_ne rfl hy, tateNormalForm_a₁,
      tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄] <;>
    field_simp <;> ring

private theorem three_nsmul_zero (hb : b ≠ 0) :
    ∃ h, 3 • Point.some 0 0 h₀ = .some (1 - a) (a - 1 - b) h :=
  exists_succ_nsmul_eq_some (two_nsmul_zero hb) (neg_ne_zero.mpr hb)
    (by simp only [addX, tateNormalForm_a₁, tateNormalForm_a₂]; field_simp; ring)
    (by simp only [addY, addX, negAddY, negY, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]; field_simp; ring)

end General

section RS

/-! ### The multiples of `(0, 0)` in the coordinates `(r, s)` -/

variable {a b r s : F} (ha : a = 1 + s - r * s) (hb : b = r * s - r ^ 2 * s)
  {h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0}
include ha hb

omit [DecidableEq F] ha h₀ in
private theorem b_ne_zero (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) : b ≠ 0 := by
  rw [hb, show r * s - r ^ 2 * s = -(r * s * (r - 1)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr hs) (sub_ne_zero.mpr hr1))

omit [DecidableEq F] h₀ in
private theorem Δ_eq :
    (tateNormalForm a b).Δ = r ^ 3 * s ^ 4 * (r - 1) ^ 5 *
      (r ^ 2 * s ^ 3 - 8 * r ^ 2 * s ^ 2 + 16 * r ^ 2 * s - 2 * r * s ^ 3 + 5 * r * s ^ 2 -
        20 * r * s + s ^ 3 + 3 * s ^ 2 + 3 * s + 1) := by
  subst ha hb
  rw [tateNormalForm_Δ]
  ring

private theorem three_nsmul_zero_rs (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) :
    ∃ h, 3 • Point.some 0 0 h₀ = .some (s * (r - 1)) (s * (r - 1) ^ 2) h := by
  obtain ⟨h, e⟩ := three_nsmul_zero (h₀ := h₀) (b_ne_zero hb hr hs hr1)
  exact exists_eq_some_of_eq e (by rw [ha]; ring) (by rw [ha, hb]; ring)

private theorem four_nsmul_zero (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) :
    ∃ h, 4 • Point.some 0 0 h₀ = .some (r * (r - 1)) (r ^ 2 * (r - 1) * (s - 1)) h := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  refine exists_succ_nsmul_eq_some (three_nsmul_zero_rs ha hb hr hs hr1)
    (mul_ne_zero hs hr1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃]
    field_simp
    ring

private theorem five_nsmul_zero (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) :
    ∃ h, 5 • Point.some 0 0 h₀ = .some (r * s * (s - 1)) (r * s ^ 2 * (r - s)) h := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  refine exists_succ_nsmul_eq_some (four_nsmul_zero ha hb hr hs hr1)
    (mul_ne_zero hr hr1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃]
    field_simp
    ring

private theorem six_nsmul_zero (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) (hs1 : s ≠ 1) :
    ∃ h, 6 • Point.some 0 0 h₀ = .some (s * (r - 1) * (r - s) / (s - 1) ^ 2)
      (s ^ 2 * (r - 1) ^ 2 * (r * s - 2 * r + 1) / (s - 1) ^ 3) h := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  refine exists_succ_nsmul_eq_some (five_nsmul_zero ha hb hr hs hr1)
    (mul_ne_zero (mul_ne_zero hr hs) hs1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃]
    field_simp
    ring

private theorem seven_nsmul_zero (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1) (hs1 : s ≠ 1)
    (hrs : r ≠ s) :
    ∃ h, 7 • Point.some 0 0 h₀ =
      .some (r * s * (r - 1) * (s - 1) * (r * s - 2 * r + 1) / (r - s) ^ 2)
        (r ^ 2 * s * (r - 1) ^ 2 * (s - 1) ^ 2 * (r - s ^ 2 + s - 1) / (r - s) ^ 3) h := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  refine exists_succ_nsmul_eq_some (six_nsmul_zero ha hb hr hs hr1 hs1)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hs hr1') hrs') (pow_ne_zero _ hs1')) ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃]
    field_simp
    ring

/-- `13 • (0, 0) = 6 • (0, 0) + 7 • (0, 0)` vanishes exactly when `tateRelation r s` does: the
differences of the coordinates of `6 • (0, 0)` and `-(7 • (0, 0))` are multiples of it. -/
private theorem thirteen_nsmul_zero_eq_zero_iff_of_ne (hr : r ≠ 0) (hs : s ≠ 0) (hr1 : r ≠ 1)
    (hs1 : s ≠ 1) (hrs : r ≠ s) : 13 • Point.some 0 0 h₀ = 0 ↔ tateRelation r s = 0 := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  obtain ⟨h₆, h6⟩ := six_nsmul_zero ha hb (h₀ := h₀) hr hs hr1 hs1
  obtain ⟨h₇, h7⟩ := seven_nsmul_zero ha hb (h₀ := h₀) hr hs hr1 hs1 hrs
  have hx : s * (r - 1) * (r - s) / (s - 1) ^ 2 -
      r * s * (r - 1) * (s - 1) * (r * s - 2 * r + 1) / (r - s) ^ 2 =
        s * (r - 1) * tateRelation r s / ((r - s) ^ 2 * (s - 1) ^ 2) := by
    rw [tateRelation]; field_simp; ring
  have hy : s ^ 2 * (r - 1) ^ 2 * (r * s - 2 * r + 1) / (s - 1) ^ 3 -
      (tateNormalForm a b).toAffine.negY
        (r * s * (r - 1) * (s - 1) * (r * s - 2 * r + 1) / (r - s) ^ 2)
        (r ^ 2 * s * (r - 1) ^ 2 * (s - 1) ^ 2 * (r - s ^ 2 + s - 1) / (r - s) ^ 3) =
        s ^ 2 * (r - 1) ^ 2 * (r * s - 2 * r + 1) * tateRelation r s /
          ((r - s) ^ 3 * (s - 1) ^ 3) := by
    subst ha hb
    simp only [negY, tateNormalForm_a₁, tateNormalForm_a₃]
    rw [tateRelation]; field_simp; ring
  rw [show (13 : ℕ) = 6 + 7 from rfl, add_nsmul, h6, h7]
  refine ⟨fun h ↦ ?_, fun h ↦ Point.add_of_Y_eq ?_ ?_⟩
  · rw [add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h
    rw [h.1, sub_self, eq_comm, div_eq_zero_iff] at hx
    simpa [hr1', hs, hrs', hs1'] using hx
  · rw [← sub_eq_zero, hx, h, mul_zero, zero_div]
  · rw [← sub_eq_zero, hy, h, mul_zero, zero_div]

omit [DecidableEq F] ha in
/-- Since `(0, 0)` is nonsingular, `b = -rs(r - 1)` is nonzero. -/
private theorem ne_of_nonsingular (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 := by
  have hb₀ : b ≠ 0 := by simpa using (nonsingular_zero.mp h₀).2
  rw [hb, show r * s - r ^ 2 * s = -(r * s * (r - 1)) by ring, neg_ne_zero] at hb₀
  simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hb₀
  exact ⟨hb₀.1.1, hb₀.1.2, hb₀.2⟩

/-- If `(0, 0)` has order `13`, then `s ≠ 1`, since `5 • (0, 0) ≠ ±(0, 0)`, and `r ≠ s`, since
`6 • (0, 0) ≠ ±(0, 0)`. -/
private theorem ne_of_addOrderOf (hP : addOrderOf (Point.some 0 0 h₀) = 13) :
    s ≠ 1 ∧ r ≠ s := by
  obtain ⟨hr, hs, hr1⟩ := ne_of_nonsingular hb h₀
  obtain ⟨h₅, h5⟩ := five_nsmul_zero ha hb (h₀ := h₀) hr hs hr1
  have hs1 : s ≠ 1 := fun h ↦ X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega)
    (one_nsmul _) h5 (by rw [h]; ring)
  obtain ⟨h₆, h6⟩ := six_nsmul_zero ha hb (h₀ := h₀) hr hs hr1 hs1
  exact ⟨hs1, fun h ↦ X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega)
    (one_nsmul _) h6 (by rw [h]; ring)⟩

private theorem thirteen_nsmul_zero_eq_zero_iff_of_eq :
    13 • Point.some 0 0 h₀ = 0 ↔ tateRelation r s = 0 := by
  obtain ⟨hr, hs, hr1⟩ := ne_of_nonsingular hb h₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Fact (Nat.Prime 13) := ⟨by decide⟩
    obtain ⟨hs1, hrs⟩ := ne_of_addOrderOf ha hb (addOrderOf_eq_prime h (Point.some_ne_zero h₀))
    exact (thirteen_nsmul_zero_eq_zero_iff_of_ne ha hb hr hs hr1 hs1 hrs).mp h
  · -- on the lines `s = 1` and `r = s` the relation is `(r - 1)³` and `-s(s - 1)⁵`
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [show tateRelation r 1 = (r - 1) ^ 3 by rw [tateRelation]; ring] at h
      exact hr1 (sub_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp h))
    have hrs : r ≠ s := by
      rintro rfl
      rw [show tateRelation r r = -(r * (r - 1) ^ 5) by rw [tateRelation]; ring, neg_eq_zero,
        mul_eq_zero, pow_eq_zero_iff (by norm_num), sub_eq_zero] at h
      exact h.elim hr hr1
    exact (thirteen_nsmul_zero_eq_zero_iff_of_ne ha hb hr hs hr1 hs1 hrs).mpr h

end RS

/-- If `(0, 0)` has exact order `13` on the Tate normal form with coefficients `(a, b)`, then
`1 - a ≠ 0` and `b + (1 - a) ≠ 0`: the first since `3 • (0, 0) ≠ ±(0, 0)`, the second since
`3 • (0, 0) ≠ ±(2 • (0, 0))`. -/
private theorem sub_ne_zero_of_addOrderOf {a b : F} (hb : b ≠ 0)
    (hP : addOrderOf (Point.some 0 0 (nonsingular_tateNormalForm_zero a hb)) = 13) :
    1 - a ≠ 0 ∧ b + (1 - a) ≠ 0 := by
  obtain ⟨h₂, h2⟩ := two_nsmul_zero (h₀ := nonsingular_tateNormalForm_zero a hb) hb
  obtain ⟨h₃, h3⟩ := three_nsmul_zero (h₀ := nonsingular_tateNormalForm_zero a hb) hb
  refine ⟨(X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega) (one_nsmul _) h3).symm,
    fun h ↦ X_ne_of_add_lt_addOrderOf (by norm_num) (by omega) h2 h3 ?_⟩
  linear_combination -h

omit [DecidableEq F] in
/-- The coordinates `r = -b / c` and `s = c / (r - 1)`, for `c = 1 - a`, of a Tate normal form with
`b ≠ 0`, `c ≠ 0` and `b + c ≠ 0`. -/
private theorem exists_rs {a b : F} (hb : b ≠ 0) (hc : 1 - a ≠ 0) (hbc : b + (1 - a) ≠ 0) :
    ∃ r s : F, a = 1 + s - r * s ∧ b = r * s - r ^ 2 * s ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 := by
  have hr1 : -b / (1 - a) - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (by rw [← neg_add']; exact neg_ne_zero.mpr hbc) hc
  have hsr : (1 - a) / (-b / (1 - a) - 1) * (-b / (1 - a) - 1) = 1 - a :=
    div_mul_cancel₀ _ hr1
  have hrc : -b / (1 - a) * (1 - a) = -b := div_mul_cancel₀ _ hc
  exact ⟨-b / (1 - a), (1 - a) / (-b / (1 - a) - 1), by linear_combination hsr,
    by linear_combination -b / (1 - a) * hsr + hrc, div_ne_zero (neg_ne_zero.mpr hb) hc,
    div_ne_zero hc hr1, sub_ne_zero.mp hr1⟩

/-- The `(r, s)` coordinates of a Tate normal form with `(0, 0)` of exact order `13`. -/
private theorem exists_rs_of_mem {p : F × F}
    (hp : p ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 13) :
    ∃ r s : F, p.1 = 1 + s - r * s ∧ p.2 = r * s - r ^ 2 * s ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 ∧ s ≠ 1 ∧
      r ≠ s ∧ tateRelation r s = 0 := by
  obtain ⟨hb, hX⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hp
  rw [PointedWeierstrassCurve.tateNormalForm_def, PointedWeierstrassCurve.mem_exactOrder_iff]
    at hX
  obtain ⟨-, hP⟩ := hX
  obtain ⟨a, b⟩ := p
  dsimp only at hb hP ⊢
  obtain ⟨hc, hbc⟩ := sub_ne_zero_of_addOrderOf hb hP
  obtain ⟨r, s, ha, hb', hr0, hs0, hr1⟩ := exists_rs hb hc hbc
  obtain ⟨hs1, hrs⟩ := ne_of_addOrderOf ha hb' hP
  exact ⟨r, s, ha, hb', hr0, hs0, hr1, hs1, hrs,
    (thirteen_nsmul_zero_eq_zero_iff_of_eq ha hb').mp (hP ▸ addOrderOf_nsmul_eq_zero _)⟩

end Multiples

section Coordinates

/-- At a noncuspidal point `(x, y)`, the coordinates `r = 1 - xy` and `s = 1 - xy / (y + 1)`
are nondegenerate and satisfy `tateRelation r s = 0`. -/
private theorem rs_of_mem_noncuspidal {x y : F} (hp : (x, y) ∈ noncuspidal F) :
    x ≠ 0 ∧ y ≠ 0 ∧ y + 1 ≠ 0 ∧ 1 - x * y ≠ 0 ∧ 1 - x * y / (y + 1) ≠ 0 ∧ 1 - x * y ≠ 1 ∧
      1 - x * y / (y + 1) ≠ 1 ∧ 1 - x * y ≠ 1 - x * y / (y + 1) ∧
      tateRelation (1 - x * y) (1 - x * y / (y + 1)) = 0 := by
  obtain ⟨hC, hΔ⟩ := hp
  dsimp only at hC hΔ
  rw [Δ_eq (a := (tateCoeffs x y).1) (b := (tateCoeffs x y).2) (r := 1 - x * y)
    (s := 1 - x * y / (y + 1)) rfl rfl] at hΔ
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    not_or] at hΔ
  obtain ⟨⟨⟨hr, hs⟩, hr1⟩, -⟩ := hΔ
  have hxy : x * y ≠ 0 := fun h ↦ hr1 (by rw [h]; ring)
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  -- on the line `y = -1` the curve has only the points `x = 0` and `x = -1`, where `xy = 0`
  -- and `1 - xy = 0`
  have hy1 : y + 1 ≠ 0 := by
    intro h
    rw [equation_iff, eq_neg_of_add_eq_zero_left h] at hC
    have : x * (x + 1) ^ 2 = 0 := by linear_combination -hC
    rcases mul_eq_zero.mp this with h' | h'
    · exact hx h'
    · exact hr (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left
        (pow_eq_zero_iff two_ne_zero |>.mp h')]; ring)
  refine ⟨hx, hy, hy1, hr, hs, fun h ↦ hr1 (by rw [h]; ring),
    fun h ↦ div_ne_zero hxy hy1 (by linear_combination -h), fun h ↦ ?_, ?_⟩
  · have h' := sub_eq_zero.mpr h
    rw [show 1 - x * y - (1 - x * y / (y + 1)) = -(x * y ^ 2 / (y + 1)) by field_simp; ring,
      neg_eq_zero] at h'
    exact div_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hy)) hy1 h'
  · rw [equation_iff, ← sub_eq_zero] at hC
    calc _ = -(x ^ 3 * y ^ 5) * (y ^ 2 + (x ^ 3 + x ^ 2 + 1) * y - (x ^ 2 + x)) / (y + 1) ^ 4 := by
          rw [tateRelation]; field_simp; ring
      _ = 0 := by rw [hC, mul_zero, zero_div]

/-- The point `ofTateCoeffs (1 + s - rs, rs - r²s)` is
`((1 - r)(s - 1) / (r - s), (r - s) / (s - 1))`. -/
private theorem ofTateCoeffs_eq {r s : F} (hs : s ≠ 0) (hr1 : r ≠ 1) (hs1 : s ≠ 1)
    (hrs : r ≠ s) :
    ofTateCoeffs (1 + s - r * s, r * s - r ^ 2 * s) =
      ((1 - r) * (s - 1) / (r - s), (r - s) / (s - 1)) := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have h₁ : 1 - (1 + s - r * s) = s * (r - 1) := by ring
  have h₂ : r * s - r ^ 2 * s + s * (r - 1) = -(s * (r - 1) ^ 2) := by ring
  have h₃ : (s * (r - 1)) ^ 2 + (r * s - r ^ 2 * s) + s * (r - 1) =
      s * (r - 1) ^ 2 * (s - 1) := by ring
  have h₄ : (r * s - r ^ 2 * s) * -(s * (r - 1) ^ 2) - (s * (r - 1)) ^ 3 =
      s ^ 2 * (r - 1) ^ 3 * (r - s) := by ring
  simp only [ofTateCoeffs, h₁, h₂, h₃, h₄, Prod.mk.injEq]
  constructor
  · field_simp; ring
  · field_simp

/-- The Tate coefficients of the point `((1 - r)(s - 1) / (r - s), (r - s) / (s - 1))` are
`(1 + s - rs, rs - r²s)`. -/
private theorem tateCoeffs_eq {r s : F} (hr1 : r ≠ 1) (hs1 : s ≠ 1) (hrs : r ≠ s) :
    tateCoeffs ((1 - r) * (s - 1) / (r - s)) ((r - s) / (s - 1)) =
      (1 + s - r * s, r * s - r ^ 2 * s) := by
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hxy : (1 - r) * (s - 1) / (r - s) * ((r - s) / (s - 1)) = 1 - r := by
    field_simp
  have hy1 : (r - s) / (s - 1) + 1 = (r - 1) / (s - 1) := by
    field_simp; ring
  have hs' : (1 - r) / ((r - 1) / (s - 1)) = 1 - s := by
    field_simp; ring
  simp only [tateCoeffs, hxy, hy1, hs', sub_sub_cancel]

/-- The point `((1 - r)(s - 1) / (r - s), (r - s) / (s - 1))` lies on the curve when
`tateRelation r s = 0`: the difference of the two sides of its equation is
`(r - 1) tateRelation r s / ((r - s)² (s - 1)²)`. -/
private theorem equation_of_rs {r s : F} (hs1 : s ≠ 1) (hrs : r ≠ s) (h : tateRelation r s = 0) :
    Equation ((1 - r) * (s - 1) / (r - s)) ((r - s) / (s - 1)) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  rw [equation_iff, ← sub_eq_zero]
  calc _ = (r - 1) * tateRelation r s / ((r - s) ^ 2 * (s - 1) ^ 2) := by
        rw [tateRelation]; field_simp; ring
    _ = 0 := by rw [h, mul_zero, zero_div]

end Coordinates

/-- A noncuspidal point `(x, y)` has `y + 1 ≠ 0`: on the line `y = -1` the curve has only the
points `(0, -1)` and `(-1, -1)`, whose Tate normal forms are singular. -/
theorem snd_add_one_ne_zero_of_mem_noncuspidal {p : F × F} (hp : p ∈ noncuspidal F) :
    p.2 + 1 ≠ 0 :=
  (rs_of_mem_noncuspidal hp).2.2.1

/-- The **discriminant of the Tate normal form of `(x, y)`**: for `y + 1 ≠ 0` it is
`-x⁶y⁷(xy - 1)³(xy - y - 1)⁴ G(x, y) / (y + 1)⁷` with `G` of degree seven. In the coordinates
`r = 1 - xy`, `s = 1 - xy / (y + 1)` the factors `xy`, `xy - 1` and `xy - y - 1` are `1 - r`, `-r`
and `-(y + 1) s`. -/
theorem tateNormalForm_Δ_tateCoeffs {x y : F} (hy : y + 1 ≠ 0) :
    (tateNormalForm (tateCoeffs x y).1 (tateCoeffs x y).2).Δ =
      -(x ^ 6 * y ^ 7 * (x * y - 1) ^ 3 * (x * y - y - 1) ^ 4 *
        (x ^ 4 * y ^ 3 + 5 * x ^ 3 * y ^ 3 + 5 * x ^ 3 * y ^ 2 + 3 * x ^ 2 * y ^ 3 -
          5 * x ^ 2 * y ^ 2 - 8 * x ^ 2 * y - 9 * x * y ^ 3 - 17 * x * y ^ 2 - 7 * x * y + x +
          y ^ 2 + 2 * y + 1)) / (y + 1) ^ 7 := by
  rw [Δ_eq (a := (tateCoeffs x y).1) (b := (tateCoeffs x y).2) (r := 1 - x * y)
    (s := 1 - x * y / (y + 1)) rfl rfl]
  field_simp
  ring

/-- `ofTateCoeffs` recovers a point `(x, y)` from its Tate coefficients, provided `x`, `y`,
`y + 1` and `y + 1 - xy` are nonzero. The curve equation is not needed. -/
theorem ofTateCoeffs_tateCoeffs {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hy1 : y + 1 ≠ 0)
    (hs : y + 1 ≠ x * y) : ofTateCoeffs (tateCoeffs x y) = (x, y) := by
  have hs' : 1 - x * y / (y + 1) ≠ 0 := by
    rw [one_sub_div hy1]; exact div_ne_zero (sub_ne_zero.mpr hs) hy1
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hrs : 1 - x * y - (1 - x * y / (y + 1)) = -(x * y ^ 2 / (y + 1)) := by
    field_simp; ring
  have hrs' : -(x * y ^ 2 / (y + 1)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hy)) hy1)
  rw [tateCoeffs, ofTateCoeffs_eq hs' (fun h ↦ hxy (by linear_combination -h))
    (fun h ↦ div_ne_zero hxy hy1 (by linear_combination -h))
    (fun h ↦ hrs' (by rw [← hrs, h, sub_self])), hrs,
    show 1 - (1 - x * y) = x * y by ring, show 1 - x * y / (y + 1) - 1 = -(x * y / (y + 1)) by ring]
  ext <;> dsimp only <;> field_simp

section Points

variable [DecidableEq F]

/-- **The `13`-division relation in the coordinates `(r, s)`.** On the Tate normal form
`Y² + aXY + bY = X³ + bX²` with `(a, b) = (1 + s - rs, rs - r²s)`, on which `(0, 0)` is
nonsingular, the point `(0, 0)` is killed by `13` exactly when `tateRelation r s = 0`. -/
theorem thirteen_nsmul_eq_zero_iff {r s : F}
    {h₀ : (tateNormalForm (1 + s - r * s) (r * s - r ^ 2 * s)).toAffine.Nonsingular 0 0} :
    13 • Point.some 0 0 h₀ = 0 ↔ tateRelation r s = 0 :=
  thirteen_nsmul_zero_eq_zero_iff_of_eq rfl rfl

/-- **The moduli map of the model of `X₁(13)`.** At a noncuspidal point `(x, y)`, the point
`(0, 0)` has exact order `13` on the elliptic Tate normal form with coefficients
`tateCoeffs x y`. -/
theorem tateCoeffs_mem_tateNormalFormExactOrder {x y : F} (hp : (x, y) ∈ noncuspidal F) :
    tateCoeffs x y ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 13 := by
  obtain ⟨-, -, -, hr, hs, hr1, -, -, hG⟩ := rs_of_mem_noncuspidal hp
  have hb := b_ne_zero (b := (tateCoeffs x y).2) rfl hr hs hr1
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mpr ⟨hb, ?_⟩
  rw [PointedWeierstrassCurve.tateNormalForm_def, PointedWeierstrassCurve.mem_exactOrder_iff]
  exact ⟨⟨isUnit_iff_ne_zero.mpr hp.2⟩,
    addOrderOf_eq_prime ((thirteen_nsmul_zero_eq_zero_iff_of_eq (a := (tateCoeffs x y).1)
      (b := (tateCoeffs x y).2) rfl rfl).mpr hG) (Point.some_ne_zero _)⟩

/-- The inverse map sends a Tate normal form with `(0, 0)` of exact order `13` to a noncuspidal
point of `y² + (x³ + x² + 1) y = x² + x`. -/
theorem ofTateCoeffs_mem_noncuspidal {p : F × F}
    (hp : p ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 13) :
    ofTateCoeffs p ∈ noncuspidal F := by
  obtain ⟨r, s, ha, hb, -, hs, hr1, hs1, hrs, hG⟩ := exists_rs_of_mem hp
  have hΔ := PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder hp
  obtain ⟨a, b⟩ := p
  dsimp only at ha hb hΔ
  subst ha hb
  rw [ofTateCoeffs_eq hs hr1 hs1 hrs]
  refine ⟨equation_of_rs hs1 hrs hG, ?_⟩
  dsimp only
  rw [tateCoeffs_eq hr1 hs1 hrs]
  exact hΔ.ne_zero

/-- A Tate normal form with `(0, 0)` of exact order `13` is the Tate normal form of the point
`ofTateCoeffs p`. -/
theorem tateCoeffs_ofTateCoeffs {p : F × F}
    (hp : p ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 13) :
    tateCoeffs (ofTateCoeffs p).1 (ofTateCoeffs p).2 = p := by
  obtain ⟨r, s, ha, hb, -, hs, hr1, hs1, hrs, -⟩ := exists_rs_of_mem hp
  obtain ⟨a, b⟩ := p
  dsimp only at ha hb
  subst ha hb
  rw [ofTateCoeffs_eq hs hr1 hs1 hrs]
  exact tateCoeffs_eq hr1 hs1 hrs

variable (F) in
/-- **The noncuspidal points of the model of `X₁(13)`.** Over a field `F`, `tateCoeffs` is a
bijection from the noncuspidal points of `y² + (x³ + x² + 1) y = x² + x` to the pairs `(a, b)`
for which `Y² + aXY + bY = X³ + bX²` is elliptic and `(0, 0)` has exact order `13`, with inverse
`ofTateCoeffs`. -/
noncomputable def noncuspidalEquiv :
    noncuspidal F ≃ PointedWeierstrassCurve.tateNormalFormExactOrder F 13 where
  toFun p := ⟨tateCoeffs p.val.1 p.val.2, tateCoeffs_mem_tateNormalFormExactOrder p.property⟩
  invFun p := ⟨ofTateCoeffs p.val, ofTateCoeffs_mem_noncuspidal p.property⟩
  left_inv p := by
    obtain ⟨hx, hy, hy1, -, hs, -⟩ := rs_of_mem_noncuspidal p.property
    refine Subtype.ext (ofTateCoeffs_tateCoeffs hx hy hy1 fun h ↦ hs ?_)
    rw [h]; field_simp [hy1]; ring
  right_inv p := Subtype.ext (tateCoeffs_ofTateCoeffs p.property)

@[simp]
theorem coe_noncuspidalEquiv_apply (p : noncuspidal F) :
    (noncuspidalEquiv F p : F × F) = tateCoeffs p.val.1 p.val.2 :=
  (rfl)

@[simp]
theorem coe_noncuspidalEquiv_symm_apply
    (p : PointedWeierstrassCurve.tateNormalFormExactOrder F 13) :
    ((noncuspidalEquiv F).symm p : F × F) = ofTateCoeffs p.val :=
  (rfl)

end Points

section YOne

open CategoryTheory _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.UniversalTate

variable (K : Type u) [Field K] [DecidableEq K]

/-- **The `K`-points of `Y₁(13)`.** For a field `K`, the morphisms `Spec K ⟶ Y₁(13)` correspond to
the noncuspidal points of `y² + (x³ + x² + 1) y = x² + x` over `K`: compose the description of
these morphisms by Tate normal forms of exact order `13` with `noncuspidalEquiv`. -/
noncomputable def yOneThirteenPointsEquiv : (Spec (.of K) ⟶ yOne.{u} 13) ≃ noncuspidal K :=
  (yOnePointsEquiv K 13).trans (noncuspidalEquiv K).symm

variable {K}

@[simp]
theorem coe_yOneThirteenPointsEquiv_apply (f : Spec (.of K) ⟶ yOne.{u} 13) :
    (yOneThirteenPointsEquiv K f : K × K) = ofTateCoeffs (yOnePointsEquiv K 13 f : K × K) :=
  (rfl)

/-- The Tate coefficients of the point of the curve attached to `f : Spec K ⟶ Y₁(13)` are the
coefficients `(a, b)` of `f`. -/
theorem tateCoeffs_yOneThirteenPointsEquiv (f : Spec (.of K) ⟶ yOne.{u} 13) :
    tateCoeffs (yOneThirteenPointsEquiv K f : K × K).1 (yOneThirteenPointsEquiv K f : K × K).2 =
      yOnePointsEquiv K 13 f :=
  congrArg Subtype.val ((noncuspidalEquiv K).apply_symm_apply (yOnePointsEquiv K 13 f))

end YOne

end TauCeti.XOneThirteen
