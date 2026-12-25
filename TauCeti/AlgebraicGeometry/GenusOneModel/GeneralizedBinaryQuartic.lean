/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.WeierstrassCurve
public import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize

/-!
# Genus-one models of degree two and their invariants

A genus-one model of degree two over a commutative ring `R` is a generalized binary quartic
`(P, Q)`, with `P = l x² + m xz + n z²` and `Q = a x⁴ + b x³z + c x²z² + d xz³ + e z⁴`, defining
`y² + P(x, z) y = Q(x, z)` in the weighted projective plane `ℙ(1, 1, 2)`. Dehomogenized at `z = 1`
these are the genus-one hyperelliptic models `y² + h(x) y = f(x)` of
`TauCeti.HyperellipticCurve.Model R 1`, with `h = P(x, 1)` and `f = Q(x, 1)`, and the group
`𝒢₂(R)` acting on them is the group `TauCeti.HyperellipticCurve.CoordChange R 1` of changes of
coordinates `(M, e, t)`: in Fisher's notation `[μ, r, N]` this is `M = Nᵀ`, `e = μ⁻¹` and `t = r`.

This file adds the determinant character `(M, e, t) ↦ e⁻¹ det M` of `𝒢₂` (Fisher's `μ det N`) and
the invariants `c₄`, `c₆` of a model. Completing the square turns `y² + P y = Q` into
`w² = P² + 4Q`, and

* `c₄(P, Q) = I(P² + 4Q)`,
* `c₆(P, Q) = J(P² + 4Q) / 2`,

where `I`, `J` are the classical invariants of a binary quartic (`TauCeti.BinaryQuartic.invI`,
`TauCeti.BinaryQuartic.invJ`). The division by `2` is exact: the coefficients of `x³z` and `xz³`
in `P² + 4Q` are even, and `c₆` is an explicit integral polynomial in `l, m, n, a, b, c, d, e`, so
it is defined over every commutative ring. The discriminant is the hyperelliptic discriminant
`TauCeti.HyperellipticCurve.Model.Δ`, and `c₄³ - c₆² = 1728 Δ`. The three invariants are relative
invariants of weights `4`, `6` and `12` for the determinant character, and they restrict to
Mathlib's `c₄`, `c₆` and `Δ` on the model of a Weierstrass curve and to `2⁴ I`, `2⁵ J` and `2⁴ Δ`
on the model `y² = g(x, z)` of a binary quartic `g`. Finally, each `γ ∈ GL₂(R)` gives the
determinant-one change of coordinates `(γᵀ, det γ, 0)`, which acts on the models `(0, g)` by the
twisted action `γ ⋆ g = (det γ)⁻² (γ · g)` of binary quartics
(`TauCeti.BinaryQuartic.twistedSMul`).

## Main definitions

* `TauCeti.HyperellipticCurve.CoordChange.det`: the determinant character `(M, e, t) ↦ e⁻¹ det M`
  of the changes of coordinates of genus one.
* `TauCeti.HyperellipticCurve.Model.quarticForm`: the binary quartic `P² + 4Q` of a genus-one
  model.
* `TauCeti.HyperellipticCurve.Model.c₄`, `TauCeti.HyperellipticCurve.Model.c₆`: the invariants of
  a genus-one model.
* `TauCeti.HyperellipticCurve.Model.ofBinaryQuartic`: the model `y² = g(x, z)` of a binary quartic.
* `TauCeti.HyperellipticCurve.CoordChange.ofGL`: the monoid hom `γ ↦ (γᵀ, det γ, 0)` from
  `GL₂(R)` to the changes of coordinates of genus one.

## Main results

* `TauCeti.HyperellipticCurve.Model.two_mul_c₆`: `2 c₆ = J(P² + 4Q)`.
* `TauCeti.HyperellipticCurve.Model.c_relation`: `c₄³ - c₆² = 1728 Δ`, in every
  characteristic.
* `TauCeti.HyperellipticCurve.CoordChange.c₄_smul`,
  `TauCeti.HyperellipticCurve.CoordChange.c₆_smul`,
  `TauCeti.HyperellipticCurve.CoordChange.Δ_smul_eq_det_pow`: the invariants have weights `4`, `6`
  and `12`.
* `TauCeti.HyperellipticCurve.Model.c₄_ofWeierstrass`,
  `TauCeti.HyperellipticCurve.Model.c₆_ofWeierstrass`: on Weierstrass models they are Mathlib's
  invariants; with `TauCeti.HyperellipticCurve.Model.Δ_ofWeierstrass` this pins the normalization.
* `TauCeti.HyperellipticCurve.Model.c₄_ofBinaryQuartic`,
  `TauCeti.HyperellipticCurve.Model.c₆_ofBinaryQuartic`,
  `TauCeti.HyperellipticCurve.Model.Δ_ofBinaryQuartic`: `c₄(0, g) = 2⁴ I(g)`,
  `c₆(0, g) = 2⁵ J(g)` and `Δ(0, g) = 2⁴ Δ(g)`.
* `TauCeti.HyperellipticCurve.CoordChange.det_scalar`,
  `TauCeti.HyperellipticCurve.CoordChange.det_ofVariableChange`: the central scalar triples have
  determinant one, and Mathlib's variable change `(u, r, s, t)` has determinant `u⁻¹`.
* `TauCeti.HyperellipticCurve.CoordChange.det_ofGL`,
  `TauCeti.HyperellipticCurve.CoordChange.ofGL_smul_ofBinaryQuartic`: the changes of coordinates
  `(γᵀ, det γ, 0)` have determinant one and send the model `(0, g)` to `(0, γ ⋆ g)`.

## Implementation notes

The weight of `c₆` and the relation `c₄³ - c₆² = 1728 Δ` are first proved over a domain of
characteristic zero, where they follow from the corresponding facts for `J` after cancelling a
power of `2`, and then specialised from the polynomial ring over `ℤ` in all the coefficients,
which reaches characteristic `2` as well.

## References

* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings
  of elliptic curves*, Algebra Number Theory 4 (2010), 763–820, Definition 2.1 and §2.
* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §§3–4.
-/

public section

open Polynomial
open scoped Matrix

namespace TauCeti.HyperellipticCurve

/-! ### The determinant character -/

namespace CoordChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **determinant character** `(M, e, t) ↦ e⁻¹ det M` of the changes of coordinates of genus
one, Fisher's character `[μ, r, N] ↦ μ det N` of `𝒢₂`. The invariants `c₄`, `c₆` and `Δ` of a
genus-one model are relative invariants of weights `4`, `6` and `12` for it
(`CoordChange.c₄_smul`, `CoordChange.c₆_smul`, `CoordChange.Δ_smul_eq_det_pow`). -/
noncomputable def det : CoordChange R 1 →* Rˣ where
  toFun γ := γ.e⁻¹ * Matrix.GeneralLinearGroup.det γ.M
  map_one' := by simp
  map_mul' γ₁ γ₂ := by
    simp only [mul_e, mul_M, mul_inv, map_mul]
    rw [mul_comm (Matrix.GeneralLinearGroup.det γ₂.M)]
    exact mul_mul_mul_comm _ _ _ _

theorem det_apply (γ : CoordChange R 1) : det γ = γ.e⁻¹ * Matrix.GeneralLinearGroup.det γ.M :=
  (rfl)

@[simp]
theorem coe_det (γ : CoordChange R 1) :
    (det γ : R) = ((γ.e⁻¹ : Rˣ) : R) * (γ.M : Matrix (Fin 2) (Fin 2) R).det := by
  simp [det_apply]

/-- The central scalar triples `(λ, λ², 0)` have determinant one. -/
@[simp]
theorem det_scalar (l : Rˣ) : det (scalar l : CoordChange R 1) = 1 := by
  simp [det_apply, Matrix.GeneralLinearGroup.det_scalar]

/-- The determinant character commutes with ring homomorphisms. -/
@[simp]
theorem det_map (φ : R →+* S) (γ : CoordChange R 1) : det (map φ γ) = Units.map φ (det γ) := by
  ext
  simp [det_apply, RingHom.map_det]

/-- Mathlib's variable change `(u, r, s, t)` of Weierstrass curves has determinant `u⁻¹` as a change
of coordinates of genus one. -/
@[simp]
theorem det_ofVariableChange (γ : WeierstrassCurve.VariableChange R) :
    det (ofVariableChange γ) = γ.u⁻¹ := by
  have h : (γ.u ^ 3)⁻¹ * γ.u ^ 2 = γ.u⁻¹ := by group
  ext
  rw [← h]
  simp [det_apply, Matrix.det_fin_two]

/-- The hyperelliptic involution `(1, -1, -h)` has determinant `-1`. -/
@[simp]
theorem det_involution (W : Model R 1) : det W.involution = -1 := by
  simp [det_apply]

end CoordChange

/-! ### The binary quartic `P² + 4Q` and the invariants -/

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem f_eq (W : Model R 1) : W.f = C (W.f.coeff 4) * X ^ 4 + C (W.f.coeff 3) * X ^ 3 +
    C (W.f.coeff 2) * X ^ 2 + C (W.f.coeff 1) * X + C (W.f.coeff 0) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' W.f (n := 5) (by have := W.natDegree_f_le; omega)]
  simp [Finset.sum_range_succ]
  ring

private theorem h_eq (W : Model R 1) :
    W.h = C (W.h.coeff 2) * X ^ 2 + C (W.h.coeff 1) * X + C (W.h.coeff 0) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' W.h (n := 3) (by have := W.natDegree_h_le; omega)]
  simp [Finset.sum_range_succ]
  ring

/-- The binary quartic `P² + 4Q` of the genus-one model `y² + P(x, z) y = Q(x, z)`, in descending
`x`-degree. Its dehomogenization is the Weierstrass form `h² + 4f` of the model
(`Model.dehomogenize_quarticForm`). -/
noncomputable def quarticForm (W : Model R 1) : BinaryQuartic R :=
  ![4 * W.f.coeff 4 + W.h.coeff 2 ^ 2, 4 * W.f.coeff 3 + 2 * W.h.coeff 2 * W.h.coeff 1,
    4 * W.f.coeff 2 + W.h.coeff 1 ^ 2 + 2 * W.h.coeff 2 * W.h.coeff 0,
    4 * W.f.coeff 1 + 2 * W.h.coeff 1 * W.h.coeff 0, 4 * W.f.coeff 0 + W.h.coeff 0 ^ 2]

@[simp]
theorem quarticForm_zero (W : Model R 1) :
    W.quarticForm 0 = 4 * W.f.coeff 4 + W.h.coeff 2 ^ 2 :=
  (rfl)

@[simp]
theorem quarticForm_one (W : Model R 1) :
    W.quarticForm 1 = 4 * W.f.coeff 3 + 2 * W.h.coeff 2 * W.h.coeff 1 :=
  (rfl)

@[simp]
theorem quarticForm_two (W : Model R 1) :
    W.quarticForm 2 = 4 * W.f.coeff 2 + W.h.coeff 1 ^ 2 + 2 * W.h.coeff 2 * W.h.coeff 0 :=
  (rfl)

@[simp]
theorem quarticForm_three (W : Model R 1) :
    W.quarticForm 3 = 4 * W.f.coeff 1 + 2 * W.h.coeff 1 * W.h.coeff 0 :=
  (rfl)

@[simp]
theorem quarticForm_four (W : Model R 1) :
    W.quarticForm 4 = 4 * W.f.coeff 0 + W.h.coeff 0 ^ 2 :=
  (rfl)

/-- The binary quartic `P² + 4Q` dehomogenizes to the Weierstrass form `4f + h²`. -/
@[simp]
theorem dehomogenize_quarticForm (W : Model R 1) :
    W.quarticForm.dehomogenize = W.weierstrassForm := by
  rw [weierstrassForm_def, BinaryQuartic.dehomogenize_def]
  conv_rhs => rw [f_eq W, h_eq W]
  simp only [quarticForm, Matrix.cons_val, map_add, map_mul, map_pow, C_ofNat]
  ring

/-- The binary quartic `P² + 4Q` is the binary quartic whose dehomogenization is the Weierstrass
form. -/
theorem quarticForm_eq_iff {W : Model R 1} {q : BinaryQuartic R} :
    W.quarticForm = q ↔ q.dehomogenize = W.weierstrassForm := by
  rw [← dehomogenize_quarticForm, BinaryQuartic.dehomogenize_inj, eq_comm]

@[simp]
theorem map_quarticForm (W : Model R 1) (φ : R →+* S) :
    (W.map φ).quarticForm = φ ∘ W.quarticForm := by
  rw [quarticForm_eq_iff, BinaryQuartic.dehomogenize_comp, dehomogenize_quarticForm,
    map_weierstrassForm]

/-- The **invariant `c₄`** of the genus-one model `y² + P y = Q`: the invariant
`I(P² + 4Q) = 12AE - 3BD + C²` of the binary quartic `P² + 4Q = (A, B, C, D, E)`. It is a
relative invariant of weight `4` (`CoordChange.c₄_smul`). -/
noncomputable def c₄ (W : Model R 1) : R :=
  W.quarticForm.invI

theorem c₄_def (W : Model R 1) : W.c₄ = W.quarticForm.invI :=
  (rfl)

/-- The **invariant `c₆`** of the genus-one model `y² + P y = Q`: half the invariant `J(P² + 4Q)`
(`Model.two_mul_c₆`). Writing `P² + 4Q = (A, 2B', C, 2D', E)`, with `B' = 2b + lm` and
`D' = 2d + mn`, it is the integral polynomial `36ACE + 18B'CD' - 54AD'² - 54B'²E - C³`, so it is
defined over every commutative ring. It is a relative invariant of weight `6`
(`CoordChange.c₆_smul`). -/
noncomputable def c₆ (W : Model R 1) : R :=
  36 * W.quarticForm 0 * W.quarticForm 2 * W.quarticForm 4 +
    18 * (2 * W.f.coeff 3 + W.h.coeff 2 * W.h.coeff 1) * W.quarticForm 2 *
      (2 * W.f.coeff 1 + W.h.coeff 1 * W.h.coeff 0) -
    54 * W.quarticForm 0 * (2 * W.f.coeff 1 + W.h.coeff 1 * W.h.coeff 0) ^ 2 -
    54 * (2 * W.f.coeff 3 + W.h.coeff 2 * W.h.coeff 1) ^ 2 * W.quarticForm 4 -
    W.quarticForm 2 ^ 3

theorem c₆_def (W : Model R 1) : W.c₆ =
    36 * W.quarticForm 0 * W.quarticForm 2 * W.quarticForm 4 +
      18 * (2 * W.f.coeff 3 + W.h.coeff 2 * W.h.coeff 1) * W.quarticForm 2 *
        (2 * W.f.coeff 1 + W.h.coeff 1 * W.h.coeff 0) -
      54 * W.quarticForm 0 * (2 * W.f.coeff 1 + W.h.coeff 1 * W.h.coeff 0) ^ 2 -
      54 * (2 * W.f.coeff 3 + W.h.coeff 2 * W.h.coeff 1) ^ 2 * W.quarticForm 4 -
      W.quarticForm 2 ^ 3 :=
  (rfl)

/-- `c₆` is half of `J(P² + 4Q)`. -/
theorem two_mul_c₆ (W : Model R 1) : 2 * W.c₆ = W.quarticForm.invJ := by
  simp only [c₆, BinaryQuartic.invJ_def, quarticForm, Matrix.cons_val]
  ring

@[simp]
theorem map_c₄ (W : Model R 1) (φ : R →+* S) : (W.map φ).c₄ = φ W.c₄ := by
  rw [c₄_def, map_quarticForm, BinaryQuartic.invI_comp, c₄_def]

@[simp]
theorem map_c₆ (W : Model R 1) (φ : R →+* S) : (W.map φ).c₆ = φ W.c₆ := by
  simp [c₆, quarticForm, map_ofNat]

/-! ### The relation `c₄³ - c₆² = 1728 Δ` -/

private theorem c_relation_of_charZero [IsDomain R] [CharZero R] (W : Model R 1) :
    1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  have hΔ := W.two_pow_mul_Δ
  rw [← dehomogenize_quarticForm, ← BinaryQuartic.disc_eq_formDiscr_dehomogenize] at hΔ
  refine mul_left_cancel₀ (by norm_num : (4 : R) ≠ 0) ?_
  have h := W.quarticForm.disc_relation
  rw [← c₄_def, ← two_mul_c₆, ← hΔ] at h
  linear_combination h

/-- **The syzygy of the invariants of a genus-one model of degree two**: `c₄³ - c₆² = 1728 Δ`,
where `Δ = 2⁻⁸ disc(P² + 4Q)` is the hyperelliptic discriminant, in every characteristic. -/
theorem c_relation (W : Model R 1) : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  have h := congrArg (MvPolynomial.aeval (R := ℤ) W.coeffs)
    (c_relation_of_charZero (universal 1))
  have hφ := map_universal W
  simp only [map_sub, map_pow, map_mul, map_ofNat] at h
  rw [← AlgHom.coe_toRingHom, ← map_c₄, ← map_c₆, ← map_Δ, hφ] at h
  exact h

/-! ### Weights -/

/-- Transforming a model scales the binary quartic `P² + 4Q` by `u²` and substitutes `Mᵀ`. -/
theorem quarticForm_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ 2) (W : Model R 1) :
    (W.transform M u t ht).quarticForm = u ^ 2 • BinaryQuartic.subst Mᵀ W.quarticForm := by
  rw [quarticForm_eq_iff, weierstrassForm_transform, BinaryQuartic.dehomogenize_smul,
    BinaryQuartic.dehomogenize_subst, Matrix.transpose_transpose, dehomogenize_quarticForm, C_pow]

/-- `c₄` has weight `4`: `c₄(W.transform M u t ht) = (u det M)⁴ c₄(W)` for an arbitrary matrix
`M`, scalar `u` and shear `t`. -/
theorem c₄_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X]) (ht : t.natDegree ≤ 2)
    (W : Model R 1) : (W.transform M u t ht).c₄ = (u * M.det) ^ 4 * W.c₄ := by
  rw [c₄_def, quarticForm_transform, BinaryQuartic.invI_smul, BinaryQuartic.invI_subst,
    Matrix.det_transpose, c₄_def]
  ring

private theorem c₆_transform_of_charZero [IsDomain R] [CharZero R] (M : Matrix (Fin 2) (Fin 2) R)
    (u : R) (t : R[X]) (ht : t.natDegree ≤ 2) (W : Model R 1) :
    (W.transform M u t ht).c₆ = (u * M.det) ^ 6 * W.c₆ := by
  refine mul_left_cancel₀ (two_ne_zero (α := R)) ?_
  rw [two_mul_c₆, quarticForm_transform, BinaryQuartic.invJ_smul, BinaryQuartic.invJ_subst,
    Matrix.det_transpose, ← two_mul_c₆]
  ring

/-- `c₆` has weight `6`: `c₆(W.transform M u t ht) = (u det M)⁶ c₆(W)` for an arbitrary matrix
`M`, scalar `u` and shear `t`, in every characteristic. -/
theorem c₆_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X]) (ht : t.natDegree ≤ 2)
    (W : Model R 1) : (W.transform M u t ht).c₆ = (u * M.det) ^ 6 * W.c₆ := by
  obtain ⟨A, _, _, _, φ, M₀, u₀, t₀, ht₀, W₀, hW, hM, hu, -, hT⟩ := exists_map_transform M u t ht W
  have h₀ := congrArg φ (c₆_transform_of_charZero M₀ u₀ t₀ ht₀ W₀)
  rw [← map_c₆, hT] at h₀
  simpa only [map_mul, map_pow, ← map_c₆, hW, hu, RingHom.map_det, RingHom.mapMatrix_apply,
    hM] using h₀

end Model

namespace CoordChange

variable {R : Type*} [CommRing R]

/-- `c₄` is a relative invariant of weight `4`: `c₄(γ • W) = (det γ)⁴ c₄(W)`. -/
@[simp]
theorem c₄_smul (γ : CoordChange R 1) (W : Model R 1) :
    (γ • W).c₄ = (det γ : R) ^ 4 * W.c₄ := by
  rw [smul_eq_transform, Model.c₄_transform, coe_det]

/-- `c₆` is a relative invariant of weight `6`: `c₆(γ • W) = (det γ)⁶ c₆(W)`. -/
@[simp]
theorem c₆_smul (γ : CoordChange R 1) (W : Model R 1) :
    (γ • W).c₆ = (det γ : R) ^ 6 * W.c₆ := by
  rw [smul_eq_transform, Model.c₆_transform, coe_det]

/-- The discriminant is a relative invariant of weight `12`: `Δ(γ • W) = (det γ)¹² Δ(W)`. -/
@[simp]
theorem Δ_smul_eq_det_pow (γ : CoordChange R 1) (W : Model R 1) :
    (γ • W).Δ = (det γ : R) ^ 12 * W.Δ := by
  rw [Δ_smul, coe_det, mul_pow]

end CoordChange

/-! ### Weierstrass models and binary quartics -/

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The binary quartic `P² + 4Q` of the model of a Weierstrass curve is
`4x³z + b₂x²z² + 2b₄xz³ + b₆z⁴`. -/
theorem quarticForm_ofWeierstrass (E : WeierstrassCurve R) :
    (ofWeierstrass E).quarticForm = ![0, 4, E.b₂, 2 * E.b₄, E.b₆] := by
  rw [quarticForm_eq_iff, weierstrassForm_ofWeierstrass, BinaryQuartic.dehomogenize_def]
  simp only [Matrix.cons_val, Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_zero,
    map_mul, map_ofNat]
  ring

/-- On the model of a Weierstrass curve, `c₄` is Mathlib's `WeierstrassCurve.c₄`. -/
@[simp]
theorem c₄_ofWeierstrass (E : WeierstrassCurve R) : (ofWeierstrass E).c₄ = E.c₄ := by
  rw [c₄_def, quarticForm_ofWeierstrass, BinaryQuartic.invI_def, WeierstrassCurve.c₄]
  simp only [Matrix.cons_val]
  ring

/-- On the model of a Weierstrass curve, `c₆` is Mathlib's `WeierstrassCurve.c₆`. -/
@[simp]
theorem c₆_ofWeierstrass (E : WeierstrassCurve R) : (ofWeierstrass E).c₆ = E.c₆ := by
  have h := quarticForm_ofWeierstrass E
  simp only [c₆, h, Matrix.cons_val, ofWeierstrass_f, ofWeierstrass_h, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  simp [coeff_X, coeff_C, coeff_X_pow]
  ring

/-- The genus-one model `y² = g(x, z)` of a binary quartic `g`, Fisher's model `(0, g)`. -/
noncomputable def ofBinaryQuartic (g : BinaryQuartic R) : Model R 1 where
  f := g.dehomogenize
  h := 0
  natDegree_f_le := g.natDegree_dehomogenize_le
  natDegree_h_le := by simp

@[simp]
theorem ofBinaryQuartic_f (g : BinaryQuartic R) : (ofBinaryQuartic g).f = g.dehomogenize :=
  (rfl)

@[simp]
theorem ofBinaryQuartic_h (g : BinaryQuartic R) : (ofBinaryQuartic g).h = 0 :=
  (rfl)

@[simp]
theorem map_ofBinaryQuartic (g : BinaryQuartic R) (φ : R →+* S) :
    (ofBinaryQuartic g).map φ = ofBinaryQuartic (φ ∘ g) := by
  ext : 1 <;> simp

/-- The binary quartic `P² + 4Q` of the model `(0, g)` is `4g`. -/
@[simp]
theorem quarticForm_ofBinaryQuartic (g : BinaryQuartic R) :
    (ofBinaryQuartic g).quarticForm = (4 : R) • g := by
  rw [quarticForm_eq_iff, weierstrassForm_def, BinaryQuartic.dehomogenize_smul]
  simp [map_ofNat]

/-- `c₄(0, g) = 2⁴ I(g)`. -/
@[simp]
theorem c₄_ofBinaryQuartic (g : BinaryQuartic R) : (ofBinaryQuartic g).c₄ = 16 * g.invI := by
  rw [c₄_def, quarticForm_ofBinaryQuartic, BinaryQuartic.invI_smul]
  norm_num

/-- `c₆(0, g) = 2⁵ J(g)`. -/
@[simp]
theorem c₆_ofBinaryQuartic (g : BinaryQuartic R) : (ofBinaryQuartic g).c₆ = 32 * g.invJ := by
  have h := quarticForm_ofBinaryQuartic g
  simp only [c₆, h, ofBinaryQuartic_f, ofBinaryQuartic_h, BinaryQuartic.invJ_def,
    BinaryQuartic.coeff_dehomogenize_three, BinaryQuartic.coeff_dehomogenize_one, Pi.smul_apply,
    smul_eq_mul, coeff_zero]
  ring

/-- `Δ(0, g) = 2⁴ Δ(g)`. -/
@[simp]
theorem Δ_ofBinaryQuartic (g : BinaryQuartic R) : (ofBinaryQuartic g).Δ = 16 * g.disc := by
  rw [Δ_of_h_eq_zero rfl, ofBinaryQuartic_f, ← BinaryQuartic.disc_eq_formDiscr_dehomogenize]
  norm_num

end Model

/-! ### Proper equivalence of binary quartics -/

namespace CoordChange

variable {R : Type*} [CommRing R]

open Matrix.GeneralLinearGroup in
/-- The change of coordinates `(γᵀ, det γ, 0)` of genus one attached to `γ ∈ GL₂(R)`, Fisher's
element `[(det γ)⁻¹, 0, γ]` of `𝒢₂`. It has determinant one (`CoordChange.det_ofGL`) and acts on the
models `(0, g)` of binary quartics by the twisted action `γ ⋆ g = (det γ)⁻² (γ · g)`
(`CoordChange.ofGL_smul_ofBinaryQuartic`). -/
noncomputable def ofGL : GL (Fin 2) R →* CoordChange R 1 where
  toFun γ := ⟨(transposeMulEquiv (Fin 2) γ).unop, Matrix.GeneralLinearGroup.det γ, 0, by simp⟩
  map_one' := by ext : 1 <;> simp
  map_mul' γ δ := by ext : 1 <;> simp [zero_homogSubst]

@[simp]
theorem ofGL_M (γ : GL (Fin 2) R) :
    ((ofGL γ).M : Matrix (Fin 2) (Fin 2) R) = (γ : Matrix (Fin 2) (Fin 2) R)ᵀ :=
  (rfl)

@[simp]
theorem ofGL_e (γ : GL (Fin 2) R) : (ofGL γ).e = Matrix.GeneralLinearGroup.det γ :=
  (rfl)

@[simp]
theorem ofGL_t (γ : GL (Fin 2) R) : (ofGL γ).t = 0 :=
  (rfl)

/-- The changes of coordinates `(γᵀ, det γ, 0)` have determinant one. -/
@[simp]
theorem det_ofGL (γ : GL (Fin 2) R) : det (ofGL γ) = 1 := by
  have h : Matrix.GeneralLinearGroup.det (ofGL γ).M = Matrix.GeneralLinearGroup.det γ := by
    ext
    simp [Matrix.det_transpose]
  rw [det_apply, h, ofGL_e, inv_mul_cancel]

/-- `(γᵀ, det γ, 0)` sends the model `(0, g)` of a binary quartic to the model of its twisted
transform `γ ⋆ g = (det γ)⁻² (γ · g)`. -/
theorem ofGL_smul_ofBinaryQuartic (γ : GL (Fin 2) R) (g : BinaryQuartic R) :
    ofGL γ • Model.ofBinaryQuartic g = Model.ofBinaryQuartic (BinaryQuartic.twistedSMul γ g) := by
  ext : 1
  · simp [BinaryQuartic.twistedSMul_def, BinaryQuartic.smul_eq_subst,
      BinaryQuartic.dehomogenize_subst, zero_homogSubst]
  · simp [zero_homogSubst]

end CoordChange

end TauCeti.HyperellipticCurve
