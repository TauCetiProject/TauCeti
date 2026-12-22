/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.CoordChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal

/-!
# Weierstrass curves as genus-one hyperelliptic models

A Weierstrass curve `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` (Mathlib's `WeierstrassCurve`) is the
genus-one model `y² + h(x) y = f(x)` with `f = x³ + a₂x² + a₄x + a₆` monic cubic and
`h = a₁x + a₃` of degree at most one. This file makes that identification precise and shows that
it respects the two discriminants and the two groups of changes of coordinates, so that statements
about hyperelliptic models specialise in genus one to Mathlib's statements about Weierstrass
curves.

Not every genus-one model comes from a Weierstrass curve: `y² = -(x⁴ + 1)` has `f` of degree four,
and over `ℝ` it is a smooth curve of genus one without real points, hence without the rational
point at infinity that a Weierstrass curve has.

## Main definitions

* `TauCeti.HyperellipticCurve.Model.ofWeierstrass`: the genus-one model of a Weierstrass curve.
* `TauCeti.HyperellipticCurve.Model.toWeierstrass`: the Weierstrass curve read off the
  coefficients of a genus-one model, a left inverse of `ofWeierstrass`.
* `TauCeti.HyperellipticCurve.CoordChange.ofVariableChange`: the embedding of Mathlib's group of
  variable changes `(u, r, s, t)` into the genus-one changes of coordinates, as the triple
  `([[u², r], [0, 1]], u³, s u² X + t)`.

## Main results

* `Model.mem_range_ofWeierstrass_iff`: the image of `ofWeierstrass` consists of the models with
  `f` monic cubic and `natDegree h ≤ 1`.
* `Model.weierstrassForm_ofWeierstrass`: the Weierstrass form `4f + h²` is Mathlib's 2-torsion
  polynomial `4x³ + b₂x² + 2b₄x + b₆`.
* `Model.Δ_ofWeierstrass`: the discriminant of the model is the discriminant `WeierstrassCurve.Δ`,
  in every characteristic.
* `Model.ofWeierstrass_smul`: `ofWeierstrass` intertwines the action of Mathlib's variable changes
  with the action of the changes of coordinates of genus one.

## Implementation notes

Over a domain of characteristic zero, `2⁸ Δ = disc₄(4f + h²)`, and the binary quartic `4f + h²`
has a simple root at infinity, so its discriminant is `4²` times the discriminant of the cubic
`4x³ + b₂x² + 2b₄x + b₆`, which is `16 · WeierstrassCurve.Δ` (`twoTorsionPolynomial_discr`). The
identity is then specialised from the universal Weierstrass curve over `ℤ[A₁, A₂, A₃, A₄, A₆]`
(`WeierstrassCurve.Universal.curve`), which reaches characteristic two as well.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, §III.1.
* Q. Liu, *Global Weierstrass equations of hyperelliptic curves*, arXiv:2109.07318, Remark 3.6.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The model of a Weierstrass curve -/

/-- The genus-one model `y² + (a₁x + a₃) y = x³ + a₂x² + a₄x + a₆` of a Weierstrass curve. -/
noncomputable def ofWeierstrass (E : WeierstrassCurve R) : Model R 1 where
  f := X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆
  h := C E.a₁ * X + C E.a₃
  natDegree_f_le := by compute_degree!
  natDegree_h_le := by compute_degree!

@[simp]
theorem ofWeierstrass_f (E : WeierstrassCurve R) :
    (ofWeierstrass E).f = X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆ :=
  (rfl)

@[simp]
theorem ofWeierstrass_h (E : WeierstrassCurve R) : (ofWeierstrass E).h = C E.a₁ * X + C E.a₃ :=
  (rfl)

/-- The Weierstrass curve `y² + h₁xy + h₀y = x³ + f₂x² + f₁x + f₀` read off the coefficients of a
genus-one model. It is a left inverse of `ofWeierstrass` (`Model.toWeierstrass_ofWeierstrass`),
and a right inverse on the models with `f` monic cubic and `natDegree h ≤ 1`
(`Model.ofWeierstrass_toWeierstrass`); the coefficients `f₃`, `f₄` and `h₂` are discarded. -/
def toWeierstrass (W : Model R 1) : WeierstrassCurve R :=
  ⟨W.h.coeff 1, W.f.coeff 2, W.h.coeff 0, W.f.coeff 1, W.f.coeff 0⟩

@[simp]
theorem toWeierstrass_a₁ (W : Model R 1) : W.toWeierstrass.a₁ = W.h.coeff 1 :=
  (rfl)

@[simp]
theorem toWeierstrass_a₂ (W : Model R 1) : W.toWeierstrass.a₂ = W.f.coeff 2 :=
  (rfl)

@[simp]
theorem toWeierstrass_a₃ (W : Model R 1) : W.toWeierstrass.a₃ = W.h.coeff 0 :=
  (rfl)

@[simp]
theorem toWeierstrass_a₄ (W : Model R 1) : W.toWeierstrass.a₄ = W.f.coeff 1 :=
  (rfl)

@[simp]
theorem toWeierstrass_a₆ (W : Model R 1) : W.toWeierstrass.a₆ = W.f.coeff 0 :=
  (rfl)

@[simp]
theorem toWeierstrass_ofWeierstrass (E : WeierstrassCurve R) :
    (ofWeierstrass E).toWeierstrass = E := by
  ext <;> simp [coeff_X, coeff_X_pow, coeff_C]

theorem ofWeierstrass_injective : Function.Injective (ofWeierstrass (R := R)) :=
  Function.LeftInverse.injective toWeierstrass_ofWeierstrass

@[simp]
theorem ofWeierstrass_inj {E E' : WeierstrassCurve R} :
    ofWeierstrass E = ofWeierstrass E' ↔ E = E' :=
  ofWeierstrass_injective.eq_iff

/-- A genus-one model with `f` monic cubic and `natDegree h ≤ 1` is the model of its Weierstrass
curve. The leading coefficient is stated as `f₃ = 1` together with `natDegree f ≤ 3`, which also
covers the zero ring. -/
theorem ofWeierstrass_toWeierstrass {W : Model R 1} (hf : W.f.natDegree ≤ 3)
    (hf₃ : W.f.coeff 3 = 1) (hh : W.h.natDegree ≤ 1) : ofWeierstrass W.toWeierstrass = W := by
  ext : 1
  · rw [ofWeierstrass_f, W.f.as_sum_range' 4 (Nat.lt_succ_of_le hf)]
    simp [Finset.sum_range_succ, hf₃, ← C_mul_X_pow_eq_monomial]
    ring
  · rw [ofWeierstrass_h, W.h.as_sum_range' 2 (Nat.lt_succ_of_le hh)]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
    ring

/-- The models of Weierstrass curves are exactly the genus-one models with `f` monic cubic and
`natDegree h ≤ 1`. -/
theorem mem_range_ofWeierstrass_iff {W : Model R 1} :
    W ∈ Set.range ofWeierstrass ↔
      W.f.natDegree ≤ 3 ∧ W.f.coeff 3 = 1 ∧ W.h.natDegree ≤ 1 := by
  refine ⟨?_, fun ⟨hf, hf₃, hh⟩ ↦ ⟨_, ofWeierstrass_toWeierstrass hf hf₃ hh⟩⟩
  rintro ⟨E, rfl⟩
  refine ⟨by simp only [ofWeierstrass_f]; compute_degree, by simp [coeff_X_pow],
    by simp only [ofWeierstrass_h]; compute_degree⟩

/-- Taking the model of a Weierstrass curve commutes with ring homomorphisms. -/
@[simp]
theorem map_ofWeierstrass (E : WeierstrassCurve R) (φ : R →+* S) :
    (ofWeierstrass E).map φ = ofWeierstrass (E.map φ) := by
  ext : 1 <;> simp

/-- Reading off the Weierstrass curve of a genus-one model commutes with ring homomorphisms. -/
@[simp]
theorem map_toWeierstrass (W : Model R 1) (φ : R →+* S) :
    (W.map φ).toWeierstrass = W.toWeierstrass.map φ := by
  ext <;> simp

/-! ### The Weierstrass form and the discriminant -/

/-- The Weierstrass form `4f + h²` of the model of a Weierstrass curve is its 2-torsion polynomial
`4x³ + b₂x² + 2b₄x + b₆`. -/
theorem weierstrassForm_ofWeierstrass (E : WeierstrassCurve R) :
    (ofWeierstrass E).weierstrassForm = E.twoTorsionPolynomial.toPoly := by
  simp only [weierstrassForm_def, ofWeierstrass_f, ofWeierstrass_h, Cubic.toPoly,
    WeierstrassCurve.twoTorsionPolynomial, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- The two discriminants agree over a domain of characteristic zero, where the power of `2`
relating `Δ` to the binary-form discriminant of the Weierstrass form can be cancelled. -/
private theorem Δ_ofWeierstrass_of_charZero [IsDomain R] [CharZero R] (E : WeierstrassCurve R) :
    (ofWeierstrass E).Δ = E.Δ := by
  have h4 : E.twoTorsionPolynomial.a ≠ 0 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  refine mul_left_cancel₀ (pow_ne_zero (4 * (1 + 1)) (two_ne_zero (α := R))) ?_
  rw [two_pow_mul_Δ, weierstrassForm_ofWeierstrass,
    formDiscr_succ_eq_coeff_sq_mul_discr (n := 3) (by norm_num)
      (Cubic.natDegree_of_a_ne_zero h4).le,
    discr_of_degree_eq_three (Cubic.degree_of_a_ne_zero h4), Cubic.coeff_eq_a, Cubic.coeff_eq_b,
    Cubic.coeff_eq_c, Cubic.coeff_eq_d]
  have h := E.twoTorsionPolynomial_discr
  simp only [Cubic.discr, WeierstrassCurve.twoTorsionPolynomial] at h ⊢
  linear_combination 16 * h

/-- **The discriminant of a Weierstrass curve as a genus-one model.** The discriminant
`2⁻⁸ disc₄(4f + h²)` of the model `ofWeierstrass E` is the discriminant `WeierstrassCurve.Δ` of `E`,
in every characteristic. -/
@[simp]
theorem Δ_ofWeierstrass (E : WeierstrassCurve R) : (ofWeierstrass E).Δ = E.Δ := by
  -- Specialise from the universal Weierstrass curve over the domain `ℤ[A₁, A₂, A₃, A₄, A₆]`.
  rw [← E.map_specialize, ← map_ofWeierstrass, map_Δ, WeierstrassCurve.map_Δ,
    Δ_ofWeierstrass_of_charZero]

end Model

/-! ### Mathlib's variable changes as changes of coordinates -/

namespace CoordChange

open WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Mathlib's variable changes as changes of coordinates of genus one.** The variable change
`(u, r, s, t)`, substituting `x = u² x' + r` and `y = u³ y' + s u² x' + t`, is the change of
coordinates `([[u², r], [0, 1]], u³, s u² X + t)`. This is an injective group homomorphism
(`CoordChange.ofVariableChange_injective`), and it intertwines the two actions
(`Model.ofWeierstrass_smul`). -/
noncomputable def ofVariableChange : VariableChange R →* CoordChange R 1 where
  toFun γ := ⟨Matrix.GeneralLinearGroup.mk'' !![(γ.u : R) ^ 2, γ.r; 0, 1]
      (by simp [Matrix.det_fin_two]), γ.u ^ 3, C (γ.s * γ.u ^ 2) * X + C γ.t, by compute_degree!⟩
  map_one' := by
    ext : 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [VariableChange.one_def]
    · simp [VariableChange.one_def]
    · simp [VariableChange.one_def]
  map_mul' γ γ' := by
    ext : 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [VariableChange.mul_def, mul_pow] <;> ring
    · simp [VariableChange.mul_def, mul_pow]
    · simp only [VariableChange.mul_def, mul_t, Matrix.GeneralLinearGroup.val_mk'', Units.val_mul,
        Units.val_pow_eq_pow_val]
      rw [homogSubst_eq_comp _ (by compute_degree!)]
      simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow]
      ring

@[simp]
theorem ofVariableChange_M (γ : VariableChange R) :
    ((ofVariableChange γ).M : Matrix (Fin 2) (Fin 2) R) = !![(γ.u : R) ^ 2, γ.r; 0, 1] :=
  (rfl)

@[simp]
theorem ofVariableChange_e (γ : VariableChange R) : (ofVariableChange γ).e = γ.u ^ 3 :=
  (rfl)

@[simp]
theorem ofVariableChange_t (γ : VariableChange R) :
    (ofVariableChange γ).t = C (γ.s * γ.u ^ 2) * X + C γ.t :=
  (rfl)

theorem ofVariableChange_injective :
    Function.Injective (ofVariableChange : VariableChange R →* CoordChange R 1) := by
  intro γ γ' h
  have hM := congrArg (fun δ : CoordChange R 1 ↦ (δ.M : Matrix (Fin 2) (Fin 2) R)) h
  have ht := congrArg CoordChange.t h
  simp only [ofVariableChange_M] at hM
  simp only [ofVariableChange_t] at ht
  have hr : γ.r = γ'.r := by simpa using congrFun₂ hM 0 1
  have hu2 : γ.u ^ 2 = γ'.u ^ 2 := Units.ext (by simpa using congrFun₂ hM 0 0)
  have hu3 : γ.u ^ 3 = γ'.u ^ 3 := congrArg CoordChange.e h
  -- `u` is recovered from `u³` and `u²` as `u³ · u⁻²`.
  have hu : γ.u = γ'.u := calc
    γ.u = γ.u ^ 3 * (γ.u ^ 2)⁻¹ := by group
    _ = γ'.u ^ 3 * (γ'.u ^ 2)⁻¹ := by rw [hu3, hu2]
    _ = γ'.u := by group
  have hs : γ.s * γ.u ^ 2 = γ'.s * γ'.u ^ 2 := by
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun p : R[X] ↦ p.coeff 1) ht
  have htt : γ.t = γ'.t := by
    simpa using congrArg (fun p : R[X] ↦ p.coeff 0) ht
  refine VariableChange.ext hu hr ?_ htt
  rw [hu] at hs
  exact (γ'.u ^ 2).isUnit.mul_left_cancel (by simpa [mul_comm] using hs)

/-- Embedding a variable change commutes with ring homomorphisms. -/
@[simp]
theorem map_ofVariableChange (φ : R →+* S) (γ : VariableChange R) :
    map φ (ofVariableChange γ) = ofVariableChange (γ.map φ) := by
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [VariableChange.map]
  · ext
    simp [VariableChange.map]
  · simp [VariableChange.map]

end CoordChange

namespace Model

open WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- **Variable changes of Weierstrass curves are changes of coordinates of their models.** The model
of `γ • E` is the image of the model of `E` under `CoordChange.ofVariableChange γ`. -/
theorem ofWeierstrass_smul (γ : VariableChange R) (E : WeierstrassCurve R) :
    ofWeierstrass (γ • E) = CoordChange.ofVariableChange γ • ofWeierstrass E := by
  -- Mathlib's `variableChange_aᵢ` scale the `i`-th coefficient by `u⁻ⁱ`, while the substitution
  -- scales everything by `(u⁻³)² = u⁻⁶`. Rewriting `u⁻ⁱ = u⁻⁽ⁱ⁺ʲ⁾ uʲ` puts the factor `u⁻⁶` on both
  -- sides, after which the two sides agree as polynomials in `u`.
  have hv (i j : ℕ) :
      C ((γ.u⁻¹ : Rˣ) : R) ^ i = C ((γ.u⁻¹ : Rˣ) : R) ^ (i + j) * C (γ.u : R) ^ j := by
    rw [pow_add, mul_assoc, ← mul_pow, ← C_mul, Units.inv_mul, C_1, one_pow, mul_one]
  ext : 1
  · rw [CoordChange.smul_f, CoordChange.ofVariableChange_M,
      homogSubst_eq_comp _ (ofWeierstrass E).natDegree_f_le,
      homogSubst_eq_comp _ (ofWeierstrass E).natDegree_h_le]
    simp only [ofWeierstrass_f, ofWeierstrass_h, variableChange_a₂, variableChange_a₄,
      variableChange_a₆, CoordChange.ofVariableChange_t, CoordChange.ofVariableChange_e,
      add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_sub, map_mul, map_pow, map_ofNat,
      ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hv 2 4, hv 4 2]
    linear_combination X ^ 3 * hv 0 6
  · rw [CoordChange.smul_h, CoordChange.ofVariableChange_M,
      homogSubst_eq_comp _ (ofWeierstrass E).natDegree_h_le]
    simp only [ofWeierstrass_h, variableChange_a₁, variableChange_a₃,
      CoordChange.ofVariableChange_t, CoordChange.ofVariableChange_e, add_comp, mul_comp, C_comp,
      X_comp, map_add, map_mul, map_pow, map_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
    linear_combination (C E.a₁ + 2 * C γ.s) * X * hv 1 2

end Model

/-! ### Examples -/

section Examples

open Model

/-- The Weierstrass curve `y² = x³ - x` and its genus-one model both have discriminant `64`. -/
example : (ofWeierstrass (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ)).Δ = 64 := by
  rw [Δ_ofWeierstrass]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- The Weierstrass curve `y² + y = x³` and its genus-one model both have discriminant `-27`. -/
example : (ofWeierstrass (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve ℤ)).Δ = -27 := by
  rw [Δ_ofWeierstrass]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- Modulo `2` the Weierstrass form `4x³ + 1` of `y² + y = x³` becomes `1`, but the discriminant of
the model is the unit `1`, as for the Weierstrass curve. -/
example : ((ofWeierstrass (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve ℤ)).map
    (Int.castRingHom (ZMod 2))).Δ = 1 := by
  rw [map_Δ, Δ_ofWeierstrass]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  decide

/-- The genus-one model `y² = -x⁴ - 1` does not come from a Weierstrass curve: `f` has degree
four. -/
example : (⟨-X ^ 4 - 1, 0, by compute_degree!, by simp⟩ : Model ℤ 1) ∉ Set.range ofWeierstrass := by
  rw [mem_range_ofWeierstrass_iff]
  rintro ⟨hf, -, -⟩
  have : (-X ^ 4 - 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  dsimp only at hf
  omega

end Examples

end TauCeti.HyperellipticCurve
