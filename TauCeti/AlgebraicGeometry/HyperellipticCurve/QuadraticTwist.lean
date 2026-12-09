/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.WeierstrassCurve

/-!
# Quadratic twists of hyperelliptic Weierstrass models

Let `R[θ] = R[T] / (T² - tT + n)` be a quadratic algebra over a commutative ring `R`, with
discriminant `D = t² - 4n`. The **quadratic twist** of a model `W : y² + h(x) y = f(x)` of genus
`g` by `(t, n)` is the model
`W_{t,n} : y² + t h(x) y = D f(x) - n h(x)²`.
When `D` is a unit, the substitution `y ↦ (t - 2θ) y - θ h(x)` over `R[θ]` carries `W_{t,n}`
back to `W`, and the two roots `θ` and `t - θ` give substitutions differing by the hyperelliptic
involution `(x, y) ↦ (x, -y - h(x))`. Over a field `k` with `T² - tT + n` separable and
irreducible, these are the two ingredients of the description of `W_{t,n}` as the twist of `W` by
the cocycle of `Gal(k(θ)/k)` sending the nontrivial element to the involution. In characteristic
not `2`, `(t, n) = (0, -d)` gives the classical twist `y² = d (4f + h²)`; in characteristic `2`,
`(t, n) = (1, c)` gives the Artin–Schreier twist `y² + h y = f + c h²`.

The Weierstrass form of the twist is `D · (4f + h²)`, so its discriminant is `D^{2(2g+1)} Δ(W)`,
and the twist is smooth exactly when `D` is a unit and `W` is smooth. Twisting commutes with
base change and with changes of coordinates, so it is well defined on isomorphism classes of
models. In genus one it is, up to an explicit rescaling of `x` and `y` by `D`, the quadratic twist
`WeierstrassCurve.quadraticTwistOf` of a Weierstrass curve.

## Main definitions

* `TauCeti.HyperellipticCurve.Model.quadraticTwist`: the model `(D f - n h², t h)`.
* `TauCeti.HyperellipticCurve.Model.quadraticTwistCoordChange`: the change of coordinates
  `(1, t - 2θ, -θ h)` carrying the twist back to the model, for a root `θ` of `T² - tT + n`.
* `TauCeti.HyperellipticCurve.CoordChange.quadraticTwist`: the change of coordinates `(M, e, t s)`
  obtained from `(M, e, s)`, which moves twists as `(M, e, s)` moves models.

## Main results

* `Model.weierstrassForm_quadraticTwist`: the Weierstrass form of the twist is `D · (4f + h²)`.
* `Model.Δ_quadraticTwist`: `Δ(W_{t,n}) = D^{2(2g+1)} Δ(W)`, in every characteristic.
* `Model.isSmooth_quadraticTwist_iff`: the twist is smooth iff `D` is a unit and `W` is smooth.
* `Model.quadraticTwist_smul`: twisting commutes with changes of coordinates.
* `Model.quadraticTwistCoordChange_smul_quadraticTwist`: over a ring containing a root `θ` of
  `T² - tT + n` with `t - 2θ` a unit, the twist is isomorphic to the model.
* `Model.quadraticTwistCoordChange_sub`: the substitutions for the two roots differ by the
  hyperelliptic involution.
* `Model.ofWeierstrass_quadraticTwistOf`: the genus-one comparison with
  `WeierstrassCurve.quadraticTwistOf`.

## Implementation notes

The discriminant formula is proved over the domain `ℤ[f₀, …, h_{g+1}][t, n]`, where it follows from
the homogeneity of the binary-form discriminant (`Polynomial.formDiscr_C_mul`) after cancelling the
power of `2` relating `Δ` to `disc_{2g+2}(4f + h²)`, and then specialised to an arbitrary ring.

## References

* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, §X.5.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-! ### The twisted model -/

/-- The **quadratic twist** of a model `y² + h(x) y = f(x)` by the quadratic algebra
`R[T] / (T² - tT + n)` of discriminant `D = t² - 4n`: the model `y² + t h(x) y = D f(x) - n h(x)²`.
Over `R[θ]` it becomes isomorphic to the model by `y ↦ (t - 2θ) y - θ h(x)`
(`Model.quadraticTwistCoordChange_smul_quadraticTwist`). -/
noncomputable def quadraticTwist (W : Model R g) (t n : R) : Model R g where
  f := C (t ^ 2 - 4 * n) * W.f - C n * W.h ^ 2
  h := C t * W.h
  natDegree_f_le := by
    refine (natDegree_sub_le _ _).trans <| max_le
      ((natDegree_C_mul_le _ _).trans W.natDegree_f_le) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_pow_le.trans (by linarith [W.natDegree_h_le])
  natDegree_h_le := (natDegree_C_mul_le _ _).trans W.natDegree_h_le

variable (W : Model R g) (t n : R)

@[simp]
theorem quadraticTwist_f :
    (W.quadraticTwist t n).f = C (t ^ 2 - 4 * n) * W.f - C n * W.h ^ 2 :=
  (rfl)

@[simp]
theorem quadraticTwist_h : (W.quadraticTwist t n).h = C t * W.h :=
  (rfl)

/-- **The Weierstrass form of the quadratic twist** is `D · (4f + h²)` with `D = t² - 4n`. -/
theorem weierstrassForm_quadraticTwist :
    (W.quadraticTwist t n).weierstrassForm = C (t ^ 2 - 4 * n) * W.weierstrassForm := by
  simp only [weierstrassForm_def, quadraticTwist_f, quadraticTwist_h, map_sub, map_mul, map_pow,
    map_ofNat]
  ring

/-- The quadratic twist commutes with ring homomorphisms, in particular with base change. -/
@[simp]
theorem map_quadraticTwist (φ : R →+* S) :
    (W.quadraticTwist t n).map φ = (W.map φ).quadraticTwist (φ t) (φ n) := by
  ext : 1 <;> simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat]

/-- Twisting by the split algebra `R[T] / (T² - T) = R × R`, the case `(t, n) = (1, 0)`, returns
the model itself. -/
@[simp]
theorem quadraticTwist_one_zero : W.quadraticTwist 1 0 = W := by
  ext : 1 <;> simp

/-- The twist by `(t, n) = (0, -d)`, the algebra `R[√d]`, is the classical twist
`y² = d (4f + h²)`: its cross term `0 · h` vanishes, and its right-hand side is `d` times the
Weierstrass form. Away from characteristic `2` this is the twist by `√d`. -/
theorem quadraticTwist_zero_neg_f (d : R) :
    (W.quadraticTwist 0 (-d)).f = C d * W.weierstrassForm := by
  simp only [quadraticTwist_f, weierstrassForm_def, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_zero]
  ring

/-- Twisting twice by `(t, n)` is twisting once by `(t², 2t²n - 4n²)`, whose quadratic
`T² - t²T + 2t²n - 4n²` is split, with roots `t² - 2n` and `2n`. -/
theorem quadraticTwist_quadraticTwist :
    (W.quadraticTwist t n).quadraticTwist t n =
      W.quadraticTwist (t ^ 2) (2 * t ^ 2 * n - 4 * n ^ 2) := by
  ext : 1 <;> simp only [quadraticTwist_f, quadraticTwist_h, map_sub, map_mul, map_pow,
    map_ofNat] <;> ring

/-! ### The discriminant -/

/-- The discriminant of the twist over a domain of characteristic zero, where the power of `2`
relating `Δ` to the binary-form discriminant of the Weierstrass form can be cancelled. -/
private theorem Δ_quadraticTwist_of_charZero [IsDomain R] [CharZero R] :
    (W.quadraticTwist t n).Δ = (t ^ 2 - 4 * n) ^ (2 * (2 * g + 1)) * W.Δ := by
  refine mul_left_cancel₀ (pow_ne_zero (4 * (g + 1)) (two_ne_zero (α := R))) ?_
  rw [two_pow_mul_Δ, weierstrassForm_quadraticTwist, formDiscr_C_mul, mul_left_comm,
    two_pow_mul_Δ, show 2 * (2 * g + 2) - 2 = 2 * (2 * g + 1) by omega]

/-- **The discriminant of the quadratic twist.** `Δ(W_{t,n}) = D^{2(2g+1)} Δ(W)` with
`D = t² - 4n`, in every characteristic. -/
@[simp]
theorem Δ_quadraticTwist :
    (W.quadraticTwist t n).Δ = (t ^ 2 - 4 * n) ^ (2 * (2 * g + 1)) * W.Δ := by
  -- Specialise from the universal model with indeterminate twisting parameters.
  let A := MvPolynomial (Fin 2) (MvPolynomial (Fin (2 * g + 3) ⊕ Fin (g + 2)) ℤ)
  let W₀ : Model A g := (universal g).map MvPolynomial.C
  let φ : A →+* R :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := ℤ) W.coeffs : _ →+* R) ![t, n]
  have hW : W₀.map φ = W := by
    rw [map_map, MvPolynomial.eval₂Hom_comp_C, map_universal]
  have ht : φ (MvPolynomial.X 0) = t := MvPolynomial.eval₂Hom_X' _ _ _
  have hn : φ (MvPolynomial.X 1) = n := MvPolynomial.eval₂Hom_X' _ _ _
  have h := congrArg φ (Δ_quadraticTwist_of_charZero W₀ (MvPolynomial.X 0) (MvPolynomial.X 1))
  rw [← map_Δ, map_quadraticTwist] at h
  simp only [map_mul, map_pow, map_sub, map_ofNat, ← map_Δ, hW, ht, hn] at h
  exact h

/-- **The quadratic twist is smooth** exactly when the discriminant `t² - 4n` of the quadratic
algebra is a unit and the model is smooth. -/
theorem isSmooth_quadraticTwist_iff :
    (W.quadraticTwist t n).IsSmooth ↔ IsUnit (t ^ 2 - 4 * n) ∧ W.IsSmooth := by
  rw [isSmooth_iff, isSmooth_iff, Δ_quadraticTwist, IsUnit.mul_iff, isUnit_pow_iff (by omega)]

end Model

/-! ### Changes of coordinates -/

namespace CoordChange

variable {R : Type*} [CommRing R] {g : ℕ}

/-- The change of coordinates `(M, e, t s)` obtained from `γ = (M, e, s)` by scaling its shear
by `t`. It moves the twist by `(t, n)` of a model as `γ` moves the model
(`Model.quadraticTwist_smul`). -/
noncomputable def quadraticTwist (γ : CoordChange R g) (t : R) : CoordChange R g :=
  ⟨γ.M, γ.e, C t * γ.t, (natDegree_C_mul_le _ _).trans γ.natDegree_t_le⟩

variable (γ : CoordChange R g) (t : R)

@[simp]
theorem quadraticTwist_M : (γ.quadraticTwist t).M = γ.M :=
  (rfl)

@[simp]
theorem quadraticTwist_e : (γ.quadraticTwist t).e = γ.e :=
  (rfl)

@[simp]
theorem quadraticTwist_t : (γ.quadraticTwist t).t = C t * γ.t :=
  (rfl)

end CoordChange

namespace Model

variable {R : Type*} [CommRing R] {g : ℕ}

/-- **Twisting commutes with changes of coordinates.** The twist of `γ • W` by `(t, n)` is the
twist of `W` moved by the change of coordinates `CoordChange.quadraticTwist γ t`, which is
`(M, e, t s)` for `γ = (M, e, s)`. Hence the twists of isomorphic models are isomorphic. -/
theorem quadraticTwist_smul (γ : CoordChange R g) (W : Model R g) (t n : R) :
    (γ • W).quadraticTwist t n = γ.quadraticTwist t • W.quadraticTwist t n := by
  have hsq : (W.h ^ 2).homogSubst (2 * g + 2) γ.M = (W.h.homogSubst (g + 1) γ.M) ^ 2 := by
    rw [← mul_add_one 2 g, sq_homogSubst _ W.natDegree_h_le]
  ext : 1
  · simp only [quadraticTwist_f, quadraticTwist_h, CoordChange.smul_f, CoordChange.smul_h,
      CoordChange.quadraticTwist_M, CoordChange.quadraticTwist_e, CoordChange.quadraticTwist_t,
      sub_homogSubst, C_mul_homogSubst, hsq]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  · simp only [quadraticTwist_h, CoordChange.smul_h, CoordChange.quadraticTwist_M,
      CoordChange.quadraticTwist_e, CoordChange.quadraticTwist_t, C_mul_homogSubst]
    ring

/-- The change of coordinates `(1, t - 2θ, -θ h)`, which substitutes `y = (t - 2θ) y' - θ h(x)`.
When `θ` is a root of `T² - tT + n` it carries the quadratic twist `W_{t,n}` back to `W`
(`Model.quadraticTwistCoordChange_smul_quadraticTwist`); the change of coordinates for the
other root `t - θ` is its composite with the hyperelliptic involution
(`Model.quadraticTwistCoordChange_sub`). -/
noncomputable def quadraticTwistCoordChange (W : Model R g) {t θ : R} (hu : IsUnit (t - 2 * θ)) :
    CoordChange R g :=
  ⟨1, hu.unit, -(C θ * W.h), by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans W.natDegree_h_le⟩

variable (W : Model R g) {t n θ : R} (hu : IsUnit (t - 2 * θ))

@[simp]
theorem quadraticTwistCoordChange_M : (W.quadraticTwistCoordChange hu).M = 1 :=
  (rfl)

@[simp]
theorem quadraticTwistCoordChange_e : (W.quadraticTwistCoordChange hu).e = hu.unit :=
  (rfl)

@[simp]
theorem quadraticTwistCoordChange_t : (W.quadraticTwistCoordChange hu).t = -(C θ * W.h) :=
  (rfl)

/-- **The quadratic twist is isomorphic to the model over the quadratic algebra.** If `θ` is a
root of `T² - tT + n` and `t - 2θ` is a unit (so that `D = t² - 4n = (t - 2θ)²` is a unit), the
substitution `y = (t - 2θ) y' - θ h(x)` carries `W_{t,n}` to `W`. Applied to the base change of
`W` to `R[T] / (T² - tT + n)` with `θ` the class of `T`, this exhibits `W_{t,n}` as a twist
of `W`. -/
theorem quadraticTwistCoordChange_smul_quadraticTwist (hθ : θ ^ 2 - t * θ + n = 0) :
    W.quadraticTwistCoordChange hu • W.quadraticTwist t n = W := by
  have he : C ((hu.unit⁻¹ : Rˣ) : R) * (C t - 2 * C θ) = 1 := by
    rw [← C_ofNat, ← C_mul, ← C_sub, ← C_mul, hu.val_inv_mul, C_1]
  have hθ' : C θ ^ 2 - C t * C θ + C n = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using congrArg C hθ
  have hf := homogSubst_one _ (W.quadraticTwist t n).natDegree_f_le
  have hh := homogSubst_one _ (W.quadraticTwist t n).natDegree_h_le
  ext : 1
  · rw [CoordChange.smul_f, quadraticTwistCoordChange_M, Units.val_one, hf, hh]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, quadraticTwist_f,
      quadraticTwist_h, map_sub, map_mul, map_pow, map_ofNat]
    -- `(t - 2θ)² = t² - 4n` modulo `θ² - tθ + n`, so the twist is undone by `(t - 2θ)⁻²`.
    linear_combination (C ((hu.unit⁻¹ : Rˣ) : R) * (C t - 2 * C θ) + 1) * W.f * he -
      C ((hu.unit⁻¹ : Rˣ) : R) ^ 2 * (4 * W.f + W.h ^ 2) * hθ'
  · rw [CoordChange.smul_h, quadraticTwistCoordChange_M, Units.val_one, hh]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, quadraticTwist_h]
    linear_combination W.h * he

/-- **The two roots differ by the hyperelliptic involution.** The change of coordinates for the
conjugate root `t - θ` is that for `θ` followed by the involution `(x, y) ↦ (x, -y - h(x))`.
Together with `Model.map_quadraticTwistCoordChange`, this is the cocycle identity: an
automorphism `σ` of the coefficients fixing `W`, `t` and `n` and sending `θ` to `t - θ` conjugates
the isomorphism `W_{t,n} ≅ W` into its composite with the involution. -/
theorem quadraticTwistCoordChange_sub :
    W.quadraticTwistCoordChange (t := t) (θ := t - θ) (by convert hu.neg using 1; ring) =
      W.involution * W.quadraticTwistCoordChange hu := by
  ext : 1
  · simp
  · ext
    simp only [quadraticTwistCoordChange_e, CoordChange.mul_e, involution_e, Units.val_mul,
      Units.val_neg, Units.val_one, IsUnit.unit_spec]
    ring
  · rw [CoordChange.mul_t, involution_M, Units.val_one,
      homogSubst_one _ (W.quadraticTwistCoordChange hu).natDegree_t_le]
    simp only [quadraticTwistCoordChange_t, quadraticTwistCoordChange_e, involution_t,
      IsUnit.unit_spec, map_sub, map_mul, map_ofNat]
    ring

/-- The change of coordinates `quadraticTwistCoordChange` commutes with ring homomorphisms. -/
@[simp]
theorem map_quadraticTwistCoordChange {S : Type*} [CommRing S] (φ : R →+* S) :
    CoordChange.map φ (W.quadraticTwistCoordChange hu) =
      (W.map φ).quadraticTwistCoordChange (t := φ t) (θ := φ θ)
        (by simpa [map_ofNat] using hu.map φ) := by
  ext : 1
  · simp
  · ext
    simp [map_ofNat]
  · simp [Polynomial.map_mul]

end Model

/-! ### Genus one -/

namespace Model

variable {R : Type*} [CommRing R]

/-- **The quadratic twist of a Weierstrass curve as a genus-one model.** When `D = t² - 4n` is a
unit, the model of `WeierstrassCurve.quadraticTwistOf t n` is the quadratic twist of the model of
`E`, moved by the rescaling `CoordChange.rescale D = ([[1, 0], [0, D]], D, 0)`, that is
`x = x' / D`, `y = y' / D`. -/
theorem ofWeierstrass_quadraticTwistOf (E : WeierstrassCurve R) (t n : R)
    (hD : IsUnit (t ^ 2 - 4 * n)) :
    ofWeierstrass (E.quadraticTwistOf t n) =
      CoordChange.rescale (g := 1) hD.unit • (ofWeierstrass E).quadraticTwist t n := by
  have hu : (hD.unit : R) = t ^ 2 - 4 * n := hD.unit_spec
  generalize hD.unit = u at hu ⊢
  -- Up to the scalar `u`, the matrix `[[1, 0], [0, u]]` is `[[u⁻¹, 0], [0, 1]]`, which substitutes
  -- `x = u⁻¹ x'`.
  have hM : (!![1, 0; 0, (u : R)] : Matrix (Fin 2) (Fin 2) R) =
      (u : R) • !![((u⁻¹ : Rˣ) : R), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hv : C (u : R) * C ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← C_mul, Units.mul_inv, C_1]
  ext : 1
  · rw [CoordChange.smul_f, CoordChange.coe_rescale_M, CoordChange.rescale_e,
      CoordChange.rescale_t, pow_one, hM, homogSubst_smul_matrix, homogSubst_smul_matrix,
      homogSubst_eq_comp _ ((ofWeierstrass E).quadraticTwist t n).natDegree_f_le,
      homogSubst_eq_comp _ ((ofWeierstrass E).quadraticTwist t n).natDegree_h_le]
    simp only [quadraticTwist_f, quadraticTwist_h, ofWeierstrass_f, ofWeierstrass_h,
      WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.a₄_quadraticTwistOf,
      WeierstrassCurve.a₆_quadraticTwistOf]
    rw [← hu]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_sub, map_mul, map_pow,
      map_ofNat, map_zero, add_zero, smul_eq_C_mul, zero_pow two_ne_zero, mul_zero, sub_zero]
    set U := C (u : R)
    set V := C ((u⁻¹ : Rˣ) : R)
    -- After the substitution, the coefficient of `X ^ (3 - k)` on the right is
    -- `c_k (U V) ^ (5 - k)` for the coefficient `c_k` on the left. Since `U V = 1`, each
    -- difference `c_k ((U V) ^ m - 1)` is `c_k (1 + U V + ⋯ + (U V) ^ (m - 1)) (U V - 1)`, and
    -- these geometric sums are the coefficients of `hv` below.
    linear_combination (-(X ^ 3 * (1 + U * V + (U * V) ^ 2 + (U * V) ^ 3 + (U * V) ^ 4) +
      (C E.a₂ * U - C n * C E.a₁ ^ 2) * X ^ 2 * (1 + U * V + (U * V) ^ 2 + (U * V) ^ 3) +
      (C E.a₄ * U ^ 2 - 2 * C n * C E.a₁ * C E.a₃ * U) * X * (1 + U * V + (U * V) ^ 2) +
      (C E.a₆ * U ^ 3 - C n * C E.a₃ ^ 2 * U ^ 2) * (1 + U * V))) * hv
  · rw [CoordChange.smul_h, CoordChange.coe_rescale_M, CoordChange.rescale_e,
      CoordChange.rescale_t, pow_one, hM, homogSubst_smul_matrix,
      homogSubst_eq_comp _ ((ofWeierstrass E).quadraticTwist t n).natDegree_h_le]
    simp only [quadraticTwist_h, ofWeierstrass_h, WeierstrassCurve.a₁_quadraticTwistOf,
      WeierstrassCurve.a₃_quadraticTwistOf]
    rw [← hu]
    simp only [add_comp, mul_comp, C_comp, X_comp, map_mul, map_pow, map_zero, add_zero,
      smul_eq_C_mul, mul_zero, zero_add]
    set U := C (u : R)
    set V := C ((u⁻¹ : Rˣ) : R)
    -- As above, with `(U V) ^ 2 - 1 = (1 + U V) (U V - 1)` and `U V - 1`.
    linear_combination (-(C t * C E.a₁ * X * (1 + U * V) + C t * C E.a₃ * U)) * hv

end Model

/-! ### Examples -/

section Examples

open Model

/-- In characteristic `2`, the Artin–Schreier twist of `y² + y = x⁵` by `(t, n) = (1, 1)` is
`y² + y = x⁵ + 1`, with `D = 1`. -/
example : (⟨X ^ 5, 1, by compute_degree!, by simp⟩ : Model (ZMod 2) 2).quadraticTwist 1 1 =
    ⟨X ^ 5 + 1, 1, by compute_degree!, by simp⟩ := by
  ext : 1
  · have h3 : ((1 : ZMod 2) ^ 2 - 4 * 1) = 1 := by decide
    rw [quadraticTwist_f, h3, C_1, one_mul, one_mul]
    dsimp only
    rw [one_pow, CharTwo.sub_eq_add]
  · simp

/-- At `D = 0`, for instance `(t, n) = (2, 1)`, the twist has discriminant `0` in every genus. -/
example {R : Type*} [CommRing R] {g : ℕ} (W : Model R g) : (W.quadraticTwist 2 1).Δ = 0 := by
  norm_num [Δ_quadraticTwist]

end Examples

end TauCeti.HyperellipticCurve
