/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# The real part of a point of a torus and its polar decomposition

A point `t` of the diagonalizable group `D(X)` over a field `k` is a character `t : X →* kˣ` of its
character group `X` (`TauCeti.DiagonalizableGroup.charOfPoint`). Fix an embedding `ι : k →+* ℂ` and
a positive real number `q ≠ 1`. The *real part* of `t` is the additive map
```
ν : X → ℝ,   ν(x) = log_q |ι (x(t))|,
```
an element of the real cocharacter space `Hom(X, ℝ)`. So `|ι (x(t))| = q ^ ν(x)`, and the `ι`-weight
of `x(t)` relative to `q` is `2 ν(x)`. The main example is the dual torus `D(X)` of an unramified
reductive group over a local field with residue cardinality `q`, with `t` representing the Satake
class of a spherical representation. Over `ℂ`, `ν` vanishes exactly when `t` lies in the maximal
compact subgroup.

Over `ℂ` the point is recovered from its real part and its *compact part* `t_c : X →* Circle`, by
the polar decomposition `t = t_c · q ^ ν`, and the two factors are unique. All of this is natural in
`X`. In particular, for an automorphism `σ` of `X`, such as the one given by an outer Frobenius,
`t` is fixed by `σ` exactly when both `t_c` and `ν` are.

Only the multiplication of `X` matters here, so the statements are made for a monoid `X` and points
over a commutative semiring `k`.

## Main definitions

* `TauCeti.DiagonalizableGroup.realPart ι q t`: the real part `x ↦ log_q |ι (t x)|`.
* `TauCeti.DiagonalizableGroup.realPoint q ν`: the point `q ^ ν` of the torus over `ℂ`.
* `TauCeti.DiagonalizableGroup.compactPart t`: the compact part `x ↦ t x / |t x|` of a complex
  point.

## Main results

* `TauCeti.DiagonalizableGroup.norm_apply_eq_rpow_realPart`,
  `TauCeti.DiagonalizableGroup.iotaWeight_apply_eq_two_mul_realPart`: absolute values and
  `ι`-weights of the values of a point, from its real part.
* `TauCeti.DiagonalizableGroup.realPart_comp`, `TauCeti.DiagonalizableGroup.realPoint_comp` and
  `TauCeti.DiagonalizableGroup.compactPart_comp`: the real part, the point `q ^ ν` and the compact
  part are natural in the character group.
* `TauCeti.DiagonalizableGroup.realPart_pow_pow`: replacing `(q, t)` by `(q ^ d, t ^ d)` does not
  change the real part, so real parts at places of different residue cardinalities can be compared.
* `TauCeti.DiagonalizableGroup.compactPart_mul_realPoint` and
  `TauCeti.DiagonalizableGroup.existsUnique_toUnits_comp_mul_realPoint`: the polar decomposition.
* `TauCeti.DiagonalizableGroup.compactPart_toUnits_comp_mul_realPoint` and
  `TauCeti.DiagonalizableGroup.realPart_toUnits_comp_mul_realPoint`: the two factors of
  `c · q ^ ν` are `c` and `ν`.
* `TauCeti.DiagonalizableGroup.eq_iff_compactPart_and_realPart` and
  `TauCeti.DiagonalizableGroup.comp_eq_self_iff_compactPart_and_realPart`: a point is determined by
  its compact and real parts, and is fixed by an endomorphism of the character group exactly when
  they are.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
-/

public section

open Real

namespace TauCeti.DiagonalizableGroup

variable {X Y k : Type*} [Monoid X] [Monoid Y] [CommSemiring k]

/-! ### The real part -/

section RealPart

variable (ι : k →+* ℂ) (q : ℝ)

/-- The **real part** of a point `t : X →* kˣ` of the diagonalizable group `D(X)`, relative to an
embedding `ι` of `k` into `ℂ` and a real number `q`: the additive map `x ↦ log_q |ι (t x)|` on the
character group. -/
noncomputable def realPart (t : X →* kˣ) : Additive X →+ ℝ where
  toFun x := logb q ‖ι (t x.toMul)‖
  map_zero' := by simp
  map_add' x y := by
    simp only [toMul_add, map_mul, Units.val_mul, norm_mul]
    exact logb_mul (norm_ne_zero_iff.mpr ((t _).isUnit.map ι).ne_zero)
      (norm_ne_zero_iff.mpr ((t _).isUnit.map ι).ne_zero)

@[simp]
theorem realPart_apply (t : X →* kˣ) (x : Additive X) :
    realPart ι q t x = logb q ‖ι (t x.toMul)‖ :=
  (rfl)

variable {q} in
/-- The absolute value of a character `x` at `t` is `q` raised to the value of the real part. -/
theorem norm_apply_eq_rpow_realPart (hq₀ : 0 < q) (hq₁ : q ≠ 1) (t : X →* kˣ) (x : X) :
    ‖ι (t x)‖ = q ^ realPart ι q t (.ofMul x) := by
  rw [realPart_apply, toMul_ofMul, rpow_logb hq₀ hq₁
    (norm_pos_iff.mpr ((t x).isUnit.map ι).ne_zero)]

/-- The real part is natural in the coefficients: the real part, relative to `ι`, of the point
obtained from `t` by applying `φ : k' → k` is the real part of `t` relative to `ι ∘ φ`. For `ι` the
identity of `ℂ`, this expresses every real part as that of a complex point. -/
theorem realPart_map_comp {k' : Type*} [CommSemiring k'] (φ : k' →+* k) (t : X →* k'ˣ) :
    realPart ι q ((Units.map (φ : k' →* k)).comp t) = realPart (ι.comp φ) q t := by
  ext x
  simp

@[simp]
theorem realPart_one : realPart ι q (1 : X →* kˣ) = 0 := by
  ext x
  simp

@[simp]
theorem realPart_mul (t u : X →* kˣ) :
    realPart ι q (t * u) = realPart ι q t + realPart ι q u := by
  refine AddMonoidHom.ext fun x ↦ ?_
  simp only [realPart_apply, add_apply, mul_apply, Units.val_mul, map_mul, norm_mul]
  exact logb_mul (norm_ne_zero_iff.mpr ((t _).isUnit.map ι).ne_zero)
    (norm_ne_zero_iff.mpr ((u _).isUnit.map ι).ne_zero)

@[simp]
theorem realPart_inv (t : X →* kˣ) : realPart ι q t⁻¹ = -realPart ι q t :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← realPart_mul, ← realPart_one ι q]
    exact congrArg _ (inv_mul_cancel t)

@[simp]
theorem realPart_pow (t : X →* kˣ) (n : ℕ) : realPart ι q (t ^ n) = n • realPart ι q t :=
  AddMonoidHom.ext fun x ↦ by simp [logb_pow]

/-- The real part is natural in the character group. For an automorphism `f` of the character group,
such as an element of the Weyl group or an outer Frobenius, this is its equivariance. -/
@[simp]
theorem realPart_comp (t : X →* kˣ) (f : Y →* X) :
    realPart ι q (t.comp f) = (realPart ι q t).comp f.toAdditive := by
  ext y
  simp

/-- The real part relative to `q` is `d` times the real part relative to `q ^ d`. -/
theorem nsmul_realPart_pow (t : X →* kˣ) {d : ℕ} (hd : d ≠ 0) :
    d • realPart ι (q ^ d) t = realPart ι q t := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [smul_apply, realPart_apply, nsmul_eq_mul, logb, log_pow]
  field_simp

/-- Replacing `q` and `t` by their `d`-th powers does not change the real part. This is the effect
of passing to a place of residue degree `d`. -/
theorem realPart_pow_pow (t : X →* kˣ) {d : ℕ} (hd : d ≠ 0) :
    realPart ι (q ^ d) (t ^ d) = realPart ι q t := by
  rw [realPart_pow, nsmul_realPart_pow ι q t hd]

variable {q} in
/-- The real part of `t` vanishes exactly when every character has absolute value `1` at `t`. -/
theorem realPart_eq_zero_iff (hq₀ : 0 < q) (hq₁ : q ≠ 1) {t : X →* kˣ} :
    realPart ι q t = 0 ↔ ∀ x, ‖ι (t x)‖ = 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  · rw [norm_apply_eq_rpow_realPart ι hq₀ hq₁, h, zero_apply, rpow_zero]
  · rw [realPart_apply, h, logb_one, zero_apply]

/-- A point of finite order has real part `0`. -/
theorem realPart_eq_zero_of_pow_eq_one {t : X →* kˣ} {n : ℕ} (hn : n ≠ 0) (ht : t ^ n = 1) :
    realPart ι q t = 0 :=
  (smul_eq_zero_iff_right hn).mp <| by rw [← realPart_pow, ht, realPart_one]

end RealPart

/-- The `ι`-weight of the value of a character `x` at `t` is twice the value of the real part. -/
theorem iotaWeight_apply_eq_two_mul_realPart {k : Type*} [Field k] (ι : k →+* ℂ) (q : ℝ)
    (t : X →* kˣ) (x : X) :
    iotaWeight ι q (t x : k) = 2 * realPart ι q t (.ofMul x) := by
  rw [iotaWeight_def, realPart_apply, toMul_ofMul]

/-! ### The polar decomposition over `ℂ` -/

section Polar

variable {q : ℝ}

/-- The point `q ^ ν` of the torus over `ℂ` attached to a real cocharacter `ν`: the composite of `ν`
with the one-parameter subgroup `r ↦ exp (r · log q)` of `ℂˣ`. For `q > 0` its value at a character
`x` is `q ^ ν(x)` (`TauCeti.DiagonalizableGroup.coe_realPoint_apply`). -/
noncomputable def realPoint (q : ℝ) (ν : Additive X →+ ℝ) : X →* ℂˣ :=
  (expUnitHom (log q : ℂ)).toMonoidHom.comp (AddMonoidHom.toMultiplicativeRight ν)

@[simp]
theorem coe_realPoint_apply (hq : 0 < q) (ν : Additive X →+ ℝ) (x : X) :
    (realPoint q ν x : ℂ) = ((q ^ ν (.ofMul x) : ℝ) : ℂ) := by
  simp [realPoint, coe_expUnitHom_complex, -expUnitHom_apply, rpow_def_of_pos hq, mul_comm]

@[simp]
theorem realPoint_zero (q : ℝ) : realPoint q (0 : Additive X →+ ℝ) = 1 := by
  ext x
  simp [realPoint]

@[simp]
theorem realPoint_add (q : ℝ) (ν ν' : Additive X →+ ℝ) :
    realPoint q (ν + ν') = realPoint q ν * realPoint q ν' := by
  ext x
  simp [realPoint]

@[simp]
theorem realPoint_neg (q : ℝ) (ν : Additive X →+ ℝ) : realPoint q (-ν) = (realPoint q ν)⁻¹ := by
  ext x
  simp [realPoint]

@[simp]
theorem realPoint_nsmul (q : ℝ) (n : ℕ) (ν : Additive X →+ ℝ) :
    realPoint q (n • ν) = realPoint q ν ^ n := by
  ext x
  simp [realPoint, -nsmul_eq_mul]

/-- The point `q ^ ν` is natural in the character group. -/
@[simp]
theorem realPoint_comp (q : ℝ) (ν : Additive X →+ ℝ) (f : Y →* X) :
    realPoint q (ν.comp f.toAdditive) = (realPoint q ν).comp f := by
  ext y
  simp [realPoint]

/-- The **compact part** `x ↦ t x / |t x|` of a complex point `t` of a torus. -/
noncomputable def compactPart (t : X →* ℂˣ) : X →* Circle :=
  -- `Circle` is by definition the submonoid `Submonoid.unitSphere ℂ`.
  ((Units.coeHom ℂ).comp (complexAngularCharacter.toMonoidHom.comp t)).codRestrict
    (Submonoid.unitSphere ℂ) fun x ↦ mem_sphere_zero_iff_norm.mpr (by simp)

@[simp]
theorem coe_compactPart_apply (t : X →* ℂˣ) (x : X) :
    (compactPart t x : ℂ) = t x / ‖(t x : ℂ)‖ :=
  coe_complexAngularCharacter_apply (t x)

@[simp]
theorem compactPart_one : compactPart (1 : X →* ℂˣ) = 1 := by
  ext x
  simp

@[simp]
theorem compactPart_mul (t u : X →* ℂˣ) :
    compactPart (t * u) = compactPart t * compactPart u := by
  ext x
  simp [mul_div_mul_comm]

@[simp]
theorem compactPart_inv (t : X →* ℂˣ) : compactPart t⁻¹ = (compactPart t)⁻¹ := by
  ext x
  simp [div_eq_mul_inv, mul_comm]

@[simp]
theorem compactPart_pow (t : X →* ℂˣ) (n : ℕ) : compactPart (t ^ n) = compactPart t ^ n := by
  ext x
  simp [div_pow]

/-- The compact part is natural in the character group. -/
@[simp]
theorem compactPart_comp (t : X →* ℂˣ) (f : Y →* X) :
    compactPart (t.comp f) = (compactPart t).comp f := by
  ext y
  simp

/-- The real part of `q ^ ν` is `ν`. -/
@[simp]
theorem realPart_realPoint (hq₀ : 0 < q) (hq₁ : q ≠ 1) (ν : Additive X →+ ℝ) :
    realPart (.id ℂ) q (realPoint q ν) = ν := by
  refine AddMonoidHom.ext fun x ↦ ?_
  simp [hq₀, hq₁, abs_of_pos (rpow_pos_of_pos hq₀ _)]

/-- The compact part of `q ^ ν` is trivial. -/
@[simp]
theorem compactPart_realPoint (q : ℝ) (ν : Additive X →+ ℝ) :
    compactPart (realPoint q ν) = 1 := by
  ext x
  simp [realPoint, coe_expUnitHom_complex, -expUnitHom_apply, Complex.norm_exp]

/-- The inclusion of the unit circle has real part `0`. By naturality, so has every point with
values in the unit circle. -/
@[simp]
theorem realPart_toUnits (q : ℝ) : realPart (.id ℂ) q Circle.toUnits = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  simp

/-- The inclusion of the unit circle has the identity as compact part. By naturality, every point
with values in the unit circle is its own compact part. -/
@[simp]
theorem compactPart_toUnits : compactPart Circle.toUnits = .id Circle := by
  ext x
  simp

/-- The real part of a point `c · q ^ ν`, with `c` valued in the unit circle, is `ν`. -/
theorem realPart_toUnits_comp_mul_realPoint (hq₀ : 0 < q) (hq₁ : q ≠ 1) (c : X →* Circle)
    (ν : Additive X →+ ℝ) :
    realPart (.id ℂ) q (Circle.toUnits.comp c * realPoint q ν) = ν := by
  simp [hq₀, hq₁]

/-- The compact part of a point `c · q ^ ν`, with `c` valued in the unit circle, is `c`. -/
theorem compactPart_toUnits_comp_mul_realPoint (q : ℝ) (c : X →* Circle) (ν : Additive X →+ ℝ) :
    compactPart (Circle.toUnits.comp c * realPoint q ν) = c := by
  simp

/-- **The polar decomposition** `t = t_c · q ^ ν` of a complex point of a torus into its compact
part and `q` raised to its real part. -/
theorem compactPart_mul_realPoint (hq₀ : 0 < q) (hq₁ : q ≠ 1) (t : X →* ℂˣ) :
    Circle.toUnits.comp (compactPart t) * realPoint q (realPart (.id ℂ) q t) = t := by
  ext x
  simp [hq₀, rpow_logb hq₀ hq₁ (norm_pos_iff.mpr (t x).ne_zero)]

/-- **Uniqueness of the polar decomposition**: a complex point of a torus is in exactly one way the
product of a point with values in the unit circle and a point `q ^ ν`. -/
theorem existsUnique_toUnits_comp_mul_realPoint (hq₀ : 0 < q) (hq₁ : q ≠ 1) (t : X →* ℂˣ) :
    ∃! p : (X →* Circle) × (Additive X →+ ℝ),
      Circle.toUnits.comp p.1 * realPoint q p.2 = t := by
  refine ⟨(compactPart t, realPart (.id ℂ) q t), compactPart_mul_realPoint hq₀ hq₁ t, ?_⟩
  rintro ⟨c, ν⟩ rfl
  rw [compactPart_toUnits_comp_mul_realPoint, realPart_toUnits_comp_mul_realPoint hq₀ hq₁]

/-- Two complex points of a torus are equal exactly when their compact parts and their real parts
are. -/
theorem eq_iff_compactPart_and_realPart (hq₀ : 0 < q) (hq₁ : q ≠ 1) {t u : X →* ℂˣ} :
    t = u ↔ compactPart t = compactPart u ∧ realPart (.id ℂ) q t = realPart (.id ℂ) q u := by
  refine ⟨fun h ↦ by simp [h], fun ⟨hc, hν⟩ ↦ ?_⟩
  rw [← compactPart_mul_realPoint hq₀ hq₁ t, hc, hν, compactPart_mul_realPoint hq₀ hq₁]

/-- A complex point `t` is fixed by an endomorphism `f` of the character group exactly when its
compact part and its real part are. For the action of an outer Frobenius this says that both factors
of a Frobenius-fixed point are fixed by Frobenius. -/
theorem comp_eq_self_iff_compactPart_and_realPart (hq₀ : 0 < q) (hq₁ : q ≠ 1) {t : X →* ℂˣ}
    {f : X →* X} :
    t.comp f = t ↔ (compactPart t).comp f = compactPart t ∧
      (realPart (.id ℂ) q t).comp f.toAdditive = realPart (.id ℂ) q t := by
  rw [← compactPart_comp, ← realPart_comp, eq_iff_compactPart_and_realPart hq₀ hq₁]

end Polar

end TauCeti.DiagonalizableGroup
