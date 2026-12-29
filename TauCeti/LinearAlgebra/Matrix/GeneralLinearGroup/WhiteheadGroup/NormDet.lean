/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WhiteheadGroup.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Detecting elements of the Whitehead group by unitary characters

Let `χ : G →* Circle` be a unitary character of a group `G`. It extends to a ring homomorphism
`ℤ[G] →+* ℂ`, and the determinant of `K₁(ℂ)` gives a homomorphism `K₁(ℤ[G]) →* ℂˣ`. This sends a
trivial unit `±g` to `±χ(g)`, a complex number of absolute value one, so the absolute value of the
determinant is a homomorphism

  `Wh(G) →* ℝˣ`, `[A] ↦ |det χ(A)|`.

A class with a value different from `1` has infinite order in `Wh(G)`.

For the cyclic group of order five with generator `t`, the element `t + t⁴ - 1` of the group ring
is a unit, with inverse `t² + t³ - 1`. At the character `t ↦ e^{2πi/5}` it takes the value
`2 cos (2π/5) - 1 = -ψ²`, where `ψ = (1 - √5)/2` is the conjugate of the golden ratio, and
`ψ² = (3 - √5)/2 < 1`. So its class has infinite order and `Wh(ℤ/5)` is infinite: this is the
standard example of a group with nontrivial Whitehead group.

## Main definitions

* `TauCeti.WhiteheadGroup.normDet`: the homomorphism `Wh(G) →* ℝˣ` of a unitary character.
* `TauCeti.zmodFiveUnit`: the unit `t + t⁴ - 1` of `ℤ[ℤ/5]`.

## Main results

* `TauCeti.WhiteheadGroup.not_isOfFinOrder_of_normDet_ne_one`: a class with
  `|det χ(A)| ≠ 1` has infinite order.
* `TauCeti.WhiteheadGroup.not_isOfFinOrder_mk_zmodFiveUnit`: the class of `t + t⁴ - 1` in
  `Wh(ℤ/5)` has infinite order.
* `TauCeti.WhiteheadGroup.instInfiniteZModFive`: `Wh(ℤ/5)` is infinite.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, Example 6.6.
-/

public section

noncomputable section

namespace TauCeti

namespace WhiteheadGroup

variable {G : Type*} [Group G]

/-- The homomorphism `Wh(G) →* ℝˣ` attached to a unitary character `χ` of `G`: extend `χ` to a
ring homomorphism `ℤ[G] →+* ℂ`, take the determinant in `K₁(ℂ)`, and then its absolute value. -/
def normDet (χ : G →* Circle) : WhiteheadGroup G →* ℝˣ :=
  lift ((Units.map (normHom : ℂ →*₀ ℝ).toMonoidHom).comp <| (AlgebraicK1.det ℂ).comp <|
    AlgebraicK1.map (MonoidAlgebra.lift ℤ ℂ G (Circle.coeHom.comp χ)).toRingHom) fun p ↦ by
      have hχ : ‖Circle.coeHom (χ p.2)‖ = 1 := by
        rw [show Circle.coeHom (χ p.2) = (χ p.2 : ℂ) from Circle.coeHom_apply _, Circle.norm_coe]
      ext
      rcases Int.units_eq_one_or p.1 with h | h <;> simp [h, hχ]

/-- The value of `normDet χ` on the class of `x : K₁(ℤ[G])` is `|det χ(x)|`. -/
@[simp]
theorem coe_normDet_mk (χ : G →* Circle) (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    (normDet χ (mk G x) : ℝ) = ‖(AlgebraicK1.det ℂ (AlgebraicK1.map
      (MonoidAlgebra.lift ℤ ℂ G (Circle.coeHom.comp χ)).toRingHom x) : ℂ)‖ := by
  simp [normDet]

/-- The value of `normDet χ` on the class of a unit `u` of `ℤ[G]` is `|χ(u)|`. -/
theorem coe_normDet_mk_ofUnits (χ : G →* Circle) (u : (MonoidAlgebra ℤ G)ˣ) :
    (normDet χ (mk G (AlgebraicK1.ofUnits _ u)) : ℝ) =
      ‖MonoidAlgebra.lift ℤ ℂ G (Circle.coeHom.comp χ) u‖ := by
  simp

/-- `normDet` is natural in the group: evaluating it at `χ` after the map of Whitehead groups
induced by `φ : G →* H` is evaluating it at the character `χ ∘ φ` of `G`. -/
@[simp]
theorem normDet_map {H : Type*} [Group H] (χ : H →* Circle) (φ : G →* H) (x : WhiteheadGroup G) :
    normDet χ (map φ x) = normDet (χ.comp φ) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  have h : (MonoidAlgebra.lift ℤ ℂ H (Circle.coeHom.comp χ)).toRingHom.comp
      (MonoidAlgebra.mapDomainRingHom ℤ φ) =
        (MonoidAlgebra.lift ℤ ℂ G (Circle.coeHom.comp (χ.comp φ))).toRingHom := by
    ext <;> simp
  ext
  rw [map_mk, coe_normDet_mk, coe_normDet_mk, AlgebraicK1.map_map, h]

/-- The values of `normDet χ` are positive. -/
theorem normDet_pos (χ : G →* Circle) (x : WhiteheadGroup G) : 0 < (normDet χ x : ℝ) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [coe_normDet_mk]
  exact norm_pos_iff.2 (Units.ne_zero _)

/-- An element of the Whitehead group at which some `normDet χ` differs from `1` has infinite
order. -/
theorem not_isOfFinOrder_of_normDet_ne_one {χ : G →* Circle} {x : WhiteheadGroup G}
    (hx : normDet χ x ≠ 1) : ¬ IsOfFinOrder x := fun h ↦
  hx <| Units.ext <|
    (Units.isOfFinOrder_val.2 ((normDet χ).isOfFinOrder h)).eq_one (normDet_pos χ x).le

end WhiteheadGroup

/-! ### The cyclic group of order five -/

/-- The unit `t + t⁴ - 1` of the integral group ring of the cyclic group of order five with
generator `t`. Its inverse is `t² + t³ - 1`. -/
def zmodFiveUnit : (MonoidAlgebra ℤ (Multiplicative (ZMod 5)))ˣ :=
  let t := MonoidAlgebra.of ℤ (Multiplicative (ZMod 5)) (.ofAdd 1)
  have ht : t ^ 5 = 1 := by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one]
  Units.mkOfMulEqOne (t + t ^ 4 - 1) (t ^ 2 + t ^ 3 - 1) (by linear_combination (t + t ^ 2) * ht)

/-- `zmodFiveUnit` is `t + t⁴ - 1`. -/
@[simp]
theorem coe_zmodFiveUnit :
    (zmodFiveUnit : MonoidAlgebra ℤ (Multiplicative (ZMod 5))) =
      .of ℤ _ (.ofAdd 1) + .of ℤ _ (.ofAdd 1) ^ 4 - 1 :=
  (rfl)

/-- The inverse of `zmodFiveUnit` is `t² + t³ - 1`. -/
@[simp]
theorem coe_inv_zmodFiveUnit :
    ((zmodFiveUnit⁻¹ : (MonoidAlgebra ℤ (Multiplicative (ZMod 5)))ˣ) :
      MonoidAlgebra ℤ (Multiplicative (ZMod 5))) =
      .of ℤ _ (.ofAdd 1) ^ 2 + .of ℤ _ (.ofAdd 1) ^ 3 - 1 :=
  (rfl)

namespace WhiteheadGroup

/-- At the character `t ↦ e^{2πi/5}`, the homomorphism `normDet` takes the value
`ψ² = (3 - √5)/2` on the class of `t + t⁴ - 1`. -/
theorem coe_normDet_zmodFiveUnit :
    (normDet (ZMod.toCircle (N := 5)).toMonoidHom
      (mk _ (AlgebraicK1.ofUnits _ zmodFiveUnit)) : ℝ) = Real.goldenConj ^ 2 := by
  let ζ : ℂ := (ZMod.toCircle (1 : ZMod 5) : Circle)
  have hζ : ζ = Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I) := by
    simpa using congrArg ((↑) : Circle → ℂ) (ZMod.toCircle_intCast_eq_circleExp (n := 5) 1)
  have hζ4 : ζ ^ 4 = ζ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, ← Circle.coe_pow, ZMod.toCircle_pow_eq_one (n := 5) 1, Circle.coe_one]
  have hsum : ζ + ζ ^ 4 - 1 = ((-Real.goldenConj ^ 2 : ℝ) : ℂ) := by
    rw [hζ4, hζ, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos,
      ← Complex.ofReal_cos, Real.goldenConj_sq]
    have h := congrArg (Complex.ofReal) two_mul_cos_two_pi_div_five_eq_neg_goldenConj
    push_cast at h ⊢
    rw [h]
    ring
  have hχ : Circle.coeHom.comp (ZMod.toCircle (N := 5)).toMonoidHom (.ofAdd 1) = ζ := by
    rw [MonoidHom.comp_apply, AddChar.toMonoidHom_apply, toAdd_ofAdd]
    exact Circle.coeHom_apply _
  rw [coe_normDet_mk_ofUnits, coe_zmodFiveUnit, map_sub, map_add, map_pow, MonoidAlgebra.lift_of,
    map_one (MonoidAlgebra.lift ℤ ℂ _ _), hχ, hsum, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- **The class of `t + t⁴ - 1` in the Whitehead group of the cyclic group of order five has
infinite order.** -/
theorem not_isOfFinOrder_mk_zmodFiveUnit :
    ¬ IsOfFinOrder (mk _ (AlgebraicK1.ofUnits _ zmodFiveUnit)) := by
  refine not_isOfFinOrder_of_normDet_ne_one (χ := (ZMod.toCircle (N := 5)).toMonoidHom)
    fun h ↦ ?_
  have h' := congrArg Units.val h
  rw [coe_normDet_zmodFiveUnit, Units.val_one, Real.goldenConj_sq] at h'
  exact Real.goldenConj_neg.ne (by linarith)

/-- **The Whitehead group of the cyclic group of order five is infinite.** -/
instance instInfiniteZModFive : Infinite (WhiteheadGroup (Multiplicative (ZMod 5))) := by
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  exact not_isOfFinOrder_mk_zmodFiveUnit (isOfFinOrder_of_finite _)

end WhiteheadGroup

end TauCeti
