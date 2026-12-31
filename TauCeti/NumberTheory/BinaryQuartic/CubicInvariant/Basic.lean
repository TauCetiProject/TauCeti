/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition
public import TauCeti.NumberTheory.BinaryQuartic.Covariant
public import TauCeti.NumberTheory.BinaryQuartic.CurveIJ
public import TauCeti.NumberTheory.BinaryQuartic.Projective
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Norm.NonZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cubic invariant of a binary quartic

Let `K` be a field of characteristic other than `2` and `3`, and let `g` be a binary quartic over
`K` with invariants `I` and `J`. Its Jacobian is the curve `E_{I,J} : Y² = X³ - 27IX - 27J`, whose
cubic algebra is `A = K[T]/(T³ - 27IT - 27J)`. In `A` the element `φ = -T/3` is a root of
`X³ - 3IX + J`, and the *irrational covariant* of `g` is

`G(x, y) = (4φ g(x, y) + g₄(x, y))/3 ∈ A`,

with `g₄` the quartic covariant. Its norm is the square of the sextic covariant,
`N(G(x, y)) = g₆(x, y)²`, so `G(x, y)` is a unit exactly when `g₆(x, y) ≠ 0`; call such a point
`(x, y)` admissible. The class of `G(x, y)` in `M = Aˣ/(Aˣ)²` is the same at all admissible
points. This class `z(g)` is the **cubic invariant** of `g`. It depends only on the `PGL₂(K)`-orbit
of `g`, it has trivial norm class, and it commutes with extension of the base field.

At a point of `z² = g(x, y)` with `z ≠ 0`, the `X`-coordinate of the `2`-covering map to `E_{I,J}`
is `3g₄/(4z²)`, and `X - T = (3/(2z))² G(x, y)`. This is how the cubic invariant of a soluble
quartic is compared with the `X - T` descent map of `E_{I,J}`.

## Main definitions

* `TauCeti.BinaryQuartic.irrationalCovariant I J f x y`: the element `G(x, y)`.
* `TauCeti.BinaryQuartic.cubicInvariantAt I J f x y hu`: its square class, at an admissible point.

## Main results

* `TauCeti.BinaryQuartic.norm_irrationalCovariant`: `N(G(x, y)) = g₆(x, y)²`.
* `TauCeti.BinaryQuartic.isUnit_irrationalCovariant_iff`: `(x, y)` is admissible exactly when
  `g₆(x, y) ≠ 0`.
* `TauCeti.BinaryQuartic.exists_isUnit_irrationalCovariant`: an admissible point exists when
  `4I³ ≠ J²` and `K` does not have five elements.
* `TauCeti.BinaryQuartic.cubicInvariantAt_eq_cubicInvariantAt`: the cubic invariant does not
  depend on the admissible point.
* `TauCeti.BinaryQuartic.cubicInvariantAt_smul`: the cubic invariant is constant on
  `PGL₂(K)`-orbits.
* `TauCeti.BinaryQuartic.normM_cubicInvariantAt`: the cubic invariant has trivial norm class.
* `TauCeti.BinaryQuartic.localRes_cubicInvariantAt`: compatibility with field extensions.

## Implementation notes

The invariants `I` and `J` are arguments of `irrationalCovariant` and `cubicInvariantAt`, separate
from the form, so that two quartics with the same invariants have cubic invariants in the same
group. The covariant and the invariant are those of the text when `invI f = I` and `invJ f = J`.

## References

* J. E. Cremona, T. A. Fisher, *On the equivalence of binary quartics*, J. Symbolic Comput. 44
  (2009), 673–682, §2 and Proposition 6.
-/

public section

open Matrix WeierstrassCurve
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

variable {K : Type*} [Field K] {I J : K} {f : BinaryQuartic K} {x y x' y' : K}

/-! ### The irrational covariant -/

/-- The value of the cubic `f` of `E_{I,J}` at an element of an algebra. -/
private theorem aeval_f_curveIJ {B : Type*} [CommRing B] [Algebra K B] (I J : K) (t : B) :
    Polynomial.aeval t (curveIJ I J).toAffine.f =
      t ^ 3 - 27 * algebraMap K B I * t - 27 * algebraMap K B J := by
  simp only [Affine.f, curveIJ_a₂, curveIJ_a₄, curveIJ_a₆, map_add, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, map_zero, map_neg, map_ofNat]
  ring

/-- **The irrational covariant** `(4φ f(x, y) + f₄(x, y))/3` of a binary quartic `f` at `(x, y)`,
an element of the cubic algebra `K[T]/(T³ - 27IT - 27J)` of `E_{I,J}`, where `φ = -T/3`. It is
meant for a form `f` with invariants `I` and `J`. -/
noncomputable def irrationalCovariant (I J : K) (f : BinaryQuartic K) (x y : K) :
    (curveIJ I J).toAffine.A :=
  algebraMap K _ (eval (g₄ f) x y / 3) -
    algebraMap K _ (4 * eval f x y / 9) * AdjoinRoot.root (curveIJ I J).toAffine.f

/-- The irrational covariant as a linear element of the cubic algebra. -/
theorem irrationalCovariant_def (I J : K) (f : BinaryQuartic K) (x y : K) :
    irrationalCovariant I J f x y =
      algebraMap K _ (eval (g₄ f) x y / 3) -
        algebraMap K _ (4 * eval f x y / 9) * AdjoinRoot.root (curveIJ I J).toAffine.f :=
  (rfl)

/-- **The norm of the irrational covariant** is the square of the sextic covariant. -/
theorem norm_irrationalCovariant [NeZero (3 : K)] (hI : invI f = I) (hJ : invJ f = J) (x y : K) :
    Algebra.norm K (irrationalCovariant I J f x y) = MvPolynomial.eval ![x, y] (g₆ f) ^ 2 := by
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have h9 : (9 : K) ≠ 0 := by convert pow_ne_zero 2 h3 using 1; norm_num
  have h27 : (27 : K) ≠ 0 := by convert pow_ne_zero 3 h3 using 1; norm_num
  have h := syzygy_eval f x y
  rw [hI, hJ] at h
  rw [irrationalCovariant_def, Affine.norm_algebraMap_sub_mul_root, curveIJ_a₂, curveIJ_a₄,
    curveIJ_a₆]
  apply mul_left_cancel₀ h27
  rw [h]
  field_simp
  ring

/-- The irrational covariant is a unit exactly when its norm is nonzero. -/
private theorem isUnit_irrationalCovariant_iff_norm_ne_zero :
    IsUnit (irrationalCovariant I J f x y) ↔
      Algebra.norm K (irrationalCovariant I J f x y) ≠ 0 := by
  have := (curveIJ I J).toAffine.monic_f.free_adjoinRoot
  have := (curveIJ I J).toAffine.monic_f.finite_adjoinRoot
  rw [← isUnit_iff_ne_zero, Algebra.isUnit_norm_iff]

/-- The irrational covariant is a unit at `(x, y)` exactly when the sextic covariant does not
vanish there. -/
theorem isUnit_irrationalCovariant_iff [NeZero (3 : K)] (hI : invI f = I) (hJ : invJ f = J) :
    IsUnit (irrationalCovariant I J f x y) ↔ MvPolynomial.eval ![x, y] (g₆ f) ≠ 0 := by
  rw [isUnit_irrationalCovariant_iff_norm_ne_zero, norm_irrationalCovariant hI hJ,
    pow_ne_zero_iff two_ne_zero]

/-- The irrational covariant can only be a unit when the characteristic is not `3`: division by
`3` is zero in characteristic `3`. -/
theorem three_ne_zero_of_isUnit_irrationalCovariant
    (hu : IsUnit (irrationalCovariant I J f x y)) :
    (3 : K) ≠ 0 := by
  have : Nontrivial (curveIJ I J).toAffine.A :=
    AdjoinRoot.nontrivial _ (by rw [Affine.degree_f]; exact three_ne_zero)
  intro h3
  have h9 : (9 : K) = 0 := by linear_combination 3 * h3
  exact hu.ne_zero (by simp [irrationalCovariant_def, h3, h9])

/-- **Existence of an admissible point.** A binary quartic whose invariants satisfy `4I³ ≠ J²` has
a point at which the irrational covariant is a unit, unless `K` has five elements. Over `𝔽₅` the
sextic covariant can vanish at all six points of `ℙ¹`. -/
theorem exists_isUnit_irrationalCovariant (hK : Nat.card K ≠ 5) (hΔ : 4 * I ^ 3 - J ^ 2 ≠ 0)
    (hI : invI f = I) (hJ : invJ f = J) :
    ∃ x y : K, IsUnit (irrationalCovariant I J f x y) := by
  have h27 : (27 : K) * f.disc ≠ 0 := by rwa [disc_relation, hI, hJ]
  have hdisc : f.disc ≠ 0 := right_ne_zero_of_mul h27
  have : NeZero (3 : K) := ⟨fun h3 ↦ left_ne_zero_of_mul h27 (by linear_combination 9 * h3)⟩
  by_contra! h
  simp only [isUnit_irrationalCovariant_iff hI hJ, not_not] at h
  by_cases h2 : (2 : K) = 0
  · -- In characteristic `2` the end coefficients of `f₆` are `b³` and `-d³`, and `Δ = 0` when
    -- `b = d = 0`.
    have h1 := h 1 0
    have h3 := h 0 1
    simp only [eval_g₆, cons_val_zero, cons_val_one] at h1 h3
    have hb : f 1 = 0 := pow_eq_zero_iff three_ne_zero |>.mp <| by
      linear_combination h1 - (4 * f 0 ^ 2 * f 3 - 2 * f 0 * f 1 * f 2) * h2
    have hd : f 3 = 0 := pow_eq_zero_iff three_ne_zero |>.mp <| by
      linear_combination -h3 - (4 * f 1 * f 4 ^ 2 - 2 * f 2 * f 3 * f 4) * h2
    refine hdisc ?_
    rw [disc_def, hb, hd]
    linear_combination (128 * f 0 ^ 3 * f 4 ^ 3 - 64 * f 0 ^ 2 * f 2 ^ 2 * f 4 ^ 2 +
      8 * f 0 * f 2 ^ 4 * f 4) * h2
  · -- Otherwise `K` has at least six elements, so a form of degree six vanishing at all points of
    -- `K²` is zero.
    refine g₆_ne_zero hdisc ((g₆_isHomogeneous f).eq_zero_of_forall_eval_eq_zero_of_le_card
      (fun v ↦ ?_) ?_)
    · have hv : v = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hv, h]
    cases finite_or_infinite K
    · have := Fintype.ofFinite K
      rw [← Nat.cast_card, Nat.cast_le]
      have h0 : (Nat.card K : K) = 0 := by rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
      have h1 := Finite.one_lt_card (α := K)
      by_contra! h
      interval_cases Nat.card K
      · exact h2 (by exact_mod_cast h0)
      · exact three_ne_zero (α := K) (by exact_mod_cast h0)
      · exact mul_ne_zero h2 h2 (by linear_combination (h0 : ((4 : ℕ) : K) = 0))
      · exact hK rfl
    · exact Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk K)

/-- **Covariance of the irrational covariant**: `G(γ ⋆ f)(x, y) = (det γ)⁻² G(f)((x, y)γ)`. -/
theorem irrationalCovariant_twistedSMul (I J : K) (γ : GL (Fin 2) K) (f : BinaryQuartic K)
    (x y : K) :
    irrationalCovariant I J (twistedSMul γ f) x y =
      algebraMap K _ (((GeneralLinearGroup.det γ)⁻¹ : Kˣ) : K) ^ 2 *
        irrationalCovariant I J f (γ 0 0 * x + γ 1 0 * y) (γ 0 1 * x + γ 1 1 * y) := by
  simp only [irrationalCovariant_def, g₄_twistedSMul, eval_twistedSMul, mul_div_assoc,
    mul_left_comm (4 : K), map_mul, map_pow]
  ring

/-! ### The cubic invariant -/

/-- **The cubic invariant** of a binary quartic `f` evaluated at an admissible point `(x, y)`: the
class of the unit `G(x, y)` in the group `Aˣ/(Aˣ)²` of the curve `E_{I,J}`. For a form `f` with
invariants `I` and `J` it does not depend on the point (`cubicInvariantAt_eq_cubicInvariantAt`). -/
noncomputable def cubicInvariantAt (I J : K) (f : BinaryQuartic K) (x y : K)
    (hu : IsUnit (irrationalCovariant I J f x y)) : (curveIJ I J).toAffine.M :=
  QuotientGroup.mk hu.unit

/-- The cubic invariant is the square class of the irrational covariant. -/
theorem cubicInvariantAt_def (hu : IsUnit (irrationalCovariant I J f x y)) :
    cubicInvariantAt I J f x y hu = QuotientGroup.mk hu.unit :=
  (rfl)

/-- Two cubic invariants agree exactly when the irrational covariants differ by the square of a
unit of the cubic algebra. -/
theorem cubicInvariantAt_eq_iff {g : BinaryQuartic K}
    (hu : IsUnit (irrationalCovariant I J f x y))
    (hv : IsUnit (irrationalCovariant I J g x' y')) :
    cubicInvariantAt I J f x y hu = cubicInvariantAt I J g x' y' hv ↔
      ∃ w : (curveIJ I J).toAffine.Aˣ,
        (w : (curveIJ I J).toAffine.A) ^ 2 * irrationalCovariant I J f x y =
          irrationalCovariant I J g x' y' := by
  rw [cubicInvariantAt_def, cubicInvariantAt_def, powMonoidHom_range_mk_eq_mk_iff_exists_pow_mul]
  simp only [IsUnit.unit_spec]

/-- The cubic invariant is trivial exactly when the irrational covariant is a square. -/
theorem cubicInvariantAt_eq_one_iff (hu : IsUnit (irrationalCovariant I J f x y)) :
    cubicInvariantAt I J f x y hu = 1 ↔ IsSquare (irrationalCovariant I J f x y) := by
  rw [cubicInvariantAt_def, powMonoidHom_range_mk_eq_one_iff_exists_pow, isSquare_iff_exists_sq]
  simp only [IsUnit.unit_spec, eq_comm]

/-- **Cremona–Fisher's Lemma 1, cleared of denominators.** Over a commutative ring in which `φ` is
a root of `X³ - 3IX + J`, nine times the product of the values of `4φ f + f₄` at two points is a
square. -/
private theorem exists_nine_mul_mul_eq_sq {B : Type*} [CommRing B] (f : BinaryQuartic B) {φ : B}
    (h : φ ^ 3 - 3 * invI f * φ + invJ f = 0) (x y x' y' : B) :
    ∃ q, 9 * ((4 * φ * eval f x y + eval (g₄ f) x y) *
      (4 * φ * eval f x' y' + eval (g₄ f) x' y')) = q ^ 2 := by
  refine ⟨3 * (4 * f 0 * φ + 3 * f 1 ^ 2 - 8 * f 0 * f 2) * x ^ 2 * x' ^ 2 +
        6 * (f 1 * φ + f 1 * f 2 - 6 * f 0 * f 3) * (x ^ 2 * x' * y' + x * y * x' ^ 2) +
        (4 * f 2 ^ 2 - 9 * f 1 * f 3 + 2 * f 2 * φ - 2 * φ ^ 2) *
          (x ^ 2 * y' ^ 2 + y ^ 2 * x' ^ 2) +
        4 * (f 2 ^ 2 - 36 * f 0 * f 4 + 2 * f 2 * φ + φ ^ 2) * x * y * x' * y' +
        6 * (f 3 * φ + f 2 * f 3 - 6 * f 1 * f 4) * (x * y * y' ^ 2 + y ^ 2 * x' * y') +
        3 * (4 * f 4 * φ + 3 * f 3 ^ 2 - 8 * f 2 * f 4) * y ^ 2 * y' ^ 2, ?_⟩
  rw [invI_def, invJ_def] at h
  simp only [eval_def, g₄_def, cons_val_zero, cons_val_one, cons_val]
  linear_combination (-4 * (x * y' - y * x') ^ 2 *
    ((φ - 2 * f 2) * (x * y' - y * x') ^ 2 - 12 * x * y * x' * y' * f 2 -
      12 * f 0 * x ^ 2 * x' ^ 2 - 6 * f 1 * x * x' * (x * y' + y * x') -
      6 * f 3 * y * y' * (x * y' + y * x') - 12 * f 4 * y ^ 2 * y' ^ 2)) * h

/-- The product of the values of the irrational covariant at two points is a square in the cubic
algebra. -/
theorem isSquare_irrationalCovariant_mul (hI : invI f = I) (hJ : invJ f = J) (x y x' y' : K) :
    IsSquare (irrationalCovariant I J f x y * irrationalCovariant I J f x' y') := by
  by_cases h3 : (3 : K) = 0
  · have h9 : (9 : K) = 0 := by linear_combination 3 * h3
    simp [irrationalCovariant_def, h3, h9]
  let σ := algebraMap K (curveIJ I J).toAffine.A
  let T := AdjoinRoot.root (curveIJ I J).toAffine.f
  let s := σ 3⁻¹
  have hs : 3 * s = 1 := by
    rw [← map_ofNat σ 3, ← map_mul, mul_inv_cancel₀ h3, map_one]
  have hT : T ^ 3 - 27 * σ I * T - 27 * σ J = 0 := by
    rw [← aeval_f_curveIJ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hφ : (-(s * T)) ^ 3 - 3 * invI (σ ∘ f) * -(s * T) + invJ (σ ∘ f) = 0 := by
    rw [invI_comp, invJ_comp, hI, hJ]
    linear_combination (-s ^ 3) * hT -
      ((9 * s ^ 2 + 3 * s + 1) * (σ I * T + σ J) - σ I * T) * hs
  have hG (u v : K) : irrationalCovariant I J f u v =
      s * (4 * -(s * T) * eval (σ ∘ f) (σ u) (σ v) + eval (g₄ (σ ∘ f)) (σ u) (σ v)) := by
    have h9 : (4 * eval f u v / 9 : K) = 3⁻¹ * 3⁻¹ * 4 * eval f u v := by
      rw [show (9 : K) = 3 * 3 by norm_num]
      field_simp
    rw [irrationalCovariant_def, g₄_comp, eval_comp, eval_comp, h9, div_eq_inv_mul]
    simp only [map_mul, map_ofNat]
    ring
  rw [isSquare_iff_exists_sq, hG, hG]
  obtain ⟨q, hq⟩ := exists_nine_mul_mul_eq_sq (σ ∘ f) hφ (σ x) (σ y) (σ x') (σ y')
  refine ⟨s ^ 2 * q, ?_⟩
  rw [mul_pow, ← hq]
  linear_combination (norm := ring1) (-(3 * s + 1) * s ^ 2 * (
    (4 * -(s * T) * eval (σ ∘ f) (σ x) (σ y) + eval (g₄ (σ ∘ f)) (σ x) (σ y)) *
    (4 * -(s * T) * eval (σ ∘ f) (σ x') (σ y') + eval (g₄ (σ ∘ f)) (σ x') (σ y')))) * hs

/-- **The cubic invariant does not depend on the admissible point** at which the irrational
covariant is evaluated. -/
theorem cubicInvariantAt_eq_cubicInvariantAt (hI : invI f = I) (hJ : invJ f = J)
    (hu : IsUnit (irrationalCovariant I J f x y))
    (hv : IsUnit (irrationalCovariant I J f x' y')) :
    cubicInvariantAt I J f x y hu = cubicInvariantAt I J f x' y' hv := by
  rw [← Affine.M.inv_eq_self (cubicInvariantAt I J f x' y' hv), ← mul_eq_one_iff_eq_inv,
    cubicInvariantAt_def, cubicInvariantAt_def, ← QuotientGroup.mk_mul, ← IsUnit.unit_mul,
    powMonoidHom_range_mk_eq_one_iff_exists_pow]
  obtain ⟨q, hq⟩ := isSquare_iff_exists_sq _ |>.mp <|
    isSquare_irrationalCovariant_mul hI hJ x y x' y'
  exact ⟨q, hq.symm⟩

/-- **The cubic invariant is an orbit invariant**: it takes the same value on `γ • f` and on `f`,
for every projective change of variables `γ` and any two admissible points. -/
theorem cubicInvariantAt_smul (hI : invI f = I) (hJ : invJ f = J)
    (γ : PGL(2, K)) (hu : IsUnit (irrationalCovariant I J (γ • f) x y))
    (hv : IsUnit (irrationalCovariant I J f x' y')) :
    cubicInvariantAt I J (γ • f) x y hu = cubicInvariantAt I J f x' y' hv := by
  induction γ using ProjGenLinGroup.induction_on with
  | mk γ =>
    have h := irrationalCovariant_twistedSMul I J γ f x y
    rw [← mk_smul] at h
    have hw : IsUnit (irrationalCovariant I J f
        (γ 0 0 * x + γ 1 0 * y) (γ 0 1 * x + γ 1 1 * y)) :=
      isUnit_of_mul_isUnit_right (h ▸ hu)
    rw [← cubicInvariantAt_eq_cubicInvariantAt hI hJ hw hv, eq_comm, cubicInvariantAt_eq_iff]
    exact ⟨Units.map (algebraMap K _).toMonoidHom (GeneralLinearGroup.det γ)⁻¹, h.symm⟩

/-- The cubic invariant lies in the kernel of the norm map on square classes, since the norm of
the irrational covariant is the square of the sextic covariant. -/
theorem normM_cubicInvariantAt (hI : invI f = I) (hJ : invJ f = J)
    (hu : IsUnit (irrationalCovariant I J f x y)) :
    (curveIJ I J).toAffine.normM (cubicInvariantAt I J f x y hu) = 1 := by
  have : NeZero (3 : K) := ⟨three_ne_zero_of_isUnit_irrationalCovariant hu⟩
  rw [cubicInvariantAt_def, Affine.normM_mk, powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨_, (norm_irrationalCovariant hI hJ x y).symm⟩

/-! ### Extension of the base field -/

section BaseChange

variable {L : Type*} [Field L]

/-- The irrational covariant is a unit exactly when it is a unit after an extension of the base
field. -/
theorem isUnit_irrationalCovariant_comp_iff (φ : K →+* L) :
    IsUnit (irrationalCovariant (φ I) (φ J) (φ ∘ f) (φ x) (φ y)) ↔
      IsUnit (irrationalCovariant I J f x y) := by
  rw [isUnit_irrationalCovariant_iff_norm_ne_zero, isUnit_irrationalCovariant_iff_norm_ne_zero,
    irrationalCovariant_def, irrationalCovariant_def, Affine.norm_algebraMap_sub_mul_root,
    Affine.norm_algebraMap_sub_mul_root, ← map_ne_zero φ]
  simp [map_ofNat]

/-- **The cubic invariant commutes with extension of the base field**: the restriction of the
cubic invariant of `f` to `L`, read in the square classes of `E_{I,J}` over `L`, is the cubic
invariant of `f` over `L`. -/
theorem localRes_cubicInvariantAt [Algebra K L] (hu : IsUnit (irrationalCovariant I J f x y))
    (hv : IsUnit (irrationalCovariant (algebraMap K L I) (algebraMap K L J) (algebraMap K L ∘ f)
      (algebraMap K L x) (algebraMap K L y))) :
    MulEquiv.cast (M := fun W : WeierstrassCurve L ↦ W.toAffine.M) (baseChange_curveIJ I J)
        ((curveIJ I J).toAffine.localRes L (cubicInvariantAt I J f x y hu)) =
      cubicInvariantAt (algebraMap K L I) (algebraMap K L J) (algebraMap K L ∘ f)
        (algebraMap K L x) (algebraMap K L y) hv := by
  -- The covariant is given by one formula in the cubic algebra of every curve `W` over `L`.
  have key (W : WeierstrassCurve L) (h : W = curveIJ (algebraMap K L I) (algebraMap K L J))
      (a : W.toAffine.A) (ha : IsUnit a)
      (hf : a = algebraMap L _ (algebraMap K L (eval (g₄ f) x y / 3)) -
        algebraMap L _ (algebraMap K L (4 * eval f x y / 9)) * AdjoinRoot.root W.toAffine.f) :
      MulEquiv.cast (M := fun W : WeierstrassCurve L ↦ W.toAffine.M) h
        (QuotientGroup.mk ha.unit) = cubicInvariantAt _ _ _ _ _ hv := by
    subst h
    rw [cubicInvariantAt_def]
    refine congrArg QuotientGroup.mk (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec, hf, irrationalCovariant_def]
    simp [map_ofNat]
  rw [cubicInvariantAt_def, Affine.localRes_unit]
  refine key _ _ _ _ ?_
  rw [irrationalCovariant_def, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_C,
    ← AdjoinRoot.mk_X, ← map_mul, ← map_sub, Affine.mapA_mk, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, map_sub, map_mul]
  simp only [AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]

end BaseChange

end TauCeti.BinaryQuartic
