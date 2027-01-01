/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Basic facts about quadratic algebras

For the quadratic algebra `R[√r]` over any commutative semiring, powers of the generator
alternate between scalars at even exponents and scalar multiples of the generator at odd
exponents. These formulas include exponent zero and do not require finite-field hypotheses.
The real coordinate projection also transfers `NeZero (2)` from the base semiring to the
quadratic algebra. A quadratic algebra over a finite type is a `Fintype` through its coordinates.
An element with zero imaginary part is the image of its real part
(`QuadraticAlgebra.algebraMap_re_of_im_eq_zero`).
For `QuadraticAlgebra R (-1) b`, the generator is the unit `omegaUnit b`.
The square formulas for `b = 0` and `b = 1` specialize `omega_pow_two_eq_add`, and
`omega_one_pow_three` computes the cube of the generator at `b = 1`. The generator of a quadratic
algebra over a nontrivial commutative semiring is never in the range of the base ring
(`QuadraticAlgebra.omega_notMem_range_algebraMap`).

Over any commutative semiring `R`, every `R`-algebra map `σ : QuadraticAlgebra R a b →ₐ[R] A` is
determined in coordinates by its value on the generator: `σ z = algebraMap R A z.re + z.im • σ ω`
(`QuadraticAlgebra.algHom_apply`). The universal lift evaluates on the generator by
`TauCeti.QuadraticAlgebra.lift_omega`. When the chosen root is the image of `r : R`, it sends `z` to
the image of `z.re + z.im * r` (`QuadraticAlgebra.lift_algebraMap_apply`). The base change map
agrees with the structure map for `QuadraticAlgebra.algebra` by
`QuadraticAlgebra.baseChange_apply_eq_algebraMap`.

Over any semiring `R` and arbitrary parameters `a b : R`, `QuadraticAlgebra.famCoords` bundles
the `R`-linear coordinate equivalence `(κ → QuadraticAlgebra R a b) ≃ₗ[R] (κ × Fin 2 → R)`.

Over any commutative ring `R`, `(ω - r)(ω - (b - r)) = -(r² - b r - a)`
(`QuadraticAlgebra.omega_sub_algebraMap_mul_omega_sub_algebraMap`), and `QuadraticAlgebra R a b`
is a field exactly when `R` is a field and `X² - b X - a` has no root in `R`
(`QuadraticAlgebra.isField_iff`). In particular `K[X]/(X² - r)` is a field exactly when `r` is not
a square in the field `K` (`QuadraticAlgebra.isField_iff_not_isSquare`). Over an ordered ring `R`
and for `a < 0`, there is no `R`-algebra map from `QuadraticAlgebra R a 0` to `R`
(`QuadraticAlgebra.isEmpty_algHom_of_neg`).
-/

public section

namespace QuadraticAlgebra

/-- Nonvanishing of `2` in the base semiring implies nonvanishing in the quadratic algebra. -/
instance {R : Type*} [AddCommMonoidWithOne R] [NeZero (2 : R)] (a b : R) :
    NeZero (2 : QuadraticAlgebra R a b) :=
  ⟨fun h => NeZero.ne (2 : R) (by simpa using congrArg re h)⟩

/-- A quadratic algebra over a finite type is finite, enumerated through its two coordinates.
This is computable, so equalities in a quadratic algebra over a finite base can be decided by
evaluation. -/
instance instFintype {R : Type*} [Fintype R] (a b : R) : Fintype (QuadraticAlgebra R a b) :=
  Fintype.ofEquiv _ (equivProd a b).symm

/-- For odd `n`, the `n`-th power of the generator of `R[√r]` is `r ^ (n / 2) • ω`. -/
theorem omega_pow_of_odd {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Odd n) :
    (ω : QuadraticAlgebra R r 0) ^ n = r ^ (n / 2) • ω := by
  conv_lhs => rw [← Nat.two_mul_div_two_add_one_of_odd hn]
  rw [pow_succ, pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
    ← map_pow, ← Algebra.smul_def]

/-- For even `n`, the `n`-th power of the generator of `R[√r]` is the scalar `r ^ (n / 2)`. -/
theorem omega_pow_of_even {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Even n) :
    (ω : QuadraticAlgebra R r 0) ^ n = algebraMap R _ (r ^ (n / 2)) := by
  conv_lhs => rw [← Nat.two_mul_div_two_of_even hn]
  rw [pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, ← map_pow]

/-- An element of `QuadraticAlgebra R a b` with zero imaginary part is the image of its real
part. -/
theorem algebraMap_re_of_im_eq_zero {R : Type*} [CommSemiring R] {a b : R}
    {z : QuadraticAlgebra R a b} (h : z.im = 0) :
    algebraMap R (QuadraticAlgebra R a b) z.re = z :=
  QuadraticAlgebra.ext (by simp) (by simp [h])

/-- The generator `ω` as a unit of `QuadraticAlgebra R (-1) b`, with inverse `⟨b, -1⟩`. -/
def omegaUnit {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  have h : (ω : QuadraticAlgebra R (-1) b) * ⟨b, -1⟩ = 1 := by
    rw [omega_mul_mk]
    ext <;> simp
  ⟨ω, ⟨b, -1⟩, h, mul_eq_one_symm h⟩

/-- The underlying element of `omegaUnit b` is `ω`. -/
@[simp] theorem val_omegaUnit {R : Type*} [CommRing R] (b : R) :
    ↑(omegaUnit b) = (ω : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit]

/-- The inverse of `omegaUnit b` has coordinates `⟨b, -1⟩`. -/
@[simp] theorem val_inv_omegaUnit {R : Type*} [CommRing R] (b : R) :
    ↑((omegaUnit b)⁻¹) = (⟨b, -1⟩ : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit, Units.inv_mk]

/-- In the Gaussian coordinate model, the generator satisfies `ω² = -1`. -/
@[simp] theorem omega_sq_eq_neg_one_neg_one_zero {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 0) ^ 2 = -1 := by
  rw [omega_pow_two_eq_add]
  simp

/-- The generator of a quadratic algebra over a nontrivial commutative semiring is not in the
range of the base ring. -/
theorem omega_notMem_range_algebraMap {R : Type*} [CommSemiring R] [Nontrivial R] (a b : R) :
    (ω : QuadraticAlgebra R a b) ∉ Set.range (algebraMap R (QuadraticAlgebra R a b)) := by
  rintro ⟨r, hr⟩
  have h := congrArg QuadraticAlgebra.im hr
  simp at h

/-- In the Eisenstein coordinate model, the generator satisfies `ω² = ω - 1`. -/
@[simp] theorem omega_sq_eq_omega_sub_one_neg_one_one {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ω - 1 := by
  rw [omega_pow_two_eq_add]
  simp [sub_eq_add_neg, add_comm]

/-- In the Eisenstein coordinate model, the generator cubes to `-1`. -/
theorem omega_one_pow_three {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 3 = -1 := by
  linear_combination ((ω : QuadraticAlgebra R (-1) 1) + 1) *
    (omega_sq_eq_omega_sub_one_neg_one_one (R := R))

/-- Coordinate evaluation of any `R`-algebra map `σ : QuadraticAlgebra R a b →ₐ[R] A`:
`σ z = algebraMap R A z.re + z.im • σ ω`. -/
theorem algHom_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {a b : R}
    (σ : QuadraticAlgebra R a b →ₐ[R] A) (z : QuadraticAlgebra R a b) :
    σ z = algebraMap R A z.re + z.im • σ ω := by
  conv_lhs => rw [← z.mk_eta, mk_eq_add_smul_omega]
  rw [map_add, map_smul, AlgHom.commutes]

/-- **Evaluation at a root coming from the coefficients.** Let `B` be an `R`-algebra in which the
image of `r : R` satisfies the defining relation of `QuadraticAlgebra R a b`. The evaluation
`ω ↦ r` sends `x` to the image of `x.re + x.im * r`. Not a simp lemma: its left-hand side is not in
simp normal form, since the generated simp lemma `lift_apply_apply` rewrites it first. -/
theorem lift_algebraMap_apply {R B : Type*} [CommSemiring R] [Ring B] [Algebra R B] {a b r : R}
    (hu : algebraMap R B r * algebraMap R B r = a • (1 : B) + b • algebraMap R B r)
    (x : QuadraticAlgebra R a b) :
    lift ⟨algebraMap R B r, hu⟩ x = algebraMap R B (x.re + x.im * r) := by
  simp [Algebra.smul_def]

attribute [local instance] QuadraticAlgebra.algebra in
/-- For the algebra structure induced by base change along `R → S`, applying `baseChange`
agrees definitionally with applying the structure map of the quadratic algebras. -/
theorem baseChange_apply_eq_algebraMap {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] {a b : R} (x : QuadraticAlgebra R a b) :
    baseChange S a b x =
      algebraMap (QuadraticAlgebra R a b)
        (QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b)) x :=
  rfl

/-- Bundled `R`-linear coordinate equivalence
`(κ → QuadraticAlgebra R a b) ≃ₗ[R] (κ × Fin 2 → R)`, sending `v` to `(k, 0) ↦ (v k).re` and
`(k, 1) ↦ (v k).im`, with inverse `f ↦ fun k ↦ ⟨f (k, 0), f (k, 1)⟩`. -/
def famCoords {R : Type*} [Semiring R] (a b : R) (κ : Type*) :
    (κ → QuadraticAlgebra R a b) ≃ₗ[R] (κ × Fin 2 → R) :=
  (LinearEquiv.piCongrRight fun _ : κ ↦ QuadraticAlgebra.linearEquivTuple a b).trans
    (LinearEquiv.curry R R κ (Fin 2)).symm

/-- First-coordinate extraction of `QuadraticAlgebra.famCoords`. -/
@[simp]
theorem famCoords_zero {R : Type*} [Semiring R] {a b : R} {κ : Type*}
    (v : κ → QuadraticAlgebra R a b) (k : κ) :
    famCoords a b κ v (k, 0) = (v k).re := by
  simp [famCoords, linearEquivTuple_apply]

/-- Second-coordinate extraction of `QuadraticAlgebra.famCoords`. -/
@[simp]
theorem famCoords_one {R : Type*} [Semiring R] {a b : R} {κ : Type*}
    (v : κ → QuadraticAlgebra R a b) (k : κ) :
    famCoords a b κ v (k, 1) = (v k).im := by
  simp [famCoords, linearEquivTuple_apply]

/-- Reconstruction of a `QuadraticAlgebra R a b`-tuple from its coordinates under
`(QuadraticAlgebra.famCoords a b κ).symm`. -/
@[simp]
theorem famCoords_symm_apply {R : Type*} [Semiring R] (a b : R) {κ : Type*}
    (f : κ × Fin 2 → R) (k : κ) :
    (famCoords a b κ).symm f k = ⟨f (k, 0), f (k, 1)⟩ := by
  simp [famCoords, linearEquivTuple_symm_apply]

/-- For any scalar `r`, `(ω - r)(ω - (b - r)) = -(r² - b r - a)`, the negated value of the
defining polynomial `X² - b X - a` at `r`. -/
theorem omega_sub_algebraMap_mul_omega_sub_algebraMap {R : Type*} [CommRing R] {a b : R}
    (r : R) :
    (ω - algebraMap R (QuadraticAlgebra R a b) r) *
      (ω - algebraMap R (QuadraticAlgebra R a b) (b - r)) =
      -algebraMap R (QuadraticAlgebra R a b) (r ^ 2 - b * r - a) := by
  ext <;> simp [sq] <;> ring

/-- `QuadraticAlgebra R a b` is a field if and only if `R` is a field and the defining polynomial
`X² - b X - a` has no root in `R`. -/
theorem isField_iff {R : Type*} [CommRing R] {a b : R} :
    IsField (QuadraticAlgebra R a b) ↔ IsField R ∧ ∀ r : R, r ^ 2 ≠ a + b * r := by
  refine ⟨fun h ↦ ?_, fun ⟨hR, hroot⟩ ↦ ?_⟩
  · have hR : IsField R :=
      isField_of_isIntegral_of_isField QuadraticAlgebra.algebraMap_injective h
    refine ⟨hR, fun r hr ↦ ?_⟩
    have hmul : (ω - algebraMap R (QuadraticAlgebra R a b) r) *
        (ω - algebraMap R (QuadraticAlgebra R a b) (b - r)) = 0 := by
      rw [omega_sub_algebraMap_mul_omega_sub_algebraMap,
        show r ^ 2 - b * r - a = 0 by linear_combination hr, map_zero, neg_zero]
    have := h.isDomain
    have := hR.nontrivial
    rcases mul_eq_zero.mp hmul with h0 | h0 <;>
      exact one_ne_zero (α := R) (by simpa using congrArg im h0)
  · let := hR.toField
    have : Fact (∀ r : R, r ^ 2 ≠ a + b * r) := ⟨hroot⟩
    exact Field.toIsField _

/-- `K[X]/(X² - r)` is a field exactly when `r` is not a square in `K`. Unlike the
discriminant criterion `isField_iff_not_isSquare_discr`, this needs no assumption on the
characteristic. -/
theorem isField_iff_not_isSquare {K : Type*} [Field K] {r : K} :
    IsField (QuadraticAlgebra K r 0) ↔ ¬IsSquare r := by
  rw [isField_iff, and_iff_right (Field.toIsField K), isSquare_iff_exists_sq]
  simp [eq_comm]

/-- For `a < 0` there is no `R`-algebra map from `QuadraticAlgebra R a 0` to the ordered ring `R`:
it would send `ω` to a square root of `a`. -/
theorem isEmpty_algHom_of_neg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] {a : R}
    (ha : a < 0) : IsEmpty (QuadraticAlgebra R a 0 →ₐ[R] R) := by
  refine ⟨fun φ ↦ ha.not_ge ?_⟩
  have : φ ω * φ ω = a := by
    rw [← map_mul, omega_mul_omega_eq_algebraMap]
    simp
  exact this ▸ mul_self_nonneg (φ ω)

end QuadraticAlgebra

namespace TauCeti.QuadraticAlgebra

open _root_.QuadraticAlgebra

/-- The universal map from a quadratic algebra sends `ω` to the chosen root. -/
@[simp high] -- Prefer the generator formula to the general coordinate formula.
theorem lift_omega {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {a b : R}
    (u : {x : A // x * x = a • 1 + b • x}) :
    lift u (ω : _root_.QuadraticAlgebra R a b) = (u : A) := by
  rw [lift_apply_apply]
  simp

end TauCeti.QuadraticAlgebra
