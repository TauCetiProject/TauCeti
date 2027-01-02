/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Hom

/-!
# Involutions of a ring: Hilbert's Theorem 90 and restriction to a stable subring

Let `τ` be an involutive ring endomorphism of a commutative ring `R` that moves some element. If
`τ x * x = 1`, then `x * τ y = y` for some nonzero `y`; over a field this says `x = y / τ y`. This
is the elementary form of Hilbert's Theorem 90 for a quadratic extension, with explicit witnesses:
`y = 1 + x`, or `y = d - τ d` when `x = -1` and `τ d ≠ d`.

The units `c` with `τ c * c = 1` form a subgroup of `Rˣ`, the norm-one units. For the
conjugation of a quadratic extension `E/F` this is the norm-one torus `E¹`.
More generally, for a commutative `R`-algebra `A` with a multiplicative map `c`, the pairs `(a, μ)`
of units with `c a * a = algebraMap R A μ` form a subgroup of `Aˣ × Rˣ`.
If `u` is a norm-one unit and `1 + u` is the value of a unit `w`, then `u = w / σ w`. This is an
explicit witness for Hilbert's Theorem 90.

An involution of an `R`-algebra `A` that maps the image of `R` into itself restricts to an
involution of `R`, when `R → A` is injective.

## Main definitions

* `TauCeti.normOneSubgroup`: the subgroup `{c ∈ Rˣ | σ c * c = 1}` for a ring endomorphism `σ`.
* `TauCeti.normEqAlgebraMapSubgroup`: the pairs `(a, μ)` of units with `c a * a = algebraMap R A μ`.

## Main results

* `TauCeti.exists_add_mul_apply_ne_zero`: if a map `τ : R → R` fixes `1` and moves some element
  `d`, then for every `x` there exists `z` with `z + x * τ z ≠ 0`.
* `TauCeti.exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one`: if `τ x * x = 1`, then
  `x * τ y = y` for some `y ≠ 0`.
* `Units.div_map_eq_of_apply_mul_self_eq_one`: if `σ u * u = 1` and the unit `w` has the
  value `1 + u`, then `w / σ w = u`.
* `RingHom.exists_ringHomInvPair_algebraMap_eq`: an involution of an `R`-algebra preserving the
  image of `R` restricts to an involution of `R`.

## References

* S. Lang, *Algebra*, third edition, Chapter VI, Theorem 6.3.
* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Ann. of Math. (2)
  189 (2019), appendix A.3.3, p. 524, <https://math.mit.edu/~zyun/GZW_ramified_published.pdf>.
-/

public section

namespace TauCeti

/-- If a map `τ : R → R` fixes `1` and moves some element `d`, then for any `x : R` there exists
`z : R` with `z + x * τ z ≠ 0`. -/
theorem exists_add_mul_apply_ne_zero {R : Type*} [Ring R] {τ : R → R} (hτ1 : τ 1 = 1) {d : R}
    (hd : τ d ≠ d) (x : R) : ∃ z : R, z + x * τ z ≠ 0 := by
  by_cases hx₁ : x = -1
  · exact ⟨d, by simpa [hx₁, sub_eq_add_neg] using sub_ne_zero.mpr hd.symm⟩
  · exact ⟨1, fun h ↦ hx₁ (eq_neg_of_add_eq_zero_right (by simpa [hτ1] using h))⟩

variable {R : Type*} [CommRing R]

/-- **Hilbert's Theorem 90 for an involution.** Let `τ` be an involutive ring endomorphism of a
commutative ring `R` that moves some element `d`. If `τ x * x = 1`, then `x * τ y = y` for some
nonzero `y`; over a field this says `x = y / τ y`. One can take `y = 1 + x`, or `y = d - τ d` when
`x = -1`. -/
theorem exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one {τ : R →+* R}
    (hτ : ∀ z, τ (τ z) = z) {d : R} (hd : τ d ≠ d) {x : R} (hx : τ x * x = 1) :
    ∃ y ≠ 0, x * τ y = y := by
  obtain ⟨z, hz⟩ := exists_add_mul_apply_ne_zero (map_one τ) hd x
  refine ⟨z + x * τ z, hz, ?_⟩
  rw [map_add, map_mul, hτ]
  linear_combination z * hx

section NormOne

variable {S : Type*} [CommSemiring S]

/-- The **norm-one units** `{c ∈ Sˣ | σ c * c = 1}` of a commutative semiring with an endomorphism
`σ`, as the kernel of `c ↦ σ c * c`. For the conjugation of a quadratic extension `E/F` this is
the norm-one torus `E¹`. -/
def normOneSubgroup (σ : S →+* S) : Subgroup Sˣ :=
  (Units.map (σ : S →* S) * MonoidHom.id Sˣ).ker

/-- A unit lies in `normOneSubgroup σ` exactly when `σ c * c = 1`. -/
@[simp]
theorem mem_normOneSubgroup {σ : S →+* S} {c : Sˣ} : c ∈ normOneSubgroup σ ↔ σ c * c = 1 := by
  simp [normOneSubgroup, Units.ext_iff]

/-- The pairs `(a, μ)` of a unit `a` of `A` and a unit `μ` of `R` with
`c a * a = algebraMap R A μ`, as the equalizer of `(a, μ) ↦ c a * a` and `(a, μ) ↦ μ`. For a CM
involution `c` these are the units of `A` whose norm comes from a unit of `R`, together with that
unit. -/
def normEqAlgebraMapSubgroup (R : Type*) {A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (c : A →* A) : Subgroup (Aˣ × Rˣ) :=
  ((Units.map c * MonoidHom.id Aˣ).comp (MonoidHom.fst Aˣ Rˣ)).eqLocus
    ((Units.map (algebraMap R A : R →* A)).comp (MonoidHom.snd Aˣ Rˣ))

/-- A pair `(a, μ)` of units lies in `normEqAlgebraMapSubgroup R c` exactly when
`c a * a = algebraMap R A μ`. -/
@[simp]
theorem mem_normEqAlgebraMapSubgroup {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {c : A →* A} {p : Aˣ × Rˣ} :
    p ∈ normEqAlgebraMapSubgroup R c ↔ c p.1 * p.1 = algebraMap R A p.2 :=
  Units.ext_iff.trans (by simp)

/-- For a ring endomorphism `σ`, a unit `u` with `σ u * u = 1`, and a unit `w` with value
`1 + u`, the quotient `w / σ w` equals `u`. -/
theorem _root_.Units.div_map_eq_of_apply_mul_self_eq_one {S : Type*} [Semiring S] (u : Sˣ)
    (σ : S →+* S) (hu : σ u * u = 1) (w : Sˣ) (hw : (w : S) = 1 + u) :
    w / Units.map (σ : S →* S) w = u := by
  have hu' : (u : S) * σ u = 1 := by rw [← Units.inv_eq_of_mul_eq_one_left hu, Units.mul_inv]
  rw [div_eq_iff_eq_mul, Units.ext_iff]
  simp [hw, mul_add, hu', add_comm]

end NormOne

/-- **Restricting an involution to a stable subring.** Let `A` be an `R`-algebra with `R → A`
injective, and `σ` an involutive ring endomorphism of `A` mapping the image of `R` into itself. Then
`σ` restricts to an involutive ring endomorphism of `R`. -/
theorem _root_.RingHom.exists_ringHomInvPair_algebraMap_eq {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (σ : A →+* A) [RingHomInvPair σ σ]
    (hinj : Function.Injective (algebraMap R A))
    (hσ : ∀ r, σ (algebraMap R A r) ∈ Set.range (algebraMap R A)) :
    ∃ τ : R →+* R, RingHomInvPair τ τ ∧ ∀ r, algebraMap R A (τ r) = σ (algebraMap R A r) := by
  let τ := (σ.comp (algebraMap R A)).codRestrictOfInjective (algebraMap R A) hinj hσ
  have hτ (r : R) : algebraMap R A (τ r) = σ (algebraMap R A r) :=
    RingHom.codRestrictOfInjective_comp_apply _ _ hinj hσ r
  have h : τ.comp τ = RingHom.id R := RingHom.ext fun r ↦ hinj <| by
    rw [RingHom.comp_apply, hτ, hτ, RingHomInvPair.comp_apply_eq₂, RingHom.id_apply]
  exact ⟨τ, ⟨h, h⟩, hτ⟩

end TauCeti
