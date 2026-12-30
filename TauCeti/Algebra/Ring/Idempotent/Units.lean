/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Ring.Commute
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Units associated to idempotents

An idempotent `e` of a commutative ring `R` splits it as `R ≅ e R × (1 - e) R`, and so splits
each unit `u` into its `e`-component `e u` and its `(1 - e)`-component `(1 - e) u`. Inverting the
first component and keeping the second is the automorphism

`u ↦ e u⁻¹ + (1 - e) u`

of the unit group `Rˣ`, written here without reference to the product decomposition: since
`e² = e` and `e (1 - e) = 0`, products of elements of the form `e x + (1 - e) y` are computed
componentwise (`IsIdempotentElem.mul_add_one_sub_mul`).

The automorphism is an involution. At `e = 0` it is the identity and at `e = 1` it is inversion.
For the idempotent of `ZMod N` attached to an exact divisor `Q` of `N` it is the automorphism of
`(ZMod N)ˣ` inverting the residue modulo `Q` and fixing the residue modulo `N / Q`, through which
the Atkin–Lehner operator `W_Q` shifts the nebentypus of a modular form.

For an idempotent `p` of an algebra `A` over `S` the elements `t • p + (1 - p)`, for the units `t`
of `S`, form a homomorphism `Sˣ →* Aˣ`, the **torus** of `p` (`IsIdempotentElem.torus`). For an
idempotent endomorphism of a module it acts by the scalar `t` on the range and trivially on the
kernel.

For elements satisfying `e * p = p` and `p * e = e`, `TauCeti.idempotentConjUnit` is the
unit `1 + e - p` conjugating `e` to `p`. Both elements are automatically idempotent.
This is the algebraic similarity used in Blackadar, *K-Theory for Operator Algebras*,
second edition, Proposition 4.6.2.

Finally, let `d`, `e` be elements of a (not necessarily commutative) ring with
`d * e = e * d = 0` and `d + e` invertible, so that `d (d + e)⁻¹` and `e (d + e)⁻¹` are
complementary orthogonal idempotents, and let `a = p * d * q` for invertible `p`, `q`. Then
`a + (1 - a * x) * (p * e * q) * (1 - y * a)` is invertible for all `x`, `y`
(`TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`). When `d + e = 1` it factors as
`p * (1 - n) * (1 - n') * q` with `n = d * q * x * p * e` and `n' = e * q * y * p * d`
square-zero. This is the ring-theoretic step of Witt's extension theorem over the integral finite
adeles (`NumberField.IsCMField.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`), where `d` is a
diagonal matrix and `e` the diagonal idempotent supported where `d` vanishes modulo a place.

## Main definitions

* `TauCeti.idempotentConjUnit`: the explicit similarity between such idempotents.
* `IsIdempotentElem.unitsInvPart`: the automorphism `u ↦ e u⁻¹ + (1 - e) u` of `Rˣ`.
* `IsIdempotentElem.torus`: the homomorphism `t ↦ t • p + (1 - p)` from `Sˣ` to `Aˣ`.

## Main results

* `TauCeti.isConj_of_mul_eq`: if `e * p = p` and `p * e = e`, then `p` and `e` are conjugate.
* `TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`: correcting `a = p * d * q` to the unit
  `a + (1 - a * x) * (p * e * q) * (1 - y * a)`.
* `IsIdempotentElem.isUnit_mul_add_mul_one_sub`: `B * E + C * (1 - E)` is a unit when
  `B * v = v * B = E` and `C * w = w * C = 1 - E`.
* `IsIdempotentElem.isUnit_add_mul_one_sub`: `E + C * (1 - E)` is a unit when
  `C * w = w * C = 1 - E`.
* `IsIdempotentElem.mul_unitsInvPart`, `IsIdempotentElem.one_sub_mul_unitsInvPart`: the two
  components of `unitsInvPart u` are `e u⁻¹` and `(1 - e) u`.
* `IsIdempotentElem.unitsInvPart_symm`: `unitsInvPart` is an involution.
* `IsIdempotentElem.unitsInvPart_zero`, `IsIdempotentElem.unitsInvPart_one`: at `e = 0` and
  `e = 1` it is the identity and inversion.
* `IsIdempotentElem.torus_zero`, `IsIdempotentElem.torus_one`: at `p = 0` the torus is trivial, and
  at `p = 1` it consists of the scalars.

## References

* The factorization in `TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul` is extracted from the
  proof of `New.exists_isUnit_add_Ô` in `src/Lib/Adelic/Witt/WittTheorem.lean` of
  `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0; it descends from
  `lsernau/grh-lean`).
-/

public section

namespace IsIdempotentElem

/-- **Blockwise invertibility along an idempotent.** If `B` is invertible on the `E`-block
(`B * v = v * B = E`) and `C` is invertible on the complementary `(1 - E)`-block
(`C * w = w * C = 1 - E`), then `B * E + C * (1 - E)` is a unit with inverse
`E * v + (1 - E) * w`. -/
theorem isUnit_mul_add_mul_one_sub {A : Type*} [Ring A] {E C w : A}
    (he : IsIdempotentElem E) {B v : A}
    (hv : B * v = E) (hv' : v * B = E) (hw : C * w = 1 - E) (hw' : w * C = 1 - E) :
    IsUnit (B * E + C * (1 - E)) := by
  have hEB : Commute E B := (Commute.of_mul_eq hv hv').symm
  have hEv : Commute E v := (Commute.of_mul_eq hv' hv).symm
  have hEC : Commute E C := (Commute.of_mul_eq_one_sub hw hw').symm
  have hEw : Commute E w := (Commute.of_mul_eq_one_sub hw' hw).symm
  have hleft : B * E + C * (1 - E) = E * B + (1 - E) * C := by
    rw [hEB.eq, ((Commute.one_left C).sub_left hEC).eq]
  rw [hleft, isUnit_iff_exists]
  refine ⟨E * v + (1 - E) * w, ?_, ?_⟩
  · rw [he.mul_add_one_sub_mul hEB hEC, hv, hw, he.eq, he.one_sub.eq, add_sub_cancel]
  · rw [he.mul_add_one_sub_mul hEv hEw, hv', hw', he.eq, he.one_sub.eq, add_sub_cancel]

/-- Replacing one block of a split operator by the identity gives a unit when the
complementary block is invertible.
The inverse is `E + (1 - E) * w`, where `C * w = w * C = 1 - E`. -/
theorem isUnit_add_mul_one_sub {A : Type*} [Ring A] {C E w : A} (he : IsIdempotentElem E)
    (hw : C * w = 1 - E) (hw' : w * C = 1 - E) :
    IsUnit (E + C * (1 - E)) := by
  simpa only [one_mul] using he.isUnit_mul_add_mul_one_sub (one_mul E) (mul_one E) hw hw'

variable {R : Type*} [CommRing R] {e : R}

/-- **Inverting the `e`-component of a unit**: for an idempotent `e` of a commutative ring `R`,
the automorphism `u ↦ e u⁻¹ + (1 - e) u` of `Rˣ`. Under `R ≅ e R × (1 - e) R` it inverts the first
component and fixes the second. It is its own inverse (`unitsInvPart_symm`). -/
def unitsInvPart (he : IsIdempotentElem e) : Rˣ ≃* Rˣ :=
  have hinv : Function.Involutive fun u : Rˣ ↦ (⟨e * ↑u⁻¹ + (1 - e) * u, e * u + (1 - e) * ↑u⁻¹,
      by rw [he.mul_add_one_sub_mul (.all _ _) (.all _ _)]; simp,
      by rw [he.mul_add_one_sub_mul (.all _ _) (.all _ _)]; simp⟩ : Rˣ) :=
    fun u ↦ Units.ext <| by
      simp only [Units.inv_mk]
      linear_combination 2 * (↑u - ↑u⁻¹ : R) * he.eq
  .mk' (hinv.toPerm _) fun u v ↦ Units.ext <| by
    simp only [Function.Involutive.coe_toPerm, Units.val_mul, mul_inv_rev,
      he.mul_add_one_sub_mul (.all _ _) (.all _ _)]
    ring

/-- The value of `unitsInvPart` at a unit `u` is `e u⁻¹ + (1 - e) u`. -/
theorem val_unitsInvPart (he : IsIdempotentElem e) (u : Rˣ) :
    (he.unitsInvPart u : R) = e * ↑u⁻¹ + (1 - e) * u := (rfl)

/-- **`unitsInvPart` is an involution**: it is its own inverse. -/
@[simp]
theorem unitsInvPart_symm (he : IsIdempotentElem e) : he.unitsInvPart.symm = he.unitsInvPart :=
  (rfl)

/-- **`unitsInvPart` is an involution**, applied twice to a unit. -/
@[simp]
theorem unitsInvPart_unitsInvPart (he : IsIdempotentElem e) (u : Rˣ) :
    he.unitsInvPart (he.unitsInvPart u) = u :=
  he.unitsInvPart.apply_symm_apply u

/-- **The `e`-component of `unitsInvPart u`** is the `e`-component of `u⁻¹`. -/
@[simp]
theorem mul_unitsInvPart (he : IsIdempotentElem e) (u : Rˣ) :
    e * (he.unitsInvPart u : R) = e * ↑u⁻¹ := by
  rw [val_unitsInvPart]
  linear_combination (↑u⁻¹ - ↑u : R) * he.eq

/-- **The `(1 - e)`-component of `unitsInvPart u`** is the `(1 - e)`-component of `u`. -/
@[simp]
theorem one_sub_mul_unitsInvPart (he : IsIdempotentElem e) (u : Rˣ) :
    (1 - e) * (he.unitsInvPart u : R) = (1 - e) * u := by
  rw [val_unitsInvPart]
  linear_combination (↑u - ↑u⁻¹ : R) * he.eq

/-- At the idempotent `0` nothing is inverted: `unitsInvPart` is the identity. -/
@[simp]
theorem unitsInvPart_zero : (IsIdempotentElem.zero : IsIdempotentElem (0 : R)).unitsInvPart =
    MulEquiv.refl Rˣ :=
  MulEquiv.ext fun u ↦ Units.ext <| by simp [val_unitsInvPart]

/-- At the idempotent `1` everything is inverted: `unitsInvPart` is inversion. -/
@[simp]
theorem unitsInvPart_one : (IsIdempotentElem.one : IsIdempotentElem (1 : R)).unitsInvPart =
    MulEquiv.inv Rˣ :=
  MulEquiv.ext fun u ↦ Units.ext <| by simp [val_unitsInvPart]

section Torus

variable {S A : Type*} [CommSemiring S] [Ring A] [Algebra S A] {p : A}

/-- **The torus of an idempotent**: for an idempotent `p` of an `S`-algebra `A`, the homomorphism
`t ↦ t • p + (1 - p)` from the units of `S` to the units of `A`. -/
def torus (hp : IsIdempotentElem p) : Sˣ →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun t := (t : S) • p + (1 - p)
      map_one' := by simp
      map_mul' s t := by rw [Units.val_mul, hp.smul_add_one_sub_mul_smul_add_one_sub] }

/-- The value of the torus of `p` at a unit `t` is `t • p + (1 - p)`. -/
@[simp]
theorem val_torus (hp : IsIdempotentElem p) (t : Sˣ) :
    (hp.torus t : A) = (t : S) • p + (1 - p) := (rfl)

/-- The torus of the idempotent `0` is trivial. -/
@[simp]
theorem torus_zero :
    (IsIdempotentElem.zero : IsIdempotentElem (0 : A)).torus = (1 : Sˣ →* Aˣ) :=
  MonoidHom.ext fun t ↦ Units.ext <| by simp

/-- The torus of the idempotent `1` consists of the scalars. -/
@[simp]
theorem torus_one : (IsIdempotentElem.one : IsIdempotentElem (1 : A)).torus =
    Units.map (algebraMap S A : S →* A) :=
  MonoidHom.ext fun t ↦ Units.ext <| by simp [Algebra.algebraMap_eq_smul_one]

end Torus

end IsIdempotentElem

namespace TauCeti

variable {R : Type*} [Ring R]

/-- The unit `1 + e - p`, with inverse `1 - e + p`, conjugating `e` to `p` when
`e * p = p` and `p * e = e`. These identities already imply idempotence. -/
def idempotentConjUnit (e p : R) (hep : e * p = p) (hpe : p * e = e) : Rˣ := by
  have hee : e * e = e := by
    calc
      e * e = e * (p * e) := by rw [hpe]
      _ = e := by rw [← mul_assoc, hep, hpe]
  have hpp : p * p = p := by
    calc
      p * p = p * (e * p) := by rw [hep]
      _ = p := by rw [← mul_assoc, hpe, hep]
  exact
    { val := 1 + e - p
      inv := 1 - e + p
      val_inv := by noncomm_ring [hee, hpp, hep, hpe]
      inv_val := by noncomm_ring [hee, hpp, hep, hpe] }

/-- The value of the canonical similarity unit. -/
@[simp]
theorem coe_idempotentConjUnit (e p : R) (hep : e * p = p) (hpe : p * e = e) :
    (idempotentConjUnit e p hep hpe : R) = 1 + e - p := (rfl)

/-- The value of the inverse of the canonical similarity unit. -/
@[simp]
theorem coe_inv_idempotentConjUnit (e p : R) (hep : e * p = p) (hpe : p * e = e) :
    (↑(idempotentConjUnit e p hep hpe)⁻¹ : R) = 1 - e + p := (rfl)

/-- The canonical similarity unit conjugates `e` to `p`. -/
theorem idempotentConjUnit_mul_mul_inv (e p : R) (hep : e * p = p) (hpe : p * e = e) :
    (idempotentConjUnit e p hep hpe : R) * e * ↑(idempotentConjUnit e p hep hpe)⁻¹ = p := by
  have hee : e * e = e := by
    calc
      e * e = e * (p * e) := by rw [hpe]
      _ = e := by rw [← mul_assoc, hep, hpe]
  rw [coe_idempotentConjUnit, coe_inv_idempotentConjUnit]
  noncomm_ring [hee, hep, hpe]

/-- **Similar idempotents**: elements `p` and `e` of a ring with `e * p = p` and `p * e = e` are
conjugate, by the inverse of `TauCeti.idempotentConjUnit e p`. -/
theorem isConj_of_mul_eq {p e : R} (hep : e * p = p) (hpe : p * e = e) : IsConj p e := by
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, (u : R) * e * ↑u⁻¹ = p :=
    ⟨_, idempotentConjUnit_mul_mul_inv e p hep hpe⟩
  refine ⟨u⁻¹, ?_⟩
  rw [SemiconjBy, ← hu]
  simp only [mul_assoc, Units.inv_mul_cancel_left]


/-- The case `d + e = 1` of `TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`, in which `e` is
idempotent. -/
private theorem isUnit_add_one_sub_mul_mul_mul_one_sub_mul_of_add_eq_one {p q d e : R}
    (hp : IsUnit p) (hq : IsUnit q) (hde : d * e = 0) (hed : e * d = 0) (h1 : d + e = 1)
    (x y : R) :
    IsUnit (p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q))) := by
  have hee : e * e = e := by simpa [mul_add, hed] using congrArg (e * ·) h1
  -- the element is `p * ((1 - n) * (d + e) * (1 - n')) * q` for the square-zero elements
  -- `n = d * q * x * p * e` and `n' = e * q * y * p * d`
  have hn : IsUnit (1 - d * q * x * p * e) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc e d, hed, zero_mul, mul_zero]⟩
  have hn' : IsUnit (1 - e * q * y * p * d) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc d e, hde, zero_mul, mul_zero]⟩
  have h : p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q)) =
      p * ((1 - d * q * x * p * e) * (d + e) * (1 - e * q * y * p * d)) * q := by
    have h₁ : d * q * x * p * e * d = 0 := by rw [mul_assoc _ e d, hed, mul_zero]
    have h₂ : d * (e * q * y * p * d) = 0 := by simp only [← mul_assoc, hde, zero_mul]
    have h₃ : e * (e * q * y * p * d) = e * q * y * p * d := by simp only [← mul_assoc, hee]
    have h₄ : d * q * x * p * e * e = d * q * x * p * e := by rw [mul_assoc _ e e, hee]
    have h₅ : d * q * x * p * e * (e * q * y * p * d) = d * q * x * p * (e * q * y * p * d) := by
      rw [mul_assoc (d * q * x * p) e, h₃]
    calc _ = p * (d + e - d * q * x * p * e * d - d * q * x * p * e * e - d * (e * q * y * p * d) -
          e * (e * q * y * p * d) + d * q * x * p * e * d * (e * q * y * p * d) +
          d * q * x * p * e * e * (e * q * y * p * d)) * q := by
          rw [h₁, h₂, h₃, h₄, h₅, zero_mul]
          noncomm_ring
      _ = _ := by noncomm_ring
  rw [h, h1, mul_one]
  exact (hp.mul (hn.mul hn')).mul hq

/-- **Correcting an element to a unit.** Let `d`, `e` be elements of a ring with `d * e = 0`,
`e * d = 0` and `d + e` invertible. Then for invertible `p`, `q` and any `x`, `y`, the element
`a + (1 - a * x) * (p * e * q) * (1 - y * a)` with `a = p * d * q` is invertible.

Since `d + e` commutes with `d` and `e`, the elements `d * (d + e)⁻¹` and `e * (d + e)⁻¹` are
complementary orthogonal idempotents, which reduces the statement to the case `d + e = 1`. -/
theorem isUnit_add_one_sub_mul_mul_mul_one_sub_mul {p q d e : R} (hp : IsUnit p) (hq : IsUnit q)
    (hde : d * e = 0) (hed : e * d = 0) (hu : IsUnit (d + e)) (x y : R) :
    IsUnit (p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q))) := by
  -- replace `d`, `e`, `q` by `d * u⁻¹`, `e * u⁻¹`, `u * q` for the unit `u = d + e`
  obtain ⟨u, hu⟩ := hu
  have hdu : Commute d u := by
    simp only [Commute, SemiconjBy, hu, mul_add, add_mul, hde, hed]
  have heu : Commute e u := by
    simp only [Commute, SemiconjBy, hu, mul_add, add_mul, hde, hed]
  have hcancel (c : R) : p * (c * ↑u⁻¹) * (u * q) = p * c * q := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have h := isUnit_add_one_sub_mul_mul_mul_one_sub_mul_of_add_eq_one hp (u.isUnit.mul hq)
    (d := d * ↑u⁻¹) (e := e * ↑u⁻¹)
    (by rw [mul_assoc, ← mul_assoc _ e, ← heu.units_inv_right.eq, mul_assoc, ← mul_assoc d, hde,
      zero_mul])
    (by rw [mul_assoc, ← mul_assoc _ d, ← hdu.units_inv_right.eq, mul_assoc, ← mul_assoc e, hed,
      zero_mul])
    (by rw [← add_mul, ← hu, Units.mul_inv]) x y
  simpa only [hcancel] using h

end TauCeti
