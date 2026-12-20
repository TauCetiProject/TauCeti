/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Toral forms and the toral bicharacter of a Cartan datum

For a Cartan datum with simple roots `αᵢ`, coroots `hᵢ` and symmetrizer `dᵢ`, the pairing of the
two Borel halves of the quantized enveloping algebra pairs the toral generators by a bicharacter
`β` on the coweight lattice `Y` with `β(dᵢhᵢ, y) = q^⟨αᵢ, y⟩` in both orders. It comes from a
symmetric rational form `b` on `Y` with `b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`: after clearing denominators by
`N > 0` and adjoining `t` with `tᴺ = q`, `β(y, z) = t^(N b(y, z))`.

A `CartanDatum.ToralForm` records the integer form `B = N b` and a positive scale `N > 0`: a
symmetric `ℤ`-bilinear form on `Y` with `B(dᵢhᵢ, y) = N⟨αᵢ, y⟩`. Such a form is consistent on the
span of the `dᵢhᵢ` because `⟨αᵢ, dⱼhⱼ⟩ = dⱼaⱼᵢ = dᵢaᵢⱼ = ⟨αⱼ, dᵢhᵢ⟩`; away from that span it is a
choice, and
it may be degenerate. For a unit `t` of a commutative monoid, `ToralForm.bichar` is the bicharacter
`β(y, z) = t^B(y, z)`. It is symmetric, takes the values `u^⟨αᵢ, y⟩` at `(dᵢhᵢ, y)` and at
`(y, dᵢhᵢ)` when `tᴺ = u`, and, when `t` has infinite order, `β(y, ·)` is trivial exactly when `y`
lies in the radical of `B`.

## Main definitions

* `TauCeti.CartanDatum.ToralForm`: a symmetric integer form on `Y` extending `N` times
  `(dᵢhᵢ, y) ↦ ⟨αᵢ, y⟩`.
* `TauCeti.CartanDatum.ToralForm.bichar`: the bicharacter `β(y, z) = t^B(y, z)`.

## Main results

* `TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_left`,
  `TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_right`: `β(dᵢhᵢ, y) = β(y, dᵢhᵢ) = u^⟨αᵢ, y⟩`.
* `TauCeti.CartanDatum.ToralForm.bichar_degreeTorus_left`: the same on `κ(ν) = Σ νᵢ dᵢhᵢ`.
* `TauCeti.CartanDatum.ToralForm.forall_bichar_eq_one_iff`: the radical of the bicharacter is the
  radical of `B`.

The existence of a toral form for a datum whose coweight lattice is free of finite rank is not
part of this file.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A **toral form** of a Cartan datum: a symmetric integer form `B` on the coweight lattice and a
positive scale `N > 0` with `B(dᵢhᵢ, y) = N⟨αᵢ, y⟩`. Equivalently, `B` is `N` times a symmetric
rational form `b` with `b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`. -/
structure ToralForm where
  /-- The integer form `B = N b`. -/
  form : LinearMap.BilinForm ℤ Y
  /-- The positive scale `N` clearing the denominators of `b`. -/
  scale : ℕ
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- On the simple toral directions the form is `N` times the root pairing. -/
  form_simpleTorus (i : ι) (y : Y) : form (D.simpleTorus i) y = scale * D.pairing (D.root i) y

namespace ToralForm

variable {D} (T : D.ToralForm)

/-- The form in the second argument at a simple toral direction. -/
theorem form_simpleTorus_right (i : ι) (y : Y) :
    T.form y (D.simpleTorus i) = T.scale * D.pairing (D.root i) y := by
  rw [← T.isSymm.eq, T.form_simpleTorus]

/-- The form at `κ(ν) = Σ νᵢ dᵢhᵢ` is `N` times the pairing with `Σ νᵢ αᵢ`. -/
theorem form_degreeTorus (ν : ι →₀ ℕ) (y : Y) :
    T.form (D.degreeTorus ν) y =
      T.scale * D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    rw [D.degreeTorus_add, map_add, LinearMap.add_apply, hμ, hν, map_add, map_add, map_add,
      LinearMap.add_apply, mul_add]
  | single i n =>
    rw [D.degreeTorus_single, map_nsmul, LinearMap.smul_apply, T.form_simpleTorus]
    simp [Finsupp.linearCombination_single, mul_left_comm]

variable {M : Type*} [CommMonoid M]

/-- The **toral bicharacter** `β(y, z) = t^B(y, z)` of a toral form, for a unit `t`. -/
def bichar (t : Mˣ) : AddChar Y (AddChar Y M) where
  toFun y :=
    { toFun := fun z => ↑(t ^ T.form y z)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun z z' => by simp [zpow_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' y y' := by ext; simp [zpow_add]

/-- The toral bicharacter is `t` raised to the form. -/
@[simp]
theorem bichar_apply (t : Mˣ) (y z : Y) : T.bichar t y z = ↑(t ^ T.form y z) :=
  (rfl)

/-- The toral bicharacter is symmetric. -/
theorem bichar_comm (t : Mˣ) (y z : Y) : T.bichar t y z = T.bichar t z y := by
  rw [bichar_apply, bichar_apply, T.isSymm.eq]

/-- `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_simpleTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_apply, T.form_simpleTorus, zpow_mul, zpow_natCast, ht]

/-- `β(y, dᵢhᵢ) = u^⟨αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_simpleTorus_right {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t y (D.simpleTorus i) = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_comm, T.bichar_simpleTorus_left ht]

/-- `β(κ(ν), y) = u^⟨Σ νᵢ αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_degreeTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (ν : ι →₀ ℕ) (y : Y) :
    T.bichar t (D.degreeTorus ν) y =
      ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) := by
  rw [bichar_apply, T.form_degreeTorus, zpow_mul, zpow_natCast, ht]

/-- **The radical of the toral bicharacter.** For `t` of infinite order, `β(y, z) = 1` for every
`z` exactly when `y` lies in the radical of the form. -/
theorem forall_bichar_eq_one_iff {t : Mˣ} (ht : ¬IsOfFinOrder t) (y : Y) :
    (∀ z, T.bichar t y z = 1) ↔ y ∈ LinearMap.ker T.form := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr ht
  simp only [bichar_apply, Units.val_eq_one, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply]
  exact forall_congr' fun z => ⟨fun h => hinj (h.trans (zpow_zero t).symm),
    fun h => by rw [h, zpow_zero]⟩

end ToralForm

end CartanDatum

end TauCeti
