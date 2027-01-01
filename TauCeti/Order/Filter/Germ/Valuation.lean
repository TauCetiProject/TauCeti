/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Germ.Algebra
public import Mathlib.RingTheory.Valuation.Extension

/-!
# Valuations on germs along an ultrafilter

Let `φ` be an ultrafilter on `α`. The germs along `φ` of functions into a linearly ordered
commutative monoid or group with zero form again such a structure. Hence a valuation `v` on a ring
`R` induces the valuation `Valuation.germ v φ` on the ring of germs of functions `α → R`, computed
pointwise. For a valued field this is its ultrapower, which extends it along the constant germs. If
`α` is a linear order without a largest element and `φ` is finer than `atTop`, then the germ of a
pseudo-Cauchy family `a : α → K` is a pseudolimit of the constant germs of its terms `a i`, even if
the family has no pseudolimit in `K`. This is used in `Valuation.IsPseudoCauchy.polynomial_eval`.

## Main definitions

* `Filter.Germ.instLinearOrderedCommMonoidWithZero`,
  `Filter.Germ.instLinearOrderedCommGroupWithZero`: the ordered structures on germs.
* `Valuation.germ`: the valuation on germs induced by a valuation, with
  `Valuation.germ_coe_lt_germ_coe` and `Valuation.germ_coe_le_germ_coe` describing the order of its
  values.
* `Valuation.instHasExtensionGerm`: the valuation on germs extends the given one along the constant
  germs.
-/

public section

open Filter

namespace Filter.Germ

variable {α β : Type*} {φ : Ultrafilter α}

/-- The germs along an ultrafilter of functions into a linearly ordered commutative monoid with
zero form a linearly ordered commutative monoid with zero. -/
noncomputable instance instLinearOrderedCommMonoidWithZero [LinearOrderedCommMonoidWithZero β] :
    LinearOrderedCommMonoidWithZero (Germ (φ : Filter α) β) where
  __ := (inferInstance : LinearOrder (Germ (φ : Filter α) β))
  __ := (inferInstance : OrderBot (Germ (φ : Filter α) β))
  __ := (inferInstance : MonoidWithZero (Germ (φ : Filter α) β))
  mul_comm := mul_comm
  isBot_zero x := x.inductionOn fun _ ↦ Germ.coe_le.2 (.of_forall fun _ ↦ zero_le)
  mul_lt_mul_of_pos_left c hc x y hxy := by
    induction c using Germ.inductionOn with | h c => ?_
    induction x, y using Germ.inductionOn₂ with | h x y => ?_
    exact Germ.coe_lt.2 ((Germ.coe_pos.1 hc).mp ((Germ.coe_lt.1 hxy).mono fun i hi hci ↦
      mul_lt_mul_of_pos_left hi hci))

/-- The germs along an ultrafilter of functions into a linearly ordered commutative group with
zero form a linearly ordered commutative group with zero. -/
noncomputable instance instLinearOrderedCommGroupWithZero [LinearOrderedCommGroupWithZero β] :
    LinearOrderedCommGroupWithZero (Germ (φ : Filter α) β) where
  __ := instLinearOrderedCommMonoidWithZero
  __ := (inferInstance : GroupWithZero (Germ (φ : Filter α) β))

end Filter.Germ

namespace Valuation

variable {α R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- The valuation on the germs of functions `α → R` along an ultrafilter on `α` induced by a
valuation `v` on `R`: the value of the germ of `x` is the germ of `i ↦ v (x i)`. -/
noncomputable def germ (v : Valuation R Γ₀) (φ : Ultrafilter α) :
    Valuation (Germ (φ : Filter α) R) (Germ (φ : Filter α) Γ₀) where
  toFun := Germ.map v
  map_zero' := congrArg Germ.ofFun (funext fun _ ↦ v.map_zero)
  map_one' := congrArg Germ.ofFun (funext fun _ ↦ v.map_one)
  map_mul' x y := Germ.inductionOn₂ x y fun x y ↦
    congrArg Germ.ofFun (funext fun i ↦ v.map_mul (x i) (y i))
  map_add_le_max' x y := Germ.inductionOn₂ x y fun x y ↦ by
    rw [Germ.max_def]
    exact Germ.coe_le.2 (.of_forall fun i ↦ v.map_add (x i) (y i))

variable (v : Valuation R Γ₀) (φ : Ultrafilter α) (x y : α → R)

/-- The value of the germ of a function is the germ of its values. -/
@[simp]
theorem germ_coe : v.germ φ (x : Germ (φ : Filter α) R) = ((fun i ↦ v (x i) : α → Γ₀) : Germ _ _) :=
  (rfl)

/-- The value of a constant germ is the constant germ of the value. -/
@[simp]
theorem germ_const (r : R) :
    v.germ φ (r : Germ (φ : Filter α) R) = (v r : Germ (φ : Filter α) Γ₀) :=
  (rfl)

/-- The value of one germ is less than that of another exactly when this holds pointwise along the
ultrafilter. -/
theorem germ_coe_lt_germ_coe :
    v.germ φ (x : Germ (φ : Filter α) R) < v.germ φ (y : Germ (φ : Filter α) R) ↔
      ∀ᶠ i in (φ : Filter α), v (x i) < v (y i) := by
  rw [germ_coe, germ_coe, Germ.coe_lt]

/-- The value of one germ is at most that of another exactly when this holds pointwise along the
ultrafilter. -/
theorem germ_coe_le_germ_coe :
    v.germ φ (x : Germ (φ : Filter α) R) ≤ v.germ φ (y : Germ (φ : Filter α) R) ↔
      ∀ᶠ i in (φ : Filter α), v (x i) ≤ v (y i) := by
  rw [germ_coe, germ_coe, Germ.coe_le, EventuallyLE]

/-- If a valuation `w` on an `S`-algebra `R` extends a valuation `u` on `S`, then so does the
valuation on germs induced by `w`. In particular `v.germ φ` extends `v` along the constant germs. -/
instance instHasExtensionGerm {S Γ₁ : Type*} [CommRing S] [Algebra S R]
    [LinearOrderedCommMonoidWithZero Γ₁] (u : Valuation S Γ₁) (w : Valuation R Γ₀)
    [u.HasExtension w] : u.HasExtension (w.germ φ) where
  val_isEquiv_comap r s := by
    rw [comap_apply, comap_apply, Germ.algebraMap_apply, Germ.algebraMap_apply,
      germ_coe_le_germ_coe]
    simp only [Pi.algebraMap_apply, HasExtension.val_map_le_iff u w, eventually_const]

end Valuation
