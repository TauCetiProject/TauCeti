/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The coinduced group of a group action by automorphisms

Let `H` be a subgroup of a group `W`, and let `H` act on a group `A`, not necessarily commutative,
through `α : H →* MulAut A`. The **coinduced group** consists of the maps `b : W → A` with
`b (h * x) = α h (b x)` for `h ∈ H`, with pointwise multiplication, and `W` acts on it by
`(w • b) x = b (x * w)`. Evaluation at `1` is an `H`-equivariant homomorphism to `A`.

The coinduced group has the universal property of coinduction. If `W` acts on `B` through
`β : W →* MulAut B`, then each `H`-equivariant homomorphism `f : B →* A` is the composite of
evaluation at `1` with exactly one `W`-equivariant homomorphism from `B` to the coinduced group,
namely `b ↦ (x ↦ f (β x b))`.

A map `r : W → H` with `r (h * x) = h * r x` is a choice of the representative `(r x)⁻¹ * x` in each
right coset `H x`. It gives a homomorphism from `A` to the coinduced group. This homomorphism is a
section of the evaluation when `r 1 = 1`.

For example, the dual group of a Weil restriction is a coinduced group.

## Main definitions

* `TauCeti.coinducedSubgroup α`: the coinduced group, as a subgroup of `W → A`.
* `TauCeti.coinducedAction α`: its action of `W` by right translation.
* `TauCeti.coinducedEval α`: evaluation at `1`.
* `TauCeti.coinducedLift f hf`: the `W`-equivariant homomorphism `b ↦ (x ↦ f (β x b))` to the
  coinduced group, for an `H`-equivariant homomorphism `f`.
* `TauCeti.coinducedLiftEquiv α β`: the universal property, as a bijection between equivariant
  homomorphisms.
* `TauCeti.coinducedSection α r hr`: the homomorphism `a ↦ (x ↦ α (r x) a)` to the coinduced group.

## Main results

* `TauCeti.coinducedEval_coinducedAction`: evaluation at `1` is `H`-equivariant.
* `TauCeti.coinducedEval_comp_coinducedLift`, `TauCeti.eq_coinducedLift`: the homomorphism
  `TauCeti.coinducedLift f hf` is the only `W`-equivariant one whose evaluation at `1` is `f`.
* `TauCeti.coinducedEval_comp_coinducedSection`: for a normalized choice of representatives,
  evaluation at `1` is a left inverse of `TauCeti.coinducedSection`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
-/

public section

namespace TauCeti

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} (α : H →* MulAut A)

/-- The **coinduced group** of an action `α` of a subgroup `H` of `W` on a group `A`: the maps
`b : W → A` with `b (h * x) = α h (b x)` for all `h` in `H`, with pointwise multiplication. -/
def coinducedSubgroup : Subgroup (W → A) where
  carrier := {b | ∀ (h : H) (x : W), b (h * x) = α h (b x)}
  mul_mem' hb hb' h x := by simp [hb h x, hb' h x]
  one_mem' h x := by simp
  inv_mem' hb h x := by simp [hb h x]

variable {α} in
@[simp]
theorem mem_coinducedSubgroup {b : W → A} :
    b ∈ coinducedSubgroup α ↔ ∀ (h : H) (x : W), b (h * x) = α h (b x) :=
  Iff.rfl

variable {α} in
/-- The equivariance of an element of the coinduced group. -/
@[simp]
theorem coinducedSubgroup_apply_mul (b : coinducedSubgroup α) (h : H) (x : W) :
    (b : W → A) (h * x) = α h ((b : W → A) x) :=
  mem_coinducedSubgroup.1 b.property h x

variable {α} in
/-- The value on `H` of an element of the coinduced group is determined by its value at `1`. -/
@[simp]
theorem coinducedSubgroup_apply_coe (b : coinducedSubgroup α) (h : H) :
    (b : W → A) h = α h ((b : W → A) 1) := by
  simpa using coinducedSubgroup_apply_mul b h 1

/-- The action of `W` on the coinduced group by right translation, `(w • b) x = b (x * w)`. -/
def coinducedAction : W →* MulAut (coinducedSubgroup α) where
  toFun w :=
    { toFun b := ⟨fun x ↦ (b : W → A) (x * w), fun h x ↦ by
        simp [mul_assoc]⟩
      invFun b := ⟨fun x ↦ (b : W → A) (x * w⁻¹), fun h x ↦ by
        simp [mul_assoc]⟩
      left_inv b := by ext x; simp
      right_inv b := by ext x; simp
      map_mul' b b' := by ext x; simp }
  map_one' := by ext b x; simp
  map_mul' w w' := by ext b x; simp [mul_assoc]

@[simp]
theorem coinducedAction_apply_coe (w : W) (b : coinducedSubgroup α) (x : W) :
    (coinducedAction α w b : W → A) x = (b : W → A) (x * w) :=
  (rfl)

/-- Evaluation at `1`, as a homomorphism from the coinduced group to `A`. -/
def coinducedEval : coinducedSubgroup α →* A :=
  (Pi.evalMonoidHom (fun _ : W ↦ A) 1).comp (coinducedSubgroup α).subtype

@[simp]
theorem coinducedEval_apply (b : coinducedSubgroup α) : coinducedEval α b = (b : W → A) 1 :=
  (rfl)

/-- Evaluation at `1` is `H`-equivariant. -/
theorem coinducedEval_coinducedAction (h : H) (b : coinducedSubgroup α) :
    coinducedEval α (coinducedAction α h b) = α h (coinducedEval α b) := by
  simp

section Lift

variable {α} {B : Type*} [MulOneClass B] {β : W →* MulAut B}

/-- The homomorphism `b ↦ (x ↦ f (β x b))` to the coinduced group, for an action `β` of `W` on `B`
and an `H`-equivariant homomorphism `f : B →* A`. It is the adjunct of `f` in the universal property
of coinduction. -/
def coinducedLift (f : B →* A) (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    B →* coinducedSubgroup α where
  toFun b := ⟨fun x ↦ f (β x b), fun h x ↦ by simp [hf]⟩
  map_one' := by ext x; simp
  map_mul' b b' := by ext x; simp

@[simp]
theorem coinducedLift_apply_coe (f : B →* A) (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    (b : B) (x : W) : (coinducedLift f hf b : W → A) x = f (β x b) :=
  (rfl)

/-- `TauCeti.coinducedLift` is `W`-equivariant. -/
@[simp]
theorem coinducedAction_coinducedLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) (w : W) (b : B) :
    coinducedAction α w (coinducedLift f hf b) = coinducedLift f hf (β w b) := by
  ext x
  simp

/-- `TauCeti.coinducedLift f hf` followed by evaluation at `1` is `f`. -/
@[simp]
theorem coinducedEval_comp_coinducedLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    (coinducedEval α).comp (coinducedLift f hf) = f := by
  ext b
  simp

/-- `TauCeti.coinducedLift f hf` is the only `W`-equivariant homomorphism to the coinduced group
whose composite with evaluation at `1` is `f`. -/
theorem eq_coinducedLift {f : B →* A} (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    {g : B →* coinducedSubgroup α} (hg : ∀ (w : W) (b : B), g (β w b) = coinducedAction α w (g b))
    (h : (coinducedEval α).comp g = f) : g = coinducedLift f hf := by
  subst h
  ext b x
  simp [hg]

variable (α β) in
/-- **The universal property of the coinduced group**: for an action `β` of `W` on `B`, composition
with evaluation at `1` is a bijection from the `W`-equivariant homomorphisms from `B` to the
coinduced group to the `H`-equivariant homomorphisms `B →* A`. It is stated in the direction of
`TauCeti.coinducedLift`. -/
def coinducedLiftEquiv :
    {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)} ≃
      {g : B →* coinducedSubgroup α //
        ∀ (w : W) (b : B), g (β w b) = coinducedAction α w (g b)} where
  toFun f := ⟨coinducedLift f.val f.property, fun w b ↦ by simp⟩
  invFun g := ⟨(coinducedEval α).comp g.val, fun h b ↦ by simp [g.property]⟩
  left_inv f := Subtype.ext (coinducedEval_comp_coinducedLift f.val f.property)
  right_inv g := Subtype.ext (eq_coinducedLift (fun h b ↦ by simp [g.property]) g.property rfl).symm

@[simp]
theorem coe_coinducedLiftEquiv_apply
    (f : {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)}) :
    (coinducedLiftEquiv α β f : B →* coinducedSubgroup α) = coinducedLift f.val f.property :=
  (rfl)

@[simp]
theorem coe_coinducedLiftEquiv_symm_apply (g : {g : B →* coinducedSubgroup α //
    ∀ (w : W) (b : B), g (β w b) = coinducedAction α w (g b)}) :
    ((coinducedLiftEquiv α β).symm g : B →* A) = (coinducedEval α).comp g.val :=
  (rfl)

end Lift

/-- For a map `r : W → H` with `r (h * x) = h * r x`, the homomorphism from `A` to the coinduced
group that sends `a` to `x ↦ α (r x) a`. -/
def coinducedSection (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) :
    A →* coinducedSubgroup α where
  toFun a := ⟨fun x ↦ α (r x) a, fun h x ↦ by simp [hr]⟩
  map_one' := by ext x; simp
  map_mul' a a' := by ext x; simp

@[simp]
theorem coinducedSection_apply_coe (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (a : A) (x : W) : (coinducedSection α r hr a : W → A) x = α (r x) a :=
  (rfl)

/-- For a normalized `r`, evaluation at `1` is a left inverse of `TauCeti.coinducedSection`. -/
theorem coinducedEval_comp_coinducedSection (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) (hr₁ : r 1 = 1) :
    (coinducedEval α).comp (coinducedSection α r hr) = MonoidHom.id A := by
  ext a
  simp [hr₁]

end TauCeti
