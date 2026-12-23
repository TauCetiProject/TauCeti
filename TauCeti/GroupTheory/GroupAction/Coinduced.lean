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

A map `r : W → H` with `r (h * x) = h * r x` is a choice of the representative `(r x)⁻¹ * x` in each
right coset `H x`. It gives a homomorphism from `A` to the coinduced group. This homomorphism is a
section of the evaluation when `r 1 = 1`.

For example, the dual group of a Weil restriction is a coinduced group.

## Main definitions

* `TauCeti.coinducedSubgroup α`: the coinduced group, as a subgroup of `W → A`.
* `TauCeti.coinducedAction α`: its action of `W` by right translation.
* `TauCeti.coinducedEval α`: evaluation at `1`.
* `TauCeti.coinducedLift α r hr`: the homomorphism `a ↦ (x ↦ α (r x) a)` to the coinduced group.

## Main results

* `TauCeti.coinducedEval_coinducedAction`: evaluation at `1` is `H`-equivariant.
* `TauCeti.coinducedEval_comp_coinducedLift`: for a normalized choice of representatives,
  evaluation at `1` is a left inverse of `TauCeti.coinducedLift`.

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
theorem coinducedSubgroup_apply_mul (b : coinducedSubgroup α) (h : H) (x : W) :
    (b : W → A) (h * x) = α h ((b : W → A) x) :=
  mem_coinducedSubgroup.1 b.property h x

variable {α} in
/-- The value on `H` of an element of the coinduced group is determined by its value at `1`. -/
theorem coinducedSubgroup_apply_coe (b : coinducedSubgroup α) (h : H) :
    (b : W → A) h = α h ((b : W → A) 1) := by
  simpa using coinducedSubgroup_apply_mul b h 1

/-- The action of `W` on the coinduced group by right translation, `(w • b) x = b (x * w)`. -/
def coinducedAction : W →* MulAut (coinducedSubgroup α) where
  toFun w :=
    { toFun b := ⟨fun x ↦ (b : W → A) (x * w), fun h x ↦ by
        simp only [mul_assoc, coinducedSubgroup_apply_mul]⟩
      invFun b := ⟨fun x ↦ (b : W → A) (x * w⁻¹), fun h x ↦ by
        simp only [mul_assoc, coinducedSubgroup_apply_mul]⟩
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
  simp [coinducedSubgroup_apply_coe]

/-- For a map `r : W → H` with `r (h * x) = h * r x`, the homomorphism from `A` to the coinduced
group that sends `a` to `x ↦ α (r x) a`. -/
def coinducedLift (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) :
    A →* coinducedSubgroup α where
  toFun a := ⟨fun x ↦ α (r x) a, fun h x ↦ by simp [hr]⟩
  map_one' := by ext x; simp
  map_mul' a a' := by ext x; simp

@[simp]
theorem coinducedLift_apply_coe (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (a : A) (x : W) : (coinducedLift α r hr a : W → A) x = α (r x) a :=
  (rfl)

/-- For a normalized `r`, evaluation at `1` is a left inverse of `TauCeti.coinducedLift`. -/
theorem coinducedEval_comp_coinducedLift (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) (hr₁ : r 1 = 1) :
    (coinducedEval α).comp (coinducedLift α r hr) = MonoidHom.id A := by
  ext a
  simp [hr₁]

end TauCeti
