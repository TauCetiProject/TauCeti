/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import TauCeti.Algebra.Group.End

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

* `MonoidHom.coinducedSubgroup α`: the coinduced group, as a subgroup of `W → A`.
* `MonoidHom.coinducedAction α`: its action of `W` by right translation.
* `MonoidHom.coinducedEval α`: evaluation at `1`.
* `MonoidHom.coinducedLift f hf`: the `W`-equivariant homomorphism `b ↦ (x ↦ f (β x b))` to the
  coinduced group, for an `H`-equivariant homomorphism `f`.
* `MonoidHom.coinducedLiftEquiv α β`: the universal property, as a bijection between equivariant
  homomorphisms.
* `MonoidHom.coinducedSection α r hr`: the homomorphism `a ↦ (x ↦ α (r x) a)` to the coinduced
  group.

## Main results

* `MonoidHom.coinducedEval_coinducedAction`: evaluation at `1` is `H`-equivariant.
* `MonoidHom.coinducedEval_comp_coinducedLift`, `MonoidHom.eq_coinducedLift`: the homomorphism
  `MonoidHom.coinducedLift f hf` is the only `W`-equivariant one whose evaluation at `1` is `f`.
* `MonoidHom.coinducedEval_comp_coinducedSection`: for a normalized choice of representatives,
  evaluation at `1` is a left inverse of `MonoidHom.coinducedSection`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
-/

public section

namespace MonoidHom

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
    b ∈ α.coinducedSubgroup ↔ ∀ (h : H) (x : W), b (h * x) = α h (b x) :=
  Iff.rfl

variable {α} in
/-- The equivariance of an element of the coinduced group. -/
@[simp]
theorem coinducedSubgroup_apply_mul (b : α.coinducedSubgroup) (h : H) (x : W) :
    (b : W → A) (h * x) = α h ((b : W → A) x) :=
  mem_coinducedSubgroup.1 b.property h x

variable {α} in
/-- The value on `H` of an element of the coinduced group is determined by its value at `1`. -/
@[simp]
theorem coinducedSubgroup_apply_coe (b : α.coinducedSubgroup) (h : H) :
    (b : W → A) h = α h ((b : W → A) 1) := by
  simpa using coinducedSubgroup_apply_mul b h 1

/-- The action of `W` on the coinduced group by right translation, `(w • b) x = b (x * w)`. -/
def coinducedAction : W →* MulAut α.coinducedSubgroup :=
  let ρ : W →* Wᵐᵒᵖᵈᵐᵃ :=
    { toFun w := DomMulAct.mk (MulOpposite.op w)
      map_one' := by rw [MulOpposite.op_one, DomMulAct.mk_one]
      map_mul' _ _ := by rw [MulOpposite.op_mul, DomMulAct.mk_mul] }
  ((MulDistribMulAction.toMulAut Wᵐᵒᵖᵈᵐᵃ (W → A)).comp ρ).restrictMulAut α.coinducedSubgroup
    fun w b hb h x ↦ by
      simp only [ρ, MonoidHom.comp_apply, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulEquiv_apply, DomMulAct.smul_apply,
        MulOpposite.smul_eq_mul_unop, mul_assoc]
      exact hb h (x * w)

@[simp]
theorem coinducedAction_apply_coe (w : W) (b : α.coinducedSubgroup) (x : W) :
    (α.coinducedAction w b : W → A) x = (b : W → A) (x * w) :=
  (congrFun (restrictMulAut_apply_coe _ α.coinducedSubgroup _ w b) x)

/-- Evaluation at `1`, as a homomorphism from the coinduced group to `A`. -/
def coinducedEval : α.coinducedSubgroup →* A :=
  (Pi.evalMonoidHom (fun _ : W ↦ A) 1).comp α.coinducedSubgroup.subtype

@[simp]
theorem coinducedEval_apply (b : α.coinducedSubgroup) : α.coinducedEval b = (b : W → A) 1 :=
  (rfl)

/-- Evaluation at `1` is `H`-equivariant. -/
theorem coinducedEval_coinducedAction (h : H) (b : α.coinducedSubgroup) :
    α.coinducedEval (α.coinducedAction h b) = α h (α.coinducedEval b) := by
  simp

section Lift

variable {α} {B : Type*} [MulOneClass B] {β : W →* MulAut B}

-- Dot notation `f.coinducedLift` needs `f` before the other two homomorphisms.
/-- The homomorphism `b ↦ (x ↦ f (β x b))` to the coinduced group, for an action `β` of `W` on `B`
and an `H`-equivariant homomorphism `f : B →* A`. It is the adjunct of `f` in the universal property
of coinduction. -/
def coinducedLift (f : B →* A) {α : H →* MulAut A} {β : W →* MulAut B}
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    B →* α.coinducedSubgroup :=
  (MonoidHom.pi fun x ↦ f.comp (β x).toMonoidHom).codRestrict α.coinducedSubgroup
    fun b h x ↦ by simp [hf]

@[simp]
theorem coinducedLift_apply_coe (f : B →* A) (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    (b : B) (x : W) : (f.coinducedLift hf b : W → A) x = f (β x b) :=
  (rfl)

/-- `MonoidHom.coinducedLift` is `W`-equivariant. -/
@[simp]
theorem coinducedAction_coinducedLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) (w : W) (b : B) :
    α.coinducedAction w (f.coinducedLift hf b) = f.coinducedLift hf (β w b) := by
  ext x
  simp

/-- `MonoidHom.coinducedLift f hf` followed by evaluation at `1` is `f`. -/
@[simp]
theorem coinducedEval_comp_coinducedLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    α.coinducedEval.comp (f.coinducedLift hf) = f := by
  ext b
  simp

/-- `MonoidHom.coinducedLift f hf` is the only `W`-equivariant homomorphism to the coinduced group
whose composite with evaluation at `1` is `f`. -/
theorem eq_coinducedLift {f : B →* A} (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    {g : B →* α.coinducedSubgroup} (hg : ∀ (w : W) (b : B), g (β w b) = α.coinducedAction w (g b))
    (h : α.coinducedEval.comp g = f) : g = f.coinducedLift hf := by
  subst h
  ext b x
  simp [hg]

-- This is not a `simp` lemma, since the left side does not determine the action `β'`.
/-- `MonoidHom.coinducedLift` is natural in the source: it is compatible with composition with a
`W`-equivariant homomorphism `g`. -/
theorem coinducedLift_comp {B' : Type*} [MulOneClass B'] {β' : W →* MulAut B'} (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) (g : B' →* B)
    (hg : ∀ (w : W) (b : B'), g (β' w b) = β w (g b)) :
    (f.coinducedLift hf).comp g =
      (f.comp g).coinducedLift (β := β') fun h b ↦ by simp [hg, hf] := by
  ext b x
  simp [hg]

variable (α) in
/-- The homomorphism that corresponds to evaluation at `1` in the universal property is the
identity. -/
@[simp]
theorem coinducedLift_coinducedEval :
    α.coinducedEval.coinducedLift α.coinducedEval_coinducedAction =
      MonoidHom.id α.coinducedSubgroup := by
  ext b x
  simp

variable (α β) in
/-- **The universal property of the coinduced group**: for an action `β` of `W` on `B`, composition
with evaluation at `1` is a bijection from the `W`-equivariant homomorphisms from `B` to the
coinduced group to the `H`-equivariant homomorphisms `B →* A`. It is stated in the direction of
`MonoidHom.coinducedLift`. -/
def coinducedLiftEquiv :
    {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)} ≃
      {g : B →* α.coinducedSubgroup //
        ∀ (w : W) (b : B), g (β w b) = α.coinducedAction w (g b)} where
  toFun f := ⟨f.val.coinducedLift f.property, fun w b ↦ by simp⟩
  invFun g := ⟨α.coinducedEval.comp g.val, fun h b ↦ by simp [g.property]⟩
  left_inv f := Subtype.ext (coinducedEval_comp_coinducedLift f.val f.property)
  right_inv g := Subtype.ext (eq_coinducedLift (fun h b ↦ by simp [g.property]) g.property rfl).symm

@[simp]
theorem coe_coinducedLiftEquiv_apply
    (f : {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)}) :
    (α.coinducedLiftEquiv β f : B →* α.coinducedSubgroup) = f.val.coinducedLift f.property :=
  (rfl)

@[simp]
theorem coe_coinducedLiftEquiv_symm_apply (g : {g : B →* α.coinducedSubgroup //
    ∀ (w : W) (b : B), g (β w b) = α.coinducedAction w (g b)}) :
    ((α.coinducedLiftEquiv β).symm g : B →* A) = α.coinducedEval.comp g.val :=
  (rfl)

end Lift

/-- For a map `r : W → H` with `r (h * x) = h * r x`, the homomorphism from `A` to the coinduced
group that sends `a` to `x ↦ α (r x) a`. -/
def coinducedSection (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) :
    A →* α.coinducedSubgroup :=
  (MonoidHom.pi fun x ↦ (α (r x)).toMonoidHom).codRestrict α.coinducedSubgroup
    fun a h x ↦ by simp [hr]

@[simp]
theorem coinducedSection_apply_coe (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (a : A) (x : W) : (α.coinducedSection r hr a : W → A) x = α (r x) a :=
  (rfl)

/-- For a normalized `r`, evaluation at `1` is a left inverse of `MonoidHom.coinducedSection`. -/
theorem coinducedEval_comp_coinducedSection (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) (hr₁ : r 1 = 1) :
    α.coinducedEval.comp (α.coinducedSection r hr) = MonoidHom.id A := by
  ext a
  simp [hr₁]

end MonoidHom
