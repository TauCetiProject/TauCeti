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

* `MonoidHom.coindSubgroup α`: the coinduced group, as a subgroup of `W → A`.
* `MonoidHom.coindAction α`: its action of `W` by right translation.
* `MonoidHom.coindEval α`: evaluation at `1`.
* `MonoidHom.coindLift f hf`: the `W`-equivariant homomorphism `b ↦ (x ↦ f (β x b))` to the
  coinduced group, for an `H`-equivariant homomorphism `f`.
* `MonoidHom.coindLiftEquiv α β`: the universal property, as a bijection between equivariant
  homomorphisms.
* `MonoidHom.coindSection α r hr`: the homomorphism `a ↦ (x ↦ α (r x) a)` to the coinduced
  group.

## Main results

* `MonoidHom.coindEval_coindAction`: evaluation at `1` is `H`-equivariant.
* `MonoidHom.coindEval_iterate_coindAction`: if `w ^ m ∈ H`, evaluation at `1` intertwines the
  `m`-th iterate of the action of `w` with the action of `w ^ m`.
* `MonoidHom.coindEval_comp_coindLift`, `MonoidHom.eq_coindLift`: the homomorphism
  `MonoidHom.coindLift f hf` is the only `W`-equivariant one whose evaluation at `1` is `f`.
* `MonoidHom.coindEval_comp_coindSection`: for a normalized choice of representatives,
  evaluation at `1` is a left inverse of `MonoidHom.coindSection`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
-/

public section

namespace MonoidHom

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} (α : H →* MulAut A)

/-- The **coinduced group** of an action `α` of a subgroup `H` of `W` on a group `A`: the maps
`b : W → A` with `b (h * x) = α h (b x)` for all `h` in `H`, with pointwise multiplication. -/
def coindSubgroup : Subgroup (W → A) where
  carrier := {b | ∀ (h : H) (x : W), b (h * x) = α h (b x)}
  mul_mem' hb hb' h x := by simp [hb h x, hb' h x]
  one_mem' h x := by simp
  inv_mem' hb h x := by simp [hb h x]

variable {α} in
@[simp]
theorem mem_coindSubgroup {b : W → A} :
    b ∈ α.coindSubgroup ↔ ∀ (h : H) (x : W), b (h * x) = α h (b x) :=
  Iff.rfl

variable {α} in
/-- The equivariance of an element of the coinduced group. -/
@[simp]
theorem coindSubgroup_apply_mul (b : α.coindSubgroup) (h : H) (x : W) :
    (b : W → A) (h * x) = α h ((b : W → A) x) :=
  mem_coindSubgroup.1 b.property h x

variable {α} in
/-- The value on `H` of an element of the coinduced group is determined by its value at `1`. -/
@[simp]
theorem coindSubgroup_apply_coe (b : α.coindSubgroup) (h : H) :
    (b : W → A) h = α h ((b : W → A) 1) := by
  simpa using coindSubgroup_apply_mul b h 1

/-- The action of `W` on the coinduced group by right translation, `(w • b) x = b (x * w)`. -/
def coindAction : W →* MulAut α.coindSubgroup :=
  let ρ : W →* Wᵐᵒᵖᵈᵐᵃ :=
    { toFun w := DomMulAct.mk (MulOpposite.op w)
      map_one' := by rw [MulOpposite.op_one, DomMulAct.mk_one]
      map_mul' _ _ := by rw [MulOpposite.op_mul, DomMulAct.mk_mul] }
  ((MulDistribMulAction.toMulAut Wᵐᵒᵖᵈᵐᵃ (W → A)).comp ρ).restrictMulAut α.coindSubgroup
    fun w b hb h x ↦ by
      simp only [ρ, MonoidHom.comp_apply, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulEquiv_apply, DomMulAct.smul_apply,
        MulOpposite.smul_eq_mul_unop, mul_assoc]
      exact hb h (x * w)

@[simp]
theorem coindAction_apply_coe (w : W) (b : α.coindSubgroup) (x : W) :
    (α.coindAction w b : W → A) x = (b : W → A) (x * w) :=
  by
  refine (congrFun (restrictMulAut_apply_coe _ α.coindSubgroup _ w b) x).trans ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    DomMulAct.smul_apply, Equiv.symm_apply_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]

/-- Evaluation at `1`, as a homomorphism from the coinduced group to `A`. -/
def coindEval : α.coindSubgroup →* A :=
  (Pi.evalMonoidHom (fun _ : W ↦ A) 1).comp α.coindSubgroup.subtype

@[simp]
theorem coindEval_apply (b : α.coindSubgroup) : α.coindEval b = (b : W → A) 1 :=
  (rfl)

/-- Evaluation at `1` is `H`-equivariant. -/
theorem coindEval_coindAction (h : H) (b : α.coindSubgroup) :
    α.coindEval (α.coindAction h b) = α h (α.coindEval b) := by
  simp

/-- The iterates of the action of `w` on the coinduced group are the actions of the powers
of `w`. -/
theorem iterate_coindAction_apply (w : W) (i : ℕ) (b : α.coindSubgroup) :
    (⇑(α.coindAction w))^[i] b = α.coindAction (w ^ i) b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, MulAut.mul_apply]

variable {α} in
/-- Evaluation at `1` intertwines the action of `w ^ m` on the coinduced group with the action of
`w ^ m` on `A`, if `w ^ m ∈ H`. -/
theorem coindEval_iterate_coindAction {w : W} {m : ℕ} (hm : w ^ m ∈ H) (b : α.coindSubgroup) :
    α.coindEval ((⇑(α.coindAction w : α.coindSubgroup →* α.coindSubgroup))^[m] b) =
      (α ⟨w ^ m, hm⟩ : A →* A) (α.coindEval b) := by
  simpa [-map_pow, iterate_coindAction_apply] using coindSubgroup_apply_coe b ⟨w ^ m, hm⟩

section Lift

variable {α} {B : Type*} [MulOneClass B] {β : W →* MulAut B}

-- Dot notation `f.coindLift` needs `f` before the other two homomorphisms.
/-- The homomorphism `b ↦ (x ↦ f (β x b))` to the coinduced group, for an action `β` of `W` on `B`
and an `H`-equivariant homomorphism `f : B →* A`. It is the adjunct of `f` in the universal property
of coinduction. -/
def coindLift (f : B →* A) {α : H →* MulAut A} {β : W →* MulAut B}
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    B →* α.coindSubgroup :=
  (MonoidHom.pi fun x ↦ f.comp (β x).toMonoidHom).codRestrict α.coindSubgroup
    fun b h x ↦ by simp [hf]

@[simp]
theorem coindLift_apply_coe (f : B →* A) (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    (b : B) (x : W) : (f.coindLift hf b : W → A) x = f (β x b) :=
  (rfl)

/-- `MonoidHom.coindLift` is `W`-equivariant. -/
@[simp]
theorem coindAction_coindLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) (w : W) (b : B) :
    α.coindAction w (f.coindLift hf b) = f.coindLift hf (β w b) := by
  ext x
  simp

/-- `MonoidHom.coindLift f hf` followed by evaluation at `1` is `f`. -/
@[simp]
theorem coindEval_comp_coindLift (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) :
    α.coindEval.comp (f.coindLift hf) = f := by
  ext b
  simp

/-- `MonoidHom.coindLift f hf` is the only `W`-equivariant homomorphism to the coinduced group
whose composite with evaluation at `1` is `f`. -/
theorem eq_coindLift {f : B →* A} (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b))
    {g : B →* α.coindSubgroup} (hg : ∀ (w : W) (b : B), g (β w b) = α.coindAction w (g b))
    (h : α.coindEval.comp g = f) : g = f.coindLift hf := by
  subst h
  ext b x
  simp [hg]

-- This is not a `simp` lemma, since the left side does not determine the action `β'`.
/-- `MonoidHom.coindLift` is natural in the source: it is compatible with composition with a
`W`-equivariant homomorphism `g`. -/
theorem coindLift_comp {B' : Type*} [MulOneClass B'] {β' : W →* MulAut B'} (f : B →* A)
    (hf : ∀ (h : H) (b : B), f (β h b) = α h (f b)) (g : B' →* B)
    (hg : ∀ (w : W) (b : B'), g (β' w b) = β w (g b)) :
    (f.coindLift hf).comp g =
      (f.comp g).coindLift (β := β') fun h b ↦ by simp [hg, hf] := by
  ext b x
  simp [hg]

variable (α) in
/-- The homomorphism that corresponds to evaluation at `1` in the universal property is the
identity. -/
@[simp]
theorem coindLift_coindEval :
    α.coindEval.coindLift α.coindEval_coindAction =
      MonoidHom.id α.coindSubgroup := by
  ext b x
  simp

variable (α β) in
/-- **The universal property of the coinduced group**: for an action `β` of `W` on `B`, composition
with evaluation at `1` is a bijection from the `W`-equivariant homomorphisms from `B` to the
coinduced group to the `H`-equivariant homomorphisms `B →* A`. It is stated in the direction of
`MonoidHom.coindLift`. -/
def coindLiftEquiv :
    {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)} ≃
      {g : B →* α.coindSubgroup //
        ∀ (w : W) (b : B), g (β w b) = α.coindAction w (g b)} where
  toFun f := ⟨f.val.coindLift f.property, fun w b ↦ by simp⟩
  invFun g := ⟨α.coindEval.comp g.val, fun h b ↦ by simp [g.property]⟩
  left_inv f := Subtype.ext (coindEval_comp_coindLift f.val f.property)
  right_inv g := Subtype.ext (eq_coindLift (fun h b ↦ by simp [g.property]) g.property rfl).symm

@[simp]
theorem coe_coindLiftEquiv_apply
    (f : {f : B →* A // ∀ (h : H) (b : B), f (β h b) = α h (f b)}) :
    (α.coindLiftEquiv β f : B →* α.coindSubgroup) = f.val.coindLift f.property :=
  (rfl)

@[simp]
theorem coe_coindLiftEquiv_symm_apply (g : {g : B →* α.coindSubgroup //
    ∀ (w : W) (b : B), g (β w b) = α.coindAction w (g b)}) :
    ((α.coindLiftEquiv β).symm g : B →* A) = α.coindEval.comp g.val :=
  (rfl)

end Lift

/-- For a map `r : W → H` with `r (h * x) = h * r x`, the homomorphism from `A` to the coinduced
group that sends `a` to `x ↦ α (r x) a`. -/
def coindSection (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) :
    A →* α.coindSubgroup :=
  (MonoidHom.pi fun x ↦ (α (r x)).toMonoidHom).codRestrict α.coindSubgroup
    fun a h x ↦ by simp [hr]

@[simp]
theorem coindSection_apply_coe (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (a : A) (x : W) : (α.coindSection r hr a : W → A) x = α (r x) a :=
  (rfl)

/-- For a normalized `r`, evaluation at `1` is a left inverse of `MonoidHom.coindSection`. -/
theorem coindEval_comp_coindSection (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) (hr₁ : r 1 = 1) :
    α.coindEval.comp (α.coindSection r hr) = MonoidHom.id A := by
  ext a
  simp [hr₁]

end MonoidHom
