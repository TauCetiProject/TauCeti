/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Relator
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Relators evaluated at commuting assignments

Let `f` and `g` assign elements of a group to the generators of a relator expression, in such a
way that every value of `f` commutes with every value of `g`. Then the two assignments generate
commuting subgroups, so evaluation is multiplicative in the assignment: the value of a relator at
the pointwise product `x ↦ f x * g x` is the product of its values at `f` and at `g`
(`TauCeti.Relator.eval_mul_of_commute`).

The case used for presentations of central extensions is `g` constant with value an involution
`z`. A relator then takes the value `z ^ n` at `g`, with `n` its number of letters
(`TauCeti.Relator.eval_const_of_mul_self_eq_one`), so multiplying every generator by `z` changes
the value of a relator by `z` exactly when its length is odd
(`TauCeti.Relator.eval_mul_const_of_mul_self_eq_one`). This is how a presentation is carried from
a group to its direct product with a group of order two, as for the subgroup `2 × Fi₂₃` of
Fischer's group `Fi₂₄`.

## Main results

* `TauCeti.Relator.commute_eval`: an element commuting with the values of the generators commutes
  with the value of every relator.
* `TauCeti.Relator.eval_mul_of_commute`: evaluation at a pointwise product of commuting
  assignments.
* `TauCeti.Relator.eval_mul_const_of_mul_self_eq_one`: evaluation after multiplying every
  generator by a commuting involution.
-/

public section

namespace TauCeti.Relator

variable {α G : Type*} [Group G]

/-- An element that commutes with the value of every generator commutes with the value of every
relator expression. -/
theorem commute_eval {z : G} {f : α → G} (hz : ∀ x, Commute z (f x)) (r : Relator α) :
    Commute z (r.eval f) := by
  induction r with
  | gen x => simpa only [eval_gen] using hz x
  | inv r ih => simpa only [eval_inv] using ih.inv_right
  | mul r s ihr ihs => simpa only [eval_mul] using ihr.mul_right ihs
  | pow r n ih => simpa only [eval_pow] using ih.pow_right n
  | comm r s ihr ihs =>
    simpa only [eval_comm, commutatorElement_def] using
      ((ihr.mul_right ihs).mul_right ihr.inv_right).mul_right ihs.inv_right

/-- If every value of `f` commutes with every value of `g`, then every relator value at `f`
commutes with every relator value at `g`. -/
theorem commute_eval_eval {f g : α → G} (h : ∀ x y, Commute (f x) (g y)) (r s : Relator α) :
    Commute (r.eval f) (s.eval g) :=
  commute_eval (fun y ↦ (commute_eval (fun x ↦ (h x y).symm) r).symm) s

/-- **Evaluation is multiplicative in commuting assignments.** If every value of `f` commutes with
every value of `g`, the value of a relator at the pointwise product of `f` and `g` is the product
of its values at `f` and at `g`. -/
theorem eval_mul_of_commute {f g : α → G} (h : ∀ x y, Commute (f x) (g y)) (r : Relator α) :
    r.eval (fun x ↦ f x * g x) = r.eval f * r.eval g := by
  induction r with
  | gen x => simp only [eval_gen]
  | inv r ih => rw [eval_inv, ih, (commute_eval_eval h r r).mul_inv, eval_inv, eval_inv]
  | mul r s ihr ihs =>
    rw [eval_mul, eval_mul, eval_mul, ihr, ihs]
    exact (commute_eval_eval h s r).symm.mul_mul_mul_comm _ _
  | pow r n ih => rw [eval_pow, ih, (commute_eval_eval h r r).mul_pow, eval_pow, eval_pow]
  | comm r s ihr ihs =>
    -- Each step moves a value at `g` past a value at `f`; the four commutation facts are instances
    -- of `commute_eval_eval` at the subexpressions of `r s r⁻¹ s⁻¹`.
    have h₁ : Commute (r.eval g) (s.eval f) := (commute_eval_eval h s r).symm
    have h₂ : Commute (r.eval g * s.eval g) (r.eval f)⁻¹ := by
      simpa only [eval_mul, eval_inv] using (commute_eval_eval h (.inv r) (.mul r s)).symm
    have h₃ : Commute (r.eval g * s.eval g * (r.eval g)⁻¹) (s.eval f)⁻¹ := by
      simpa only [eval_mul, eval_inv] using
        (commute_eval_eval h (.inv s) (.mul (.mul r s) (.inv r))).symm
    calc (Relator.comm r s).eval (fun x ↦ f x * g x)
        = r.eval f * r.eval g * (s.eval f * s.eval g) * (r.eval f * r.eval g)⁻¹ *
            (s.eval f * s.eval g)⁻¹ := by rw [eval_comm, ihr, ihs, commutatorElement_def]
      _ = r.eval f * s.eval f * (r.eval g * s.eval g) * ((r.eval f)⁻¹ * (r.eval g)⁻¹) *
            ((s.eval f)⁻¹ * (s.eval g)⁻¹) := by
        rw [h₁.mul_mul_mul_comm, (commute_eval_eval h r r).mul_inv,
          (commute_eval_eval h s s).mul_inv]
      _ = r.eval f * s.eval f * (r.eval f)⁻¹ * (s.eval f)⁻¹ *
            (r.eval g * s.eval g * (r.eval g)⁻¹ * (s.eval g)⁻¹) := by
        rw [h₂.mul_mul_mul_comm, h₃.mul_mul_mul_comm]
      _ = (Relator.comm r s).eval f * (Relator.comm r s).eval g := by
        rw [eval_comm, eval_comm, commutatorElement_def, commutatorElement_def]

/-- At the constant assignment with value an involution `z`, a relator takes the value `z ^ n`,
where `n` is its number of letters. -/
theorem eval_const_of_mul_self_eq_one {z : G} (hz : z * z = 1) (r : Relator α) :
    r.eval (fun _ ↦ z) = z ^ r.length := by
  have hinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  induction r with
  | gen x => rw [eval_gen, length_gen, pow_one]
  | inv r ih => rw [eval_inv, ih, length_inv, ← inv_pow, hinv]
  | mul r s ihr ihs => rw [eval_mul, ihr, ihs, length_mul, pow_add]
  | pow r n ih => rw [eval_pow, ih, length_pow, ← pow_mul, mul_comm]
  | comm r s ihr ihs =>
    -- Both sides are trivial: powers of `z` commute, and the length of a commutator is even.
    have hlen : (Relator.comm r s).length = 2 * (r.length + s.length) := by
      rw [length_comm]
      omega
    have hpow : z ^ (Relator.comm r s).length = 1 := by
      rw [hlen, pow_mul, pow_two, hz, one_pow]
    rw [hpow, eval_comm, ihr, ihs]
    exact commutatorElement_eq_one_iff_commute.2 (Commute.pow_pow_self z _ _)

/-- **Multiplying every generator by a commuting involution.** If the involution `z` commutes with
every value of `f`, the value of a relator at `x ↦ f x * z` is its value at `f` times `z ^ n`,
where `n` is the number of letters of the relator: the two values agree for a relator of even
length and differ by `z` for one of odd length. -/
theorem eval_mul_const_of_mul_self_eq_one {z : G} {f : α → G} (hz : z * z = 1)
    (hf : ∀ x, Commute (f x) z) (r : Relator α) :
    r.eval (fun x ↦ f x * z) = r.eval f * z ^ r.length := by
  rw [eval_mul_of_commute (fun x _ ↦ hf x) r, eval_const_of_mul_self_eq_one hz]

end TauCeti.Relator
