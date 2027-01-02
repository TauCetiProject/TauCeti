/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases

/-!
# Operations on vector pairs and four-tuples

Postcomposing the pair `![a₀, a₁]` with a function `f` applies `f` to both entries
(`Matrix.comp_vec2`), in the style of `Matrix.smul_vec2` and `Matrix.vec2_add`. This is the form in
which a pair of vectors meets a pullback, for instance `Prod.fst ∘ ![u, u'] = ![u.1, u'.1]` when
a form on a factor is pulled back to a product. Similarly, evaluating a pair of dependent functions
`![f, g]` entrywise at a point `y` gives `![f y, g y]` (`Matrix.vec2_apply_apply`), the form in
which a two-form is applied to a pair of vector fields.

Replacing the entry in slot `i` of a pair `![a₀, a₁]` or a four-tuple `![a₀, a₁, a₂, a₃]` by `p`
gives the tuple with `p` in slot `i` (`Matrix.update_vec2_zero`, `Matrix.update_vec2_one` and
`Matrix.update_vec4_zero` to `Matrix.update_vec4_three`). This is the form in which a multilinear
map in two or four arguments is used as a linear map in a single slot.

A triple `f : Fin 3 → α` has ends `f 0 = a` and `f 2 = b` exactly when it is the update at `1` of a
fixed triple `![a, x, b]` (`Matrix.eq_update_vec3_one_iff`). In this form a sum over the triples
with prescribed ends is a sum over their middle entry, by `Fintype.sum_ite_eq_update`.

Precomposing a four-tuple with the permutation exchanging the pairs of slots `(0, 1)` and `(2, 3)`
exchanges its first two entries with its last two (`Matrix.vec4_comp_swap_pairs`), complementing
Mathlib's `Matrix.cons_cons_comp_swap_zero_one`. This is the form in which a slot symmetry of a
multilinear map in four arguments is stated as `f (m ∘ σ) = c • f m`. Conversely,
`s ∘ swap 0 1 = vecCons a (vecCons b x)` holds exactly when `s = vecCons b (vecCons a x)`
(`Matrix.comp_swap_zero_one_eq_iff`).

Precomposing `Sum.elim v ![x]` with the triple `![Sum.inl 0, Sum.inl 1, Sum.inr 0]` gives the
triple `![v 0, v 1, x]` (`Matrix.sumElim_comp_vecCons_inl_inl_inr`). This is the form in which a
first-order formula in three free variables, relabelled to the first two parameters and a newly
bound variable, is evaluated.

## Main results

* `Matrix.comp_vec2`: `f ∘ ![a₀, a₁] = ![f a₀, f a₁]`, and its triple analogue
  `Matrix.comp_vec3`.
* `Matrix.vec2_apply_apply`: `(fun i ↦ ![f, g] i y) = ![f y, g y]` for dependent functions.
* `TauCeti.eq_of_smul_vecCons_one_eq`: rows of the form `![x, 1]` have unique first coordinates
  up to scalar rescaling.
* `TauCeti.update_const_finCongr_symm_one`: a family on `Fin n`, `n = 2`, constant except at
  slot `1`, is the pair `![a, b]` reindexed along `finCongr`.
* `Matrix.update_vec2_zero`, `Matrix.update_vec2_one`: `Function.update ![a₀, a₁] i p` for each
  slot `i`.
* `Matrix.update_vec4_zero`, `Matrix.update_vec4_one`, `Matrix.update_vec4_two`,
  `Matrix.update_vec4_three`: `Function.update ![a₀, a₁, a₂, a₃] i p` for each slot `i`.
* `Matrix.eq_update_vec3_one_iff`: `f = Function.update ![a, x, b] 1 (f 1)` if and only if `f 0 = a`
  and `f 2 = b`.
* `Matrix.vec4_comp_swap_pairs`: a four-tuple precomposed with `Equiv.swap 0 2 * Equiv.swap 1 3`.
* `Matrix.comp_swap_zero_one_eq_iff`: `s ∘ swap 0 1 = vecCons a (vecCons b x)` if and only if
  `s = vecCons b (vecCons a x)`.
* `Matrix.sumElim_comp_vecCons_inl_inl_inr`:
  `Sum.elim v ![x] ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0] = ![v 0, v 1, x]`.
-/

public section

namespace Matrix

/-- Postcomposing a pair with a function applies the function to both entries. -/
theorem comp_vec2 {α β : Type*} (f : α → β) (a₀ a₁ : α) : f ∘ ![a₀, a₁] = ![f a₀, f a₁] :=
  (FinVec.map_eq f ![a₀, a₁]).symm

/-- Postcomposing a triple with a function applies the function to all three entries. -/
theorem comp_vec3 {α β : Type*} (f : α → β) (a₀ a₁ a₂ : α) :
    f ∘ ![a₀, a₁, a₂] = ![f a₀, f a₁, f a₂] :=
  (FinVec.map_eq f ![a₀, a₁, a₂]).symm

/-- Evaluating a pair of dependent functions entrywise at a point evaluates both entries. Unlike
Mathlib's `Matrix.cons_val'`, the functions may be dependent, such as vector fields. -/
theorem vec2_apply_apply {ι : Type*} {β : ι → Type*} (f g : Π y, β y) (y : ι) :
    (fun i ↦ ![f, g] i y) = ![f y, g y] := by
  ext i; fin_cases i <;> rfl

section Update

variable {α : Type*} (a₀ a₁ a₂ a₃ p : α)

/-- Replacing the first entry of a pair. -/
@[simp]
theorem update_vec2_zero : Function.update ![a₀, a₁] 0 p = ![p, a₁] :=
  Fin.update_cons_zero ..

/-- Replacing the second entry of a pair. -/
@[simp]
theorem update_vec2_one : Function.update ![a₀, a₁] 1 p = ![a₀, p] := by
  ext i; fin_cases i <;> simp

/-- Replacing the first entry of a four-tuple. -/
@[simp]
theorem update_vec4_zero : Function.update ![a₀, a₁, a₂, a₃] 0 p = ![p, a₁, a₂, a₃] := by
  ext i; fin_cases i <;> simp

/-- Replacing the second entry of a four-tuple. -/
@[simp]
theorem update_vec4_one : Function.update ![a₀, a₁, a₂, a₃] 1 p = ![a₀, p, a₂, a₃] := by
  ext i; fin_cases i <;> simp

/-- Replacing the third entry of a four-tuple. -/
@[simp]
theorem update_vec4_two : Function.update ![a₀, a₁, a₂, a₃] 2 p = ![a₀, a₁, p, a₃] := by
  ext i; fin_cases i <;> simp

/-- Replacing the fourth entry of a four-tuple. -/
@[simp]
theorem update_vec4_three : Function.update ![a₀, a₁, a₂, a₃] 3 p = ![a₀, a₁, a₂, p] := by
  ext i; fin_cases i <;> simp

/-- A triple has ends `a` and `b` exactly when it is the update of `![a, x, b]` at `1` by its middle
entry. -/
theorem eq_update_vec3_one_iff {f : Fin 3 → α} {a b : α} (x : α) :
    f = Function.update ![a, x, b] 1 (f 1) ↔ f 0 = a ∧ f 2 = b := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

end Update

section Swap

variable {α : Type*} (a₀ a₁ a₂ a₃ : α)

/-- Precomposing a four-tuple with the permutation exchanging the slot pairs `(0, 1)` and `(2, 3)`
exchanges the first two entries with the last two. -/
theorem vec4_comp_swap_pairs :
    ![a₀, a₁, a₂, a₃] ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) =
      ![a₂, a₃, a₀, a₁] := by
  ext i; fin_cases i <;> rfl

/-- Precomposing with the swap of the first two slots is injective, in the form of an equation
with a vector of the shape `vecCons a (vecCons b x)`; compare `Matrix.cons_cons_comp_swap_zero_one`.
-/
theorem comp_swap_zero_one_eq_iff {n : ℕ} (s : Fin (n + 2) → α) (a b : α) (x : Fin n → α) :
    s ∘ Equiv.swap 0 1 = vecCons a (vecCons b x) ↔ s = vecCons b (vecCons a x) := by
  rw [← cons_cons_comp_swap_zero_one b a x]
  exact (Equiv.swap (0 : Fin (n + 2)) 1).surjective.injective_comp_right.eq_iff

end Swap

/-- Precomposing `Sum.elim v ![x]` with `![Sum.inl 0, Sum.inl 1, Sum.inr 0]` picks out the first
two entries of `v` followed by `x`. -/
theorem sumElim_comp_vecCons_inl_inl_inr {α : Type*} {n : ℕ} (v : Fin (n + 2) → α) (x : α) :
    Sum.elim v ![x] ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0] = ![v 0, v 1, x] := by
  ext i; fin_cases i <;> rfl

end Matrix

/-- Two rows of the form `![x, 1]` have the same first coordinate if one is a scalar multiple
of the other. -/
theorem TauCeti.eq_of_smul_vecCons_one_eq {R : Type*} [Monoid R] {x y : R} {a : R}
    (h : a • (![x, 1] : Fin 2 → R) = ![y, 1]) : x = y := by
  have ha : a = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h 1
  simpa [ha] using congrFun h 0

/-- A family on `Fin n`, `n = 2`, constant except at slot `1`, is the pair `![a, b]` reindexed
along `finCongr`. This is the form in which a multilinear map in `n = 2` arguments, used as a
linear map in its second slot, is evaluated on a pair. -/
theorem TauCeti.update_const_finCongr_symm_one {α : Type*} {n : ℕ} (h : n = 2) (a b : α) :
    Function.update (fun _ : Fin n ↦ a) ((finCongr h).symm 1) b = ![a, b] ∘ finCongr h := by
  subst h
  funext i
  fin_cases i <;> rfl
