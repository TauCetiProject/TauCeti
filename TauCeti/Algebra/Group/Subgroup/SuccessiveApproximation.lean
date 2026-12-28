/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Successive approximation along filtrations of groups

Let `f : A →* B` be a homomorphism of groups, which need not be commutative, let `F` be a sequence
of subsets of `A`, and let `G` be a sequence of subgroups of `B`. If `f` maps each `F n` into `G n`
and hits every element of `G n` modulo `G (n + 1)`, if `A` admits limits of successive corrections,
and if the `G n` have trivial intersection, then `f` maps `F 0` onto `G 0`. In particular `f` is
surjective when `G 0 = ⊤`.

## Main results

* `MonoidHom.surjOn_of_forall_exists_inv_mul_mem`: the approximation theorem, with its additive
  form `AddMonoidHom.surjOn_of_forall_exists_neg_add_mem`.

The additive form gives the version for semilinear maps and filtrations by submodules
(`LinearMap.surjOn_of_graded_of_exists_limit`), and the version for additive maps which carry
multiplication by `a` to multiplication by `b`
(`AddMonoidHom.surjective_of_forall_exists_sub_eq_smul`).

## References

* J.-P. Serre, *Local Fields*, Chapter V, Lemma 2.
-/

public section

/-- **Successive approximation.** Suppose that for every `n`, the homomorphism `f` maps `F n` into
`G n`, and every `b ∈ G n` is of the form `f a` modulo `G (n + 1)` with `a ∈ F n`. If the source
admits limits of successive corrections and the intersection of the `G n` is trivial, then `f` maps
`F 0` onto `G 0`. Neither uniqueness of limits nor monotonicity of the families is required. -/
@[to_additive /-- **Successive approximation.** Suppose that for every `n`, the additive
homomorphism `f` maps `F n` into `G n`, and every `b ∈ G n` is of the form `f a` modulo `G (n + 1)`
with `a ∈ F n`. If the source admits limits of successive corrections and the intersection of the
`G n` is trivial, then `f` maps `F 0` onto `G 0`. Neither uniqueness of limits nor monotonicity of
the families is required. -/]
theorem MonoidHom.surjOn_of_forall_exists_inv_mul_mem {A B : Type*} [Group A] [Group B]
    {F : ℕ → Set A} {G : ℕ → Subgroup B} (f : A →* B) (hf : ∀ n, Set.MapsTo f (F n) (G n))
    (h : ∀ n, ∀ b ∈ G n, ∃ a ∈ F n, (f a)⁻¹ * b ∈ G (n + 1))
    (hF : ∀ x : ℕ → A, (∀ n, (x n)⁻¹ * x (n + 1) ∈ F n) → ∃ l, ∀ n, (x n)⁻¹ * l ∈ F n)
    (hG : ∀ b, (∀ n, b ∈ G n) → b = 1) : Set.SurjOn f (F 0) (G 0) := by
  intro b hb
  choose! c hcF hcG using h
  -- Correct `b` one filtration step at a time: `x n` satisfies `(f (x n))⁻¹ * b ∈ G n`.
  let x : ℕ → A := fun n ↦ Nat.rec 1 (fun n y ↦ y * c n ((f y)⁻¹ * b)) n
  have hx (n : ℕ) : x (n + 1) = x n * c n ((f (x n))⁻¹ * b) := rfl
  have hr (n : ℕ) : (f (x n))⁻¹ * b ∈ G n := by
    induction n with
    | zero => simpa [x] using hb
    | succ n ih =>
      rw [hx, map_mul, mul_inv_rev, mul_assoc]
      exact hcG n _ ih
  obtain ⟨l, hl⟩ := hF x fun n ↦ by
    rw [hx, inv_mul_cancel_left]
    exact hcF n _ (hr n)
  refine ⟨l, by simpa [x] using hl 0, inv_mul_eq_one.1 (hG _ fun n ↦ ?_)⟩
  simpa [mul_assoc] using mul_mem (inv_mem (hf n (hl n))) (hr n)
