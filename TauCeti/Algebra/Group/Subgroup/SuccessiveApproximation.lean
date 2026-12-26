/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Successive approximation along filtrations by subgroups

A homomorphism which respects two sequences of subgroups and is surjective on each successive layer
is surjective, if the source is complete and the target is separated for the sequences. A typical
use is the surjectivity of a Lang map `x ↦ x / τ x` on a complete filtered commutative group.

## Main results

* `MonoidHom.le_map_of_forall_exists_inv_mul_mem`: the approximation theorem.
* `MonoidHom.surjective_id_div_of_forall_exists`: the Lang map.

## References

* J.-P. Serre, *Local Fields*, Chapter V, Lemma 2.
-/

public section

namespace MonoidHom

/-- Successive approximation. Let `f` map `F n` into `G n`, and let every `b ∈ G n` be of the form
`f a` modulo `G (n + 1)` with `a ∈ F n`. If coherent sequences for `F` have limits and the
intersection of the `G n` is trivial, then `f` maps `F 0` onto a subgroup containing `G 0`. -/
@[to_additive /-- Successive approximation. Let `f` map `F n` into `G n`, and let every `b ∈ G n`
be of the form `f a` modulo `G (n + 1)` with `a ∈ F n`. If coherent
sequences for `F` have limits and the intersection of the `G n` is trivial, then `f` maps `F 0`
onto a subgroup containing `G 0`. -/]
theorem le_map_of_forall_exists_inv_mul_mem {A B : Type*} [Group A] [Group B] (f : A →* B)
    (F : ℕ → Subgroup A) (G : ℕ → Subgroup B) (hf : ∀ n, ∀ a ∈ F n, f a ∈ G n)
    (hlayer : ∀ n, ∀ b ∈ G n, ∃ a ∈ F n, (f a)⁻¹ * b ∈ G (n + 1))
    (hcomplete : ∀ x : ℕ → A, (∀ n, (x n)⁻¹ * x (n + 1) ∈ F n) → ∃ l, ∀ n, (x n)⁻¹ * l ∈ F n)
    (hsep : ⨅ n, G n = ⊥) : G 0 ≤ (F 0).map f := by
  intro b hb
  choose! c hcF hcG using hlayer
  let x : ℕ → A := fun n ↦ Nat.rec 1 (fun n y ↦ y * c n ((f y)⁻¹ * b)) n
  have hx : ∀ n, x (n + 1) = x n * c n ((f (x n))⁻¹ * b) := fun _ ↦ rfl
  have hr : ∀ n, (f (x n))⁻¹ * b ∈ G n := by
    intro n
    induction n with
    | zero => simpa [x] using hb
    | succ n ih =>
      rw [hx, map_mul, mul_inv_rev, mul_assoc]
      exact hcG n _ ih
  obtain ⟨l, hl⟩ := hcomplete x fun n ↦ by
    rw [hx, inv_mul_cancel_left]
    exact hcF n _ (hr n)
  refine ⟨l, by simpa [x] using hl 0, ?_⟩
  have h : (f l)⁻¹ * b ∈ ⨅ n, G n := by
    refine Subgroup.mem_iInf.2 fun n ↦ ?_
    have := mul_mem (inv_mem (hf n _ (hl n))) (hr n)
    simpa [mul_assoc] using this
  rw [hsep, Subgroup.mem_bot] at h
  exact inv_mul_eq_one.1 h

/-- Surjectivity of the Lang map by successive approximation. Let `F` be a sequence of
`τ`-stable subgroups of a commutative group, starting with the whole group, with trivial
intersection and limits of coherent sequences. If `x ↦ x / τ x` is surjective on every layer
`F n / F (n + 1)`, then it is surjective. -/
@[to_additive
/-- Surjectivity of `x ↦ x - τ x` by successive approximation. Let `F` be a sequence of
`τ`-stable subgroups of a commutative group, starting with the whole group, with trivial
intersection and limits of coherent sequences. If `x ↦ x - τ x` is surjective on every layer
`F n / F (n + 1)`, then it is surjective. -/]
theorem surjective_id_div_of_forall_exists {A : Type*} [CommGroup A] (τ : A →* A)
    (F : ℕ → Subgroup A) (h0 : F 0 = ⊤) (hτ : ∀ n, ∀ a ∈ F n, τ a ∈ F n)
    (hlayer : ∀ n, ∀ b ∈ F n, ∃ a ∈ F n, (a / τ a)⁻¹ * b ∈ F (n + 1))
    (hcomplete : ∀ x : ℕ → A, (∀ n, (x n)⁻¹ * x (n + 1) ∈ F n) → ∃ l, ∀ n, (x n)⁻¹ * l ∈ F n)
    (hsep : ⨅ n, F n = ⊥) : Function.Surjective (MonoidHom.id A / τ) := by
  intro b
  obtain ⟨a, -, ha⟩ := le_map_of_forall_exists_inv_mul_mem (MonoidHom.id A / τ) F F
    (fun n a ha ↦ div_mem ha (hτ n a ha)) hlayer hcomplete hsep
    (h0 ▸ Subgroup.mem_top b)
  exact ⟨a, ha⟩

end MonoidHom
