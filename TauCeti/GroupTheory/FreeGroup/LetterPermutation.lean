/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.Orbit
import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Automorphisms of a free group that permute the letters

The letters of `FreeGroup α` are the free generators and their inverses, the elements `mk [w]` for
`w : α × Bool`. An isomorphism of free groups that, together with its inverse, sends free generators
to elements of word length at most one preserves the word length, and so it is an isometry of the
Cayley trees. Such an isomorphism is compatible with first letters: if it sends the letter `w` to
the letter `w'`, then it sends the reduced words beginning with `w` to those beginning with `w'`.

Permuting the free generators and inverting some of them gives enough such automorphisms to move
any letter to any other. So a law on `FreeGroup α` that is invariant under the automorphisms
preserving the word length, such as the step law of the simple random walk, treats all the letters
alike.

## Main results

* `FreeGroup.norm_map_le_mul`: a homomorphism of free groups that sends free generators to elements
  of length at most `M` multiplies the word length by at most `M`.
* `FreeGroup.norm_mulEquiv_apply`: an isomorphism of free groups that, with its inverse, sends free
  generators to elements of length at most one preserves the word length.
* `FreeGroup.mulEquiv_apply_mem_startsWith_iff`: an isomorphism preserving the word length and
  sending the letter `w` to the letter `w'` matches `startsWith w` with `startsWith w'`.
* `FreeGroup.exists_mulAut_apply_mk_singleton_eq`: the automorphisms preserving the word length act
  transitively on the letters.
-/

public section

namespace FreeGroup

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- If a homomorphism of free groups sends each free generator to an element of word length at most
`M`, then it multiplies the word length by at most `M`. -/
theorem norm_map_le_mul (f : FreeGroup α →* FreeGroup β) {M : ℕ} (hf : ∀ a, norm (f (of a)) ≤ M)
    (g : FreeGroup α) : norm (f g) ≤ M * norm g := by
  suffices h : ∀ l : List (α × Bool), norm (f (mk l)) ≤ M * l.length by
    simpa [norm, mk_toWord] using h g.toWord
  intro l
  induction l with
  | nil => simp [← one_eq_mk]
  | cons w l ih =>
    have hw : norm (f (mk [w])) ≤ M := by
      obtain ⟨a, _ | _⟩ := w
      · simpa [mk_eq_inv_of] using hf a
      · exact hf a
    calc norm (f (mk (w :: l))) = norm (f (mk [w]) * f (mk l)) := by
          rw [← _root_.map_mul, mul_mk, List.singleton_append]
      _ ≤ M + M * l.length := (norm_mul_le _ _).trans (add_le_add hw ih)
      _ = M * (w :: l).length := by rw [List.length_cons, Nat.mul_succ, add_comm]

/-- An isomorphism of free groups that, together with its inverse, sends free generators to elements
of word length at most one preserves the word length. -/
theorem norm_mulEquiv_apply (e : FreeGroup α ≃* FreeGroup β) (he : ∀ a, norm (e (of a)) ≤ 1)
    (he' : ∀ b, norm (e.symm (of b)) ≤ 1) (g : FreeGroup α) : norm (e g) = norm g := by
  refine le_antisymm (by simpa using norm_map_le_mul e.toMonoidHom he g) ?_
  simpa using norm_map_le_mul e.symm.toMonoidHom he' (e g)

/-- An element starts with the letter `w` exactly when multiplying it on the left by `w⁻¹` shortens
it. -/
private theorem mem_startsWith_iff_norm_inv_mul_lt {w : α × Bool} {g : FreeGroup α} :
    g ∈ startsWith w ↔ norm ((mk [w])⁻¹ * g) < norm g := by
  rw [inv_mk_singleton, norm_mk_singleton_mul, mem_startsWith_iff_head?_eq]
  simp only [Bool.not_not]
  split_ifs with h
  · have : 0 < norm g := by
      rw [norm, List.length_pos_iff]
      rintro h0
      simp [h0] at h
    simp only [h, true_iff]
    omega
  · simp [h]

/-- **First letters under isometries.** Let `e` be an isomorphism of free groups that preserves the
word length and sends the letter `w` to the letter `w'`. Then the reduced word of `e g` begins with
`w'` exactly when that of `g` begins with `w`. -/
theorem mulEquiv_apply_mem_startsWith_iff (e : FreeGroup α ≃* FreeGroup β)
    (he : ∀ g, norm (e g) = norm g) {w : α × Bool} {w' : β × Bool} (hw : e (mk [w]) = mk [w'])
    {g : FreeGroup α} : e g ∈ startsWith w' ↔ g ∈ startsWith w := by
  rw [mem_startsWith_iff_norm_inv_mul_lt, mem_startsWith_iff_norm_inv_mul_lt, ← hw,
    ← _root_.map_inv, ← _root_.map_mul, he, he]

/-- **Transitivity on letters.** For any two letters of a free group there is an automorphism that
preserves the word length and sends the first letter to the second. -/
theorem exists_mulAut_apply_mk_singleton_eq (w w' : α × Bool) :
    ∃ e : MulAut (FreeGroup α), (∀ g, norm (e g) = norm g) ∧ e (mk [w]) = mk [w'] := by
  obtain ⟨a, s⟩ := w
  obtain ⟨b, t⟩ := w'
  -- Swap the generators `a` and `b`, and then invert `b` if the signs differ.
  let σ : MulAut (FreeGroup α) := TauCeti.FreeGroup.permAut (Equiv.swap a b)
  have hσ : ∀ g, norm (σ g) = norm g := norm_mulEquiv_apply σ (by simp [σ]) (by simp [σ])
  have hι : ∀ g, norm (TauCeti.FreeGroup.invertAut b g) = norm g := by
    have h (c : α) : norm (TauCeti.FreeGroup.invertAut b (of c)) ≤ 1 := by
      rw [TauCeti.FreeGroup.invertAut_of]
      split_ifs <;> simp
    exact norm_mulEquiv_apply _ h (by simpa using h)
  have hσa : σ (of a) = of b := by simp [σ]
  by_cases hst : s = t
  · subst hst
    refine ⟨σ, hσ, ?_⟩
    cases s <;> simp [mk_eq_inv_of, ← of.eq_1, hσa]
  · refine ⟨TauCeti.FreeGroup.invertAut b * σ, fun g ↦ by rw [MulAut.mul_apply, hι, hσ], ?_⟩
    cases s <;> cases t <;> simp_all [mk_eq_inv_of, ← of.eq_1]

end FreeGroup
