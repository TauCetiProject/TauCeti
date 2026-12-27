/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.Orbit
import TauCeti.Geometry.Group.WordMetric.Free
import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Automorphisms of a free group that permute the letters

The letters of `FreeGroup α` are the free generators and their inverses, the elements `mk [w]` for
`w : α × Bool`. A homomorphism of free groups that preserves the word length is an isometric
embedding of the Cayley trees, and it is compatible with first letters: if it sends the letter `w`
to the letter `w'`, then the image of `g` begins with `w'` exactly when `g` begins with `w`.

Permuting the free generators and inverting some of them gives enough automorphisms preserving the
word length to move any letter to any other. So a law on `FreeGroup α` that is invariant under these
automorphisms, such as the step law of the simple random walk, treats all the letters alike.

## Main results

* `MonoidHom.apply_mem_startsWith_iff`: a homomorphism preserving the word length and sending the
  letter `w` to the letter `w'` matches `startsWith w` with `startsWith w'`.
* `FreeGroup.exists_mulAut_apply_mk_singleton_eq`: the automorphisms preserving the word length act
  transitively on the letters.
-/

public section

namespace FreeGroup

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **First letters under length-preserving homomorphisms.** Let `f` be a homomorphism of free
groups that preserves the word length and sends the letter `w` to the letter `w'`. Then the reduced
word of `f g` begins with `w'` exactly when that of `g` begins with `w`. -/
theorem _root_.MonoidHom.apply_mem_startsWith_iff (f : FreeGroup α →* FreeGroup β)
    (hf : ∀ g, norm (f g) = norm g) {w : α × Bool} {w' : β × Bool} (hw : f (mk [w]) = mk [w'])
    {g : FreeGroup α} : f g ∈ startsWith w' ↔ g ∈ startsWith w := by
  rw [mem_startsWith_iff_norm_inv_mul_lt, mem_startsWith_iff_norm_inv_mul_lt, ← hw,
    ← _root_.map_inv, ← _root_.map_mul, hf, hf]

/-- **Transitivity on letters.** For any two letters of a free group there is an automorphism that
preserves the word length and sends the first letter to the second. -/
theorem exists_mulAut_apply_mk_singleton_eq (w w' : α × Bool) :
    ∃ e : MulAut (FreeGroup α), (∀ g, norm (e g) = norm g) ∧ e (mk [w]) = mk [w'] := by
  obtain ⟨a, s⟩ := w
  obtain ⟨b, t⟩ := w'
  -- Swap the generators `a` and `b`, and then invert `b` if the signs differ.
  let σ : MulAut (FreeGroup α) := TauCeti.FreeGroup.permAut (Equiv.swap a b)
  have hσ : ∀ g, norm (σ g) = norm g := σ.freeGroupNorm_apply (by simp [σ]) (by simp [σ])
  have hι : ∀ g, norm (TauCeti.FreeGroup.invertAut b g) = norm g := by
    have h (c : α) : norm (TauCeti.FreeGroup.invertAut b (of c)) ≤ 1 := by
      rw [TauCeti.FreeGroup.invertAut_of]
      split_ifs <;> simp
    exact MulEquiv.freeGroupNorm_apply _ h (by simpa using h)
  have hσa : σ (of a) = of b := by simp [σ]
  by_cases hst : s = t
  · subst hst
    refine ⟨σ, hσ, ?_⟩
    cases s <;> simp [mk_eq_inv_of, mk_eq_of, hσa]
  · refine ⟨TauCeti.FreeGroup.invertAut b * σ, fun g ↦ by rw [MulAut.mul_apply, hι, hσ], ?_⟩
    cases s <;> cases t <;> simp_all [mk_eq_inv_of, mk_eq_of]

end FreeGroup
