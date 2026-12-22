/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Perm.Basic

/-!
# Kernels of maps into a finite type

The kernel `Setoid.ker f` of a map `f : α → β` is the equivalence relation identifying two points
with the same image; for a tuple `f : Fin m → β` it is the equality pattern of the tuple. This file
records which equivalence relations are kernels of maps into a fixed type `β`, and when two maps
have the same kernel.

* `Setoid.ker_comp_of_injective`: postcomposing with an injection does not change the kernel.
* `Setoid.exists_ker_eq_iff_card_quotient_le`: on a finite type, an equivalence relation is the
  kernel of a map into a finite type `β` exactly when it has at most `Nat.card β` classes.
* `Setoid.ker_eq_ker_iff_exists_perm_comp_eq`: on a finite type, two maps into `β` have the same
  kernel exactly when a permutation of `β` carries one to the other.

These describe the orbits of the permutations of `β` acting on maps `α → β` by postcomposition:
the orbit of a map is determined by its kernel, and the kernels that occur are the equivalence
relations with at most `Nat.card β` classes.
-/

public section

namespace Setoid

variable {α β γ : Type*}

/-- Postcomposing with an injective map does not change the kernel. -/
theorem ker_comp_of_injective {g : β → γ} (hg : Function.Injective g) (f : α → β) :
    ker (g ∘ f) = ker f := by
  ext x y
  simp [ker_def, hg.eq_iff]

/-- On a finite type, an equivalence relation is the kernel of a map into a finite type `β`
exactly when it has at most `Nat.card β` classes. -/
theorem exists_ker_eq_iff_card_quotient_le [Finite α] [Finite β] (r : Setoid α) :
    (∃ f : α → β, ker f = r) ↔ Nat.card (Quotient r) ≤ Nat.card β := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    rw [Nat.card_congr (quotientKerEquivRange f)]
    exact Finite.card_subtype_le _
  · -- Compose the quotient map with an injection of the quotient into `β`.
    have := Fintype.ofFinite (Quotient r)
    have := Fintype.ofFinite β
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨e ∘ Quotient.mk'', by rw [ker_comp_of_injective e.injective, ker_mk_eq]⟩

/-- The kernel of a map into a finite type `β` has at most `Nat.card β` classes. -/
theorem card_quotient_ker_le [Finite α] [Finite β] (f : α → β) :
    Nat.card (Quotient (ker f)) ≤ Nat.card β :=
  (exists_ker_eq_iff_card_quotient_le _).1 ⟨f, rfl⟩

/-- On a finite type, two maps have the same kernel exactly when some permutation of the target
carries the first to the second. -/
theorem ker_eq_ker_iff_exists_perm_comp_eq [Finite α] {f g : α → β} :
    ker f = ker g ↔ ∃ σ : Equiv.Perm β, σ ∘ f = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨σ, -, hσ⟩ := TauCeti.exists_perm_apply_eq_of_eq_iff (fun _ : β ↦ ()) (a := f) (b := g)
      (fun i j ↦ by rw [← ker_def, h, ker_def]) fun _ ↦ rfl
    exact ⟨σ, funext hσ⟩
  · rintro ⟨σ, rfl⟩
    exact (ker_comp_of_injective σ.injective f).symm

end Setoid
