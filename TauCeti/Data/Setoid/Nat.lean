/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Equivalence relations on `ℕ`

Congruence modulo `k + 1` on `ℕ` is the kernel `Setoid.ker (Fin.ofNat (k + 1))` of reduction into
`Fin (k + 1)`. This file counts its classes and their elements.

An equivalence relation on `ℕ` restricts, by `Setoid.comap Fin.val`, to an equivalence relation on
each initial segment `Fin n`. The restrictions are compatible with shortening the segment, and
together they determine the relation.

## Main results

* `Setoid.infinite_setOf_ker_finOfNat`: every class of congruence modulo `k + 1` is infinite.
* `Setoid.enatCard_quotient_ker_finOfNat`: congruence modulo `k + 1` has `k + 1` classes.
* `Setoid.comap_castLE_comap_val`, `Setoid.comap_castSucc_comap_val`: restricting a restriction to
  a shorter initial segment gives the restriction to that segment.
* `Setoid.eq_of_forall_comap_val_eq`: an equivalence relation on `ℕ` is determined by its
  restrictions to the initial segments.
-/
public section

namespace Setoid

/-- Congruence modulo `k + 1` on `ℕ` has infinite classes. -/
theorem infinite_setOf_ker_finOfNat (k x : ℕ) :
    {x' | ker (Fin.ofNat (k + 1)) x x'}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => x + (k + 1) * t)
    (fun a b h => by simpa using h) fun t => ?_
  simp [ker_def, Fin.ext_iff]

/-- Congruence modulo `k + 1` on `ℕ` has `k + 1` classes. -/
theorem enatCard_quotient_ker_finOfNat (k : ℕ) :
    ENat.card (Quotient (ker (Fin.ofNat (k + 1)))) = k + 1 := by
  rw [ENat.card_congr (quotientKerEquivOfSurjective (Fin.ofNat (k + 1))
    fun j => ⟨j, Fin.ofNat_val_eq_self j⟩)]
  simp

/-- Restricting to the first `m` labels a partition already restricted to the first `n ≥ m`
labels gives its restriction to the first `m` labels. -/
@[simp]
theorem comap_castLE_comap_val {m n : ℕ} (h : m ≤ n) (r : Setoid ℕ) :
    comap (Fin.castLE h) (comap (Fin.val : Fin n → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- Deleting the last label of the restriction to `n + 1` labels gives the restriction to `n`
labels. -/
@[simp]
theorem comap_castSucc_comap_val {n : ℕ} (r : Setoid ℕ) :
    comap Fin.castSucc (comap (Fin.val : Fin (n + 1) → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- A partition of `ℕ` is determined by its restrictions to the initial segments. -/
theorem eq_of_forall_comap_val_eq {r r' : Setoid ℕ}
    (h : ∀ n, comap (Fin.val : Fin n → ℕ) r = comap Fin.val r') : r = r' := by
  ext a b
  have hab := (Setoid.ext_iff.1 (h (max a b + 1))) ⟨a, by omega⟩ ⟨b, by omega⟩
  simpa only [comap_rel] using hab

end Setoid
